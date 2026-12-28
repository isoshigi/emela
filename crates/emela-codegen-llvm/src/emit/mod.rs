//! Direct LIR (`Stage::RefCounted`) → LLVM IR lowering.
//!
//! The lowering emits LLVM instructions directly through [`builder::FnBuilder`]; there is no
//! private SSA/CFG intermediate representation. Static data, descriptors, string literals, entry
//! thunks, exports and state machines are emitted into the LLVM module as they are lowered.

mod array;
mod builder;
mod builtin;
mod entry;
mod expr;
mod values;

use std::collections::HashMap;

use emela_lir::{
    DropKind, FnId as LirFnId, Function as LirFunction, LabelId, Module as LirModule, OnFail,
    Operand, Repr, SeqId, Stage, Stmt, StmtId, SwitchOn, Term, Unpack, VarId,
    analysis::owned_append::OwnedAppends,
    symbols::{Symbol, Symbols},
};
use inkwell::AddressSpace;
use inkwell::attributes::{Attribute, AttributeLoc};
use inkwell::context::Context;
use inkwell::module::{Linkage as LlvmLinkage, Module as LlvmModule};
use inkwell::types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType};
use inkwell::values::{FunctionValue, GlobalValue};
use rustc_hash::FxHashMap;

use crate::abi::{self, RuntimeFn, RuntimeGlobal};
use crate::layout::{DescKey, Statics};
use crate::types::{AggId, Const, Linkage, Scalar, Sig, Ty};
use crate::values::Values;

use builder::{
    BlockId, COLD_THEN, Callee, FnBuilder, LoadMeta, LocalId, SLOW_ELSE, StoreMeta, TbaaTag, Value,
};

/// The output of lowering: the host C files the program needs and, in a profiling build, the
/// symbols of the emitted functions.
#[derive(Debug, Clone)]
pub(crate) struct Output {
    pub bundled: Vec<(String, String)>,
    pub host_files: Vec<String>,
    pub symbols: Vec<Symbol>,
}

/// What runs the program: `main` and its exports, or the test functions.
#[derive(Debug, Clone)]
pub(crate) enum Run {
    Main(Option<LirFnId>, Vec<(LirFnId, Vec<String>)>),
    Tests(Vec<(String, LirFnId)>),
}

impl Run {
    /// The functions the output calls first: `main`, then the exports, or the tests in order.
    pub(crate) fn roots(&self) -> Vec<LirFnId> {
        match self {
            Run::Main(main, exports) => main
                .iter()
                .copied()
                .chain(exports.iter().map(|(id, _)| *id))
                .collect(),
            Run::Tests(tests) => tests.iter().map(|&(_, id)| id).collect(),
        }
    }
}

/// Why a program cannot be lowered to LLVM IR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LowerError {
    pub kind: LowerErrorKind,
    pub message: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum LowerErrorKind {
    Unsupported,
    Callback,
    BoundaryType,
    Internal,
}

impl LowerError {
    pub(crate) fn new(kind: LowerErrorKind, message: impl Into<String>) -> Self {
        LowerError {
            kind,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for LowerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

/// Where a `yield` or `break` goes.
#[derive(Clone, Copy)]
struct Yield {
    dst: Option<VarId>,
    end: BlockId,
}

/// One saved variable of a state-machine resume point: its local, ABI representation and
/// optional by-value aggregate layout (the frame slot holds a box of it).
struct ResumePoint {
    state: u32,
    saved: Vec<(LocalId, Repr, Option<AggId>)>,
    dst: Option<(LocalId, Repr, Option<AggId>)>,
}

/// The function being lowered.
struct Cx<'a, 'ctx, 'v, 'm> {
    lir_fid: LirFnId,
    f: &'a LirFunction,
    fb: FnBuilder<'ctx, 'v, 'm>,
    vars: Vec<LocalId>,
    labels: HashMap<LabelId, Yield>,
    /// Loop variables as builder locals, and the loop head block.
    loops: Vec<(Vec<LocalId>, BlockId)>,
    machine: Option<FunctionValue<'ctx>>,
    /// Resume points, in the order their suspension edges appear.
    resumes: Vec<ResumePoint>,
    /// The basic block of each resume point (where `_sm` jumps when restoring a frame).
    resume_blocks: Vec<BlockId>,
    cell: Option<VarId>,
    /// Set while lowering the `String.append` half of an [`OwnedAppends`] pair.
    owned_append: bool,
}

impl<'a, 'ctx, 'v, 'm> Cx<'a, 'ctx, 'v, 'm> {
    fn v(&self, v: VarId) -> LocalId {
        self.vars[ix(v)]
    }

    fn ret_dummy(&mut self, lower: &mut Lowerer<'ctx, 'm, 'v>) {
        lower.release_views(self);
        let ret = self.fb.ret_ty();
        match ret {
            Ty::Void => self.fb.ret(Vec::new()),
            Ty::Pair => {
                let a = self.fb.i64(0);
                let b = self.fb.i64(0);
                self.fb.ret(vec![Value::Local(a), Value::Local(b)]);
            }
            Ty::Ptr => {
                let z = self.fb.null();
                self.fb.ret(vec![Value::Local(z)]);
            }
            Ty::Agg(id) => {
                let z = self.fb.agg_zero(id);
                self.fb.ret(vec![Value::Local(z)]);
            }
            t => {
                let z = self.fb.const_(match t {
                    Ty::I32 => Const::I32(0),
                    Ty::I64 => Const::I64(0),
                    Ty::F64 => Const::F64Bits(0),
                    _ => unreachable!(),
                });
                self.fb.ret(vec![Value::Local(z)]);
            }
        }
    }

    fn unreachable(&mut self, lower: &mut Lowerer<'ctx, 'm, 'v>) {
        let e = lower.runtime_fn(RuntimeFn::Unreachable);
        self.fb.call(
            Vec::new(),
            Callee::Direct(e),
            Sig::new([], Ty::Void),
            Vec::new(),
        );
        self.fb.unreachable();
    }
}

pub(super) fn ix<T>(id: la_arena::Idx<T>) -> usize {
    u32::from(id.into_raw()) as usize
}

/// Gives every function defined in `module` the `"frame-pointer"="all"` attribute, so sampled
/// stacks can be walked through the generated and shim functions in a profiling build.
pub(super) fn set_frame_pointers(context: &Context, module: &LlvmModule<'_>) {
    let attr = context.create_string_attribute("frame-pointer", "all");
    for func in module.get_functions() {
        if func.count_basic_blocks() > 0 {
            func.add_attribute(AttributeLoc::Function, attr);
        }
    }
}

pub(super) fn add_attr(context: &Context, func: FunctionValue<'_>, loc: AttributeLoc, name: &str) {
    let id = Attribute::get_named_enum_kind_id(name);
    if id != 0 {
        func.add_attribute(loc, context.create_enum_attribute(id, 0));
    }
}

pub(super) fn common_fn_attrs(context: &Context, func: FunctionValue<'_>, name: &str) {
    add_attr(context, func, AttributeLoc::Function, "nounwind");
    if name == "em_unreachable" {
        add_attr(context, func, AttributeLoc::Function, "noreturn");
        add_attr(context, func, AttributeLoc::Function, "cold");
    } else if name.starts_with("em_raise") {
        add_attr(context, func, AttributeLoc::Function, "cold");
    }
}

pub(super) fn extern_fn_attrs(context: &Context, func: FunctionValue<'_>, name: &str) {
    common_fn_attrs(context, func, name);
    if matches!(
        name,
        "em_alloc_slow"
            | "em_frame_new"
            | "em_ev_new"
            | "em_box"
            | "em_host_box"
            | "em_array_new"
            | "em_array_fill"
            | "em_array_fill_agg"
            | "em_task_new"
    ) {
        add_attr(context, func, AttributeLoc::Return, "noalias");
        add_attr(context, func, AttributeLoc::Return, "nonnull");
    }
    if matches!(
        name,
        "em_float_to_int_defect" | "em_alloc_slow" | "em_free_block"
    ) {
        add_attr(context, func, AttributeLoc::Function, "cold");
    }
}

pub(super) fn scalar_basic_type<'ctx>(context: &'ctx Context, ty: Scalar) -> BasicTypeEnum<'ctx> {
    match ty {
        Scalar::I32 => context.i32_type().into(),
        Scalar::I64 => context.i64_type().into(),
        Scalar::F64 => context.f64_type().into(),
        Scalar::Ptr => context.ptr_type(AddressSpace::default()).into(),
    }
}

pub(super) fn leaf_types<'ctx>(
    context: &'ctx Context,
    values: &Values<'_>,
    ty: Ty,
) -> Vec<BasicTypeEnum<'ctx>> {
    match ty {
        Ty::Void => Vec::new(),
        Ty::Agg(id) => values
            .get(id)
            .leaves
            .iter()
            .map(|&s| scalar_basic_type(context, s))
            .collect(),
        Ty::Pair => vec![context.i64_type().into(), context.i64_type().into()],
        t => vec![scalar_basic_type(
            context,
            match t {
                Ty::I32 => Scalar::I32,
                Ty::I64 => Scalar::I64,
                Ty::F64 => Scalar::F64,
                Ty::Ptr => Scalar::Ptr,
                Ty::Void | Ty::Pair | Ty::Agg(_) => unreachable!(),
            },
        )],
    }
}

pub(super) fn fn_type<'ctx>(
    context: &'ctx Context,
    values: &Values<'_>,
    sig: &Sig,
) -> FunctionType<'ctx> {
    let mut params = Vec::new();
    for &ty in &sig.params {
        for leaf in leaf_types(context, values, ty) {
            params.push(BasicMetadataTypeEnum::from(leaf));
        }
    }
    match sig.ret {
        Ty::Void => context.void_type().fn_type(&params, false),
        Ty::Pair => context
            .struct_type(
                &[context.i64_type().into(), context.i64_type().into()],
                false,
            )
            .fn_type(&params, false),
        Ty::Agg(id) => {
            let leaves = leaf_types(context, values, Ty::Agg(id));
            match leaves.len() {
                1 => leaves[0].fn_type(&params, false),
                _ => context.struct_type(&leaves, false).fn_type(&params, false),
            }
        }
        ret => leaf_types(context, values, ret)[0].fn_type(&params, false),
    }
}

fn llvm_linkage(linkage: Linkage) -> LlvmLinkage {
    match linkage {
        Linkage::Internal => LlvmLinkage::Internal,
        Linkage::External => LlvmLinkage::External,
    }
}

pub(super) fn declare_function<'ctx>(
    context: &'ctx Context,
    module: &LlvmModule<'ctx>,
    values: &Values<'_>,
    name: &str,
    linkage: Linkage,
    sig: &Sig,
) -> FunctionValue<'ctx> {
    let ty = fn_type(context, values, sig);
    let value = module.add_function(name, ty, Some(llvm_linkage(linkage)));
    common_fn_attrs(context, value, name);
    value
}

struct Lowerer<'ctx, 'm, 'v> {
    context: &'ctx Context,
    module: &'m LlvmModule<'ctx>,
    lir: &'m LirModule,
    scheduler: &'m [LirFnId],
    statics: Statics<'ctx, 'm>,
    /// LLVM function declaration for each LIR function (all declared upfront).
    funcs: Vec<FunctionValue<'ctx>>,
    /// LLVM `_sm` state machine function for each LIR function that needs one.
    machines: FxHashMap<LirFnId, FunctionValue<'ctx>>,
    /// LLVM `_init` const body for each constant LIR function.
    inits: FxHashMap<LirFnId, FunctionValue<'ctx>>,
    /// LLVM `_resume` wrapper for each state machine.
    resumes: FxHashMap<LirFnId, FunctionValue<'ctx>>,
    /// `em_const` data cell for each constant LIR function.
    const_cells: FxHashMap<FunctionValue<'ctx>, GlobalValue<'ctx>>,
    /// Entry thunks for main/tests/exports.
    thunks: FxHashMap<LirFnId, FunctionValue<'ctx>>,
    errors: Vec<LowerError>,
    bundled: Vec<String>,
    host_files: Vec<String>,
    cleanup: Option<FunctionValue<'ctx>>,
    error_shows: FxHashMap<emela_core::EnumId, FunctionValue<'ctx>>,
    /// The Layer 6 by-value layouts from the shared `emela_lir` analysis.
    values: &'v Values<'m>,
    /// Owned `String.append` + `Drop` pairs shared by the C and LLVM backends.
    owned_appends: OwnedAppends,
    /// The LLVM-name (C-name) of each LIR function, independent of its profiling symbol.
    fn_names: Vec<String>,
    /// The symbols of the functions, in a profiling build.
    symbols: Option<Symbols>,
    /// Attach `!prof`, `!tbaa` and `!invariant.load` metadata to generated instructions.
    metadata: bool,
}

pub(crate) fn lower_module<'ctx, 'm>(
    context: &'ctx Context,
    module: &'m LlvmModule<'ctx>,
    lir: &'m LirModule,
    entry: &Run,
    scheduler: &'m [LirFnId],
    profiling: bool,
    metadata: bool,
) -> Result<Output, Vec<LowerError>> {
    assert_eq!(
        lir.stage,
        Stage::RefCounted,
        "the LLVM lowerer reads the Heap IR"
    );
    let values = Values::new(lir, scheduler, &entry.roots());
    // Name every function of the program, adding its profiling symbol in the C emitter's order and
    // roles (`[target.native.output]`). The symbol becomes the ELF symbol; `fn_names` keeps the
    // LLVM/C name for thunks and the symbols table.
    let count = lir.functions.len();
    let mut fn_names = Vec::with_capacity(count);
    let mut init_names: Vec<Option<String>> = vec![None; count];
    let mut primary_names = Vec::with_capacity(count);
    let mut sm_names: Vec<Option<String>> = vec![None; count];
    let mut resume_names: Vec<Option<String>> = vec![None; count];
    let mut symbols = profiling.then(Symbols::default);
    for (index, (_, f)) in lir.functions.iter().enumerate() {
        let base = crate::names::function(index, &f.name);
        let machine = is_machine(f);
        fn_names.push(base.clone());
        let mut label = |role: &str, c_name: String, wrapper: bool| -> String {
            match symbols
                .as_mut()
                .and_then(|s| s.add(f, c_name.clone(), role, wrapper).map(str::to_owned))
            {
                Some(symbol) => symbol,
                None => c_name,
            }
        };
        if f.constant {
            init_names[index] = Some(label("init", format!("{base}_init"), false));
        }
        primary_names.push(label("", base.clone(), f.constant || machine));
        if machine {
            sm_names[index] = Some(label("sm", format!("{base}_sm"), false));
            resume_names[index] = Some(label("resume", format!("{base}_resume"), true));
        }
    }
    let mut lower = Lowerer {
        context,
        module,
        lir,
        scheduler,
        statics: Statics::new(context, module),
        funcs: Vec::new(),
        machines: FxHashMap::default(),
        inits: FxHashMap::default(),
        resumes: FxHashMap::default(),
        const_cells: FxHashMap::default(),
        thunks: FxHashMap::default(),
        errors: Vec::new(),
        bundled: Vec::new(),
        host_files: Vec::new(),
        cleanup: None,
        error_shows: FxHashMap::default(),
        values: &values,
        owned_appends: OwnedAppends::analyze(lir),
        fn_names,
        symbols,
        metadata,
    };

    // Declare all LIR functions first, so calls (including recursion) and static data references
    // have stable LLVM symbols.
    let mut declared = Vec::new();
    for (lid, f) in lir.functions.iter() {
        let index = ix(lid);
        let sig = lower.lir_sig(f);
        let fid = lower.declare(&primary_names[index], Linkage::Internal, &sig);
        lower.keep_symbol(f, fid);
        declared.push(fid);
        if f.constant {
            let init = lower.declare(
                init_names[index].as_deref().unwrap(),
                Linkage::Internal,
                &sig,
            );
            lower.keep_symbol(f, init);
            lower.inits.insert(lid, init);
        }
        if is_machine(f) {
            let mut sm_params = vec![Ty::Ptr, Ty::I64];
            sm_params.extend(sig.params.iter().copied());
            let sm = lower.declare(
                sm_names[index].as_deref().unwrap(),
                Linkage::Internal,
                &Sig::new(sm_params, sig.ret),
            );
            lower.keep_symbol(f, sm);
            lower.machines.insert(lid, sm);
            let resume = lower.declare(
                resume_names[index].as_deref().unwrap(),
                Linkage::Internal,
                &Sig::new([Ty::Ptr, Ty::I64], Ty::I64),
            );
            lower.keep_symbol(f, resume);
            lower.resumes.insert(lid, resume);
        }
    }
    lower.funcs = declared;
    lower.error_shows = lir
        .error_shows
        .iter()
        .map(|&(e, fid)| (e, lower.funcs[ix(fid)]))
        .collect();

    let lir_ref = lir;
    let funcs = lower.funcs.clone();
    let inits = lower.inits.clone();
    let machines = lower.machines.clone();
    for ((lid, f), &fid) in lir_ref.functions.iter().zip(&funcs) {
        if let Some(ext) = &f.external {
            lower.external(fid, f, ext);
        } else if f.constant {
            let init = inits[&lid];
            lower.function(lid, fid, init, f);
        } else if let Some(&sm) = machines.get(&lid) {
            lower.function(lid, fid, sm, f);
        } else {
            lower.function(lid, fid, fid, f);
        }
    }

    lower.scheduler();
    lower.cleanup();
    match entry {
        Run::Main(main, exports) => {
            if lower.symbols.is_some() {
                // The C emitter adds the export thunks before the entry thunk.
                lower.exports(exports);
                lower.main_func(*main);
            } else {
                // Keep the non-profiling module's function order unchanged.
                if let Some(id) = main {
                    lower.entry_thunk(*id);
                }
                lower.exports(exports);
                lower.main_func(*main);
            }
        }
        Run::Tests(tests) => lower.test_main(tests),
    }

    if lower.errors.is_empty() {
        let bundled = lir
            .core
            .bundled_files
            .iter()
            .filter(|file| {
                lir.functions.iter().any(|(_, f)| {
                    f.external
                        .as_ref()
                        .is_some_and(|ext| abi::host_files(&lir.core, ext).0.contains(&file.path))
                })
            })
            .map(|file| (file.path.clone(), file.contents.clone()))
            .collect();
        let mut host_files = Vec::new();
        for (_, f) in lir.functions.iter() {
            if let Some(ext) = &f.external {
                for p in abi::host_files(&lir.core, ext).1 {
                    if !host_files.contains(&p) {
                        host_files.push(p);
                    }
                }
            }
        }
        let symbols = lower
            .symbols
            .take()
            .map(Symbols::finish)
            .unwrap_or_default();
        Ok(Output {
            bundled,
            host_files,
            symbols,
        })
    } else {
        Err(lower.errors)
    }
}

impl<'ctx, 'm, 'v> Lowerer<'ctx, 'm, 'v> {
    fn nir_ty(&self, ty: emela_core::TypeId) -> Ty {
        self.values.nir_ty(ty)
    }

    fn lir(&self) -> &'m LirModule {
        self.lir
    }

    fn core(&self) -> &'m emela_core::Module {
        &self.lir.core
    }

    fn declare(&self, name: &str, linkage: Linkage, sig: &Sig) -> FunctionValue<'ctx> {
        declare_function(self.context, self.module, self.values, name, linkage, sig)
    }

    /// The name of the function made for `lid` with `c_name`: its profiling symbol in a profiling
    /// build when the function comes from an Emela function, otherwise `c_name`.
    fn label(&mut self, lid: LirFnId, c_name: &str, role: &str, wrapper: bool) -> String {
        let c_name = c_name.to_owned();
        let f = &self.lir.functions[lid];
        match self
            .symbols
            .as_mut()
            .and_then(|s| s.add(f, c_name.clone(), role, wrapper).map(str::to_owned))
        {
            Some(symbol) => symbol,
            None => c_name,
        }
    }

    /// Keep a function with a profiling symbol out of line, so the symbol is present in the
    /// executable for `nm` and the profiler to resolve. The C emitter's `__asm__` labels have the
    /// same effect on the C compiler.
    fn keep_symbol(&self, f: &LirFunction, func: FunctionValue<'ctx>) {
        if self.symbols.is_some() && f.origin.is_some() {
            add_attr(self.context, func, AttributeLoc::Function, "noinline");
        }
    }

    fn runtime_fn(&mut self, f: RuntimeFn) -> FunctionValue<'ctx> {
        if let Some(shim_name) = f.shim() {
            return self
                .module
                .get_function(shim_name)
                .unwrap_or_else(|| panic!("missing runtime shim `{shim_name}`"));
        }
        if let Some(existing) = self.module.get_function(f.name()) {
            return existing;
        }
        let ty = fn_type(self.context, self.values, &f.sig());
        let func = self
            .module
            .add_function(f.name(), ty, Some(LlvmLinkage::External));
        extern_fn_attrs(self.context, func, f.name());
        func
    }

    fn runtime_global(&mut self, g: RuntimeGlobal) -> GlobalValue<'ctx> {
        if let Some(global) = self.module.get_global(g.name()) {
            return global;
        }
        let value = self.module.add_global(
            self.context.i8_type(),
            Some(AddressSpace::default()),
            g.name(),
        );
        value.set_linkage(LlvmLinkage::External);
        value
    }

    fn declare_host_fn(&mut self, name: &str, sig: &Sig) -> FunctionValue<'ctx> {
        if let Some(existing) = self.module.get_function(name) {
            return existing;
        }
        let ty = fn_type(self.context, self.values, sig);
        let func = self
            .module
            .add_function(name, ty, Some(LlvmLinkage::External));
        extern_fn_attrs(self.context, func, name);
        func
    }

    fn call(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        dst: Vec<LocalId>,
        callee: Callee<'ctx>,
        sig: Sig,
        args: Vec<Value<'ctx>>,
    ) {
        cx.fb.call(dst, callee, sig, args);
    }

    fn ext_call_fb(
        &mut self,
        fb: &mut FnBuilder<'ctx, 'v, 'm>,
        f: RuntimeFn,
        args: Vec<Value<'ctx>>,
    ) -> Vec<LocalId> {
        let func = self.runtime_fn(f);
        let sig = f.sig();
        let dst = ret_locals(fb, sig.ret);
        fb.call(dst.clone(), Callee::Direct(func), sig, args);
        dst
    }

    fn ext_void(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, f: RuntimeFn, args: Vec<Value<'ctx>>) {
        self.ext_call_fb(&mut cx.fb, f, args);
    }

    fn ext_void_fb(
        &mut self,
        fb: &mut FnBuilder<'ctx, 'v, 'm>,
        f: RuntimeFn,
        args: Vec<Value<'ctx>>,
    ) {
        self.ext_call_fb(fb, f, args);
    }

    fn ext_word(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        f: RuntimeFn,
        args: Vec<Value<'ctx>>,
    ) -> LocalId {
        self.ext_word_fb(&mut cx.fb, f, args)
    }

    fn ext_word_fb(
        &mut self,
        fb: &mut FnBuilder<'ctx, 'v, 'm>,
        f: RuntimeFn,
        args: Vec<Value<'ctx>>,
    ) -> LocalId {
        self.ext_call_fb(fb, f, args)
            .into_iter()
            .next()
            .unwrap_or_else(|| panic!("void runtime call `{}` used as a word", f.name()))
    }

    fn lir_sig(&self, f: &LirFunction) -> Sig {
        Sig::new(
            f.params.iter().map(|&p| self.nir_ty(f.vars[p].ty)),
            self.nir_ty(f.ret),
        )
    }

    fn internal(&mut self, message: impl Into<String>) {
        self.errors.push(LowerError::new(
            LowerErrorKind::Internal,
            format!("internal error in the LLVM lowerer: {}", message.into()),
        ));
    }

    fn operand(&mut self, cx: &Cx<'_, 'ctx, 'v, 'm>, o: &Operand) -> Value<'ctx> {
        match o {
            Operand::Var(v) => Value::Local(cx.v(*v)),
            Operand::Const(c) => match c {
                emela_lir::Const::Int(n) => Value::Const(Const::I32(*n)),
                emela_lir::Const::Int64(n) => Value::Const(Const::I64(*n)),
                emela_lir::Const::Float(x) => Value::Const(Const::F64Bits(x.to_bits())),
                emela_lir::Const::Bool(b) => Value::Const(Const::I32(i32::from(*b))),
                emela_lir::Const::String(s) => {
                    let g = self.statics.literal(s.as_bytes());
                    Value::Scalar(g.as_pointer_value().into())
                }
                emela_lir::Const::Unit => Value::Const(Const::I64(0)),
            },
        }
    }

    fn operand_repr(f: &LirFunction, o: &Operand) -> Repr {
        match o {
            Operand::Var(v) => f.vars[*v].repr,
            Operand::Const(c) => c.repr(),
        }
    }

    /// The 64-bit `em_word` bits of an operand (for slots, arrays and `em_word` arguments).
    /// Coerces an integer local of a different width to `ty`, so arithmetic operands always
    /// agree with their declared scalar type.
    fn scalar_arg(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, l: LocalId, ty: Scalar) -> LocalId {
        let actual = match cx.fb.local_ty(l) {
            Some(Ty::I32) => Some(Scalar::I32),
            Some(Ty::I64) => Some(Scalar::I64),
            Some(Ty::F64) => Some(Scalar::F64),
            Some(Ty::Ptr) => Some(Scalar::Ptr),
            _ => None,
        };
        match (actual, ty) {
            (Some(a), t) if a == t => l,
            (Some(a), t) if a.is_int() && t.is_int() => cx.fb.convert(t, Value::Local(l)),
            _ => l,
        }
    }

    /// Creates an `Any` box owning the word `w` and records it in a per-site view slot in the
    /// function. The LIR reference counting treats `Agg -> Any` as a view of the by-value source
    /// (which owns no reference and has no `drop` in the backend), so the creation reference is
    /// released on every return path and when the slot is overwritten by a later loop iteration.
    fn view_box(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, w: Value<'ctx>) -> LocalId {
        let slot = cx.fb.new_view_slot();
        let desc = self.statics.desc(DescKey {
            kind: emela_runtime_c::abi::EM_KIND_FIELDS,
            nfields: 1,
            tag: 0,
            enum_id: -1,
            name: "box".to_owned(),
            show: None,
            refs: vec![true],
            value_size: 0,
        });
        let desc_p = cx.fb.data(desc);
        let one = cx.fb.i64(1);
        let obj = self.ext_word(
            cx,
            RuntimeFn::Alloc,
            vec![Value::Local(desc_p), Value::Local(one)],
        );
        cx.fb.store_with(
            Scalar::I64,
            Value::Local(obj),
            crate::layout::slot_offset(0),
            w,
            StoreMeta::tagged(TbaaTag::HeapSlot),
        );
        let old = cx.fb.copy(Ty::Ptr, Value::Local(slot));
        let null = cx.fb.null();
        let is_null = cx.fb.cmp(
            crate::types::CmpOp::Eq,
            Scalar::Ptr,
            Value::Local(old),
            Value::Local(null),
        );
        let drop_b = cx.fb.block();
        let cont_b = cx.fb.block();
        cx.fb.br_if(Value::Local(is_null), cont_b, drop_b);
        cx.fb.at(drop_b);
        self.ext_void(cx, RuntimeFn::Drop, vec![Value::Local(old)]);
        cx.fb.br(cont_b);
        cx.fb.at(cont_b);
        cx.fb.assign(slot, Value::Local(obj));
        obj
    }

    /// Releases the creation references of the `Agg -> Any` boxes of the current function.
    fn release_views(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>) {
        let slots = cx.fb.view_slots();
        for slot in slots {
            let p = cx.fb.copy(Ty::Ptr, Value::Local(slot));
            let null = cx.fb.null();
            let is_null = cx.fb.cmp(
                crate::types::CmpOp::Eq,
                Scalar::Ptr,
                Value::Local(p),
                Value::Local(null),
            );
            let drop_b = cx.fb.block();
            let cont_b = cx.fb.block();
            cx.fb.br_if(Value::Local(is_null), cont_b, drop_b);
            cx.fb.at(drop_b);
            self.ext_void(cx, RuntimeFn::Drop, vec![Value::Local(p)]);
            let z = cx.fb.null();
            cx.fb.assign(slot, Value::Local(z));
            cx.fb.br(cont_b);
            cx.fb.at(cont_b);
        }
    }

    fn word(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, o: &Operand) -> LocalId {
        if let Operand::Var(v) = o
            && let Some(id) = self.values.agg(cx.f.vars[*v].ty)
        {
            let boxed = self.box_agg(cx, id, Value::Local(cx.v(*v)));
            return cx.fb.bitcast(Scalar::I64, Value::Local(boxed));
        }
        let v = self.operand(cx, o);
        match Self::operand_repr(cx.f, o) {
            Repr::F64 => cx.fb.bitcast(Scalar::I64, v),
            Repr::Void => cx.fb.i64(0),
            Repr::I32 => cx.fb.convert(Scalar::I64, v),
            Repr::I64 => cx.fb.copy(Ty::I64, v),
            Repr::Ref => cx.fb.bitcast(Scalar::I64, v),
        }
    }

    /// Reads a scalar of `repr` from `base + offset`, as a builder local of the LIR var's ABI type.
    fn load(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        repr: Repr,
        base: Value<'ctx>,
        offset: i64,
    ) -> LocalId {
        self.load_fb(&mut cx.fb, repr, base, offset)
    }

    fn load_fb(
        &mut self,
        fb: &mut FnBuilder<'ctx, 'v, 'm>,
        repr: Repr,
        base: Value<'ctx>,
        offset: i64,
    ) -> LocalId {
        let scalar = crate::layout::word_scalar(repr);
        let l = fb.load_with(scalar, base, offset, LoadMeta::tagged(TbaaTag::HeapSlot));
        if repr == Repr::Ref {
            fb.bitcast(Scalar::Ptr, Value::Local(l))
        } else {
            l
        }
    }

    /// The address of a global runtime symbol (`em_defect`, `em_failure`, descriptors).
    fn global(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, g: RuntimeGlobal) -> LocalId {
        self.global_fb(&mut cx.fb, g)
    }

    fn global_fb(&mut self, fb: &mut FnBuilder<'ctx, 'v, 'm>, g: RuntimeGlobal) -> LocalId {
        let value = self.runtime_global(g);
        fb.data(value)
    }

    fn function(
        &mut self,
        lid: LirFnId,
        fid: FunctionValue<'ctx>,
        id: FunctionValue<'ctx>,
        f: &'m LirFunction,
    ) {
        let Some(body) = f.body else {
            self.internal(format!("fn {} has no body", f.name));
            return;
        };
        let machine = is_machine(f);
        let base_sig = self.lir_sig(f);
        let sig = if machine {
            let mut params = vec![Ty::Ptr, Ty::I64];
            params.extend(base_sig.params.iter().copied());
            Sig::new(params, base_sig.ret)
        } else {
            base_sig
        };
        let mut fb = FnBuilder::new(self.context, self.values, id, sig, self.metadata);
        let body_entry = fb.current_id();
        let dispatch = if machine { Some(fb.block()) } else { None };
        if let Some(d) = dispatch {
            fb.set_entry(d);
        }
        // Parameters are locals `0..sig.params.len()`. For a state machine, locals 0 and 1
        // are `em_fr` and `em_in`, so LIR parameter `i` is local `2 + i`. Map by `VarId` rather
        // than by position: closure conversion can allocate non-parameter variables before a
        // lifted function's parameters.
        let offset = usize::from(machine) * 2;
        let param_locals: FxHashMap<VarId, LocalId> = f
            .params
            .iter()
            .enumerate()
            .map(|(i, &v)| (v, LocalId::new((offset + i) as u32)))
            .collect();
        let vars: Vec<LocalId> = f
            .vars
            .iter()
            .enumerate()
            .map(|(l, (_, v))| {
                let vid = VarId::from_raw(la_arena::RawIdx::from(l as u32));
                match param_locals.get(&vid) {
                    Some(&local) => local,
                    None => fb.local(self.values.nir_ty(v.ty)),
                }
            })
            .collect();
        let mut cx = Cx {
            lir_fid: lid,
            f,
            fb,
            vars,
            labels: HashMap::new(),
            loops: Vec::new(),
            machine: if machine {
                self.machines.get(&lid).copied()
            } else {
                None
            },
            resumes: Vec::new(),
            resume_blocks: Vec::new(),
            cell: None,
            owned_append: false,
        };
        self.seq(&mut cx, body, None);
        let resumes = std::mem::take(&mut cx.resumes);
        let resume_blocks = std::mem::take(&mut cx.resume_blocks);
        if let Some(d) = dispatch {
            cx.fb.at(d);
            self.resume_dispatch(&mut cx, &resumes, &resume_blocks, body_entry);
        }
        cx.fb.finish();
        if machine {
            self.machine_wrappers(lid);
            self.resume_wrapper(lid);
        }
        if f.constant {
            self.const_wrapper(fid, f, lid);
        }
    }

    fn seq(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, id: SeqId, y: Option<Yield>) {
        let seq = &cx.f.seqs[id];
        let mut i = 0;
        while i < seq.stmts.len() {
            let first = seq.stmts[i];
            if let Some(drop) = self.owned_appends.paired_drop(cx.lir_fid, first)
                && seq.stmts.get(i + 1) == Some(&drop)
            {
                cx.owned_append = true;
                self.stmt(cx, first);
                cx.owned_append = false;
                i += 2;
            } else {
                self.stmt(cx, first);
                i += 1;
            }
        }
        self.term(cx, &seq.term, y);
    }

    fn term(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, term: &Term, y: Option<Yield>) {
        match term {
            Term::Yield(v) => {
                let Some(y) = y else {
                    self.internal(format!("yield without a target in {}", cx.f.name));
                    return;
                };
                if let (Some(dst), Some(v)) = (y.dst, v) {
                    let v = self.operand(cx, v);
                    self.copy_to(cx, dst, v);
                }
                cx.fb.br(y.end);
            }
            Term::Return(v) => {
                let vals: Vec<Value<'ctx>> = v
                    .iter()
                    .map(|o| self.operand_for(cx, o, cx.f.ret))
                    .collect();
                self.release_views(cx);
                cx.fb.ret(vals);
            }
            Term::Fail(v) => {
                let v = self.operand(cx, v);
                let g = self.global(cx, RuntimeGlobal::Failure);
                cx.fb.store_with(
                    Scalar::Ptr,
                    Value::Local(g),
                    0,
                    v,
                    StoreMeta::tagged(TbaaTag::MutableGlobal),
                );
                cx.ret_dummy(self);
            }
            Term::Break { label, value } => {
                let Some(target) = cx.labels.get(label).copied() else {
                    self.internal(format!("break to an unknown label in {}", cx.f.name));
                    return;
                };
                if let (Some(dst), Some(v)) = (target.dst, value) {
                    let v = self.operand(cx, v);
                    self.copy_to(cx, dst, v);
                }
                cx.fb.br(target.end);
            }
            Term::Recur(args) => {
                let Some((vars, head)) = cx.loops.last().cloned() else {
                    self.internal(format!("recur outside a loop in {}", cx.f.name));
                    return;
                };
                // Parallel assignment: snapshot every new value before writing any loop variable,
                // because a later argument may refer to an earlier loop variable's old value.
                let vals: Vec<LocalId> = args
                    .iter()
                    .zip(&vars)
                    .map(|(a, &var)| {
                        let want = cx.fb.local_ty(var).unwrap();
                        let v = self.operand_for_ty(cx, a, want);
                        let l = match v {
                            Value::Local(l) => l,
                            Value::Const(c) => cx.fb.const_(c),
                            other => cx.fb.copy(want, other),
                        };
                        let ty = cx.fb.local_ty(l).unwrap();
                        cx.fb.copy(ty, Value::Local(l))
                    })
                    .collect();
                for (&v, &val) in vars.iter().zip(&vals) {
                    cx.fb.assign(v, Value::Local(val));
                }
                cx.fb.br(head);
            }
            Term::Unwind => cx.ret_dummy(self),
            Term::Unreachable => cx.unreachable(self),
            Term::Defect(..) => self.internal(format!("defect left in {}", cx.f.name)),
        }
    }

    fn operand_value(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, o: &Operand) -> LocalId {
        let v = self.operand(cx, o);
        match v {
            Value::Local(l) => l,
            Value::Const(c) => cx.fb.const_(c),
            other => cx.fb.copy(Ty::Ptr, other),
        }
    }

    fn stmt(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, id: StmtId) {
        let f = cx.f;
        match &f.stmts[id] {
            Stmt::Let {
                dst,
                value,
                on_defect,
                on_suspend,
            } => {
                if !f.suspends && emela_lir::may_suspend(value) {
                    self.internal(format!("a call that may wait in {}", f.name));
                }
                cx.cell = f.reuse.get(&id).copied();
                self.value(cx, *dst, value);
                if cx.cell.take().is_some() {
                    self.internal(format!("a value that takes no cell in {}", f.name));
                }
                let has_landings = on_suspend.is_some()
                    || on_defect.is_some()
                    || matches!(
                        value,
                        emela_lir::Value::Call {
                            on_fail: Some(_),
                            ..
                        } | emela_lir::Value::Fiber {
                            on_fail: Some(_),
                            ..
                        }
                    );
                if !has_landings {
                    return;
                }
                let cont = cx.fb.block();
                // Checks run in the C emitter's order: suspend, defect, then failure. Each check
                // emits its branch in the current block, runs its landing in a separate block
                // that rejoins `cont`, and continues in a fresh `next` block.
                if let Some(edge) = on_suspend {
                    self.suspend_edge(cx, edge, *dst);
                }
                if let Some(landing) = on_defect {
                    let land_b = cx.fb.block();
                    let next_b = cx.fb.block();
                    let g = self.global(cx, RuntimeGlobal::Defect);
                    let d = cx.fb.load_with(
                        Scalar::Ptr,
                        Value::Local(g),
                        0,
                        LoadMeta::tagged(TbaaTag::MutableGlobal),
                    );
                    let null = cx.fb.null();
                    let is_defect = cx.fb.cmp(
                        crate::types::CmpOp::Ne,
                        Scalar::Ptr,
                        Value::Local(d),
                        Value::Local(null),
                    );
                    cx.fb
                        .br_if_weighted(Value::Local(is_defect), land_b, next_b, COLD_THEN);
                    cx.fb.at(land_b);
                    self.seq(cx, *landing, None);
                    if !cx.fb.is_terminated() {
                        cx.fb.br(cont);
                    }
                    cx.fb.at(next_b);
                }
                if let emela_lir::Value::Call {
                    on_fail: Some(on_fail),
                    ..
                }
                | emela_lir::Value::Fiber {
                    on_fail: Some(on_fail),
                    ..
                } = value
                {
                    let land_b = cx.fb.block();
                    let next_b = cx.fb.block();
                    let g = self.global(cx, RuntimeGlobal::Failure);
                    let f_val = cx.fb.load_with(
                        Scalar::Ptr,
                        Value::Local(g),
                        0,
                        LoadMeta::tagged(TbaaTag::MutableGlobal),
                    );
                    let null = cx.fb.null();
                    let is_fail = cx.fb.cmp(
                        crate::types::CmpOp::Ne,
                        Scalar::Ptr,
                        Value::Local(f_val),
                        Value::Local(null),
                    );
                    cx.fb
                        .br_if_weighted(Value::Local(is_fail), land_b, next_b, COLD_THEN);
                    cx.fb.at(land_b);
                    match on_fail {
                        OnFail::Handle { error, body } => {
                            let g = self.global(cx, RuntimeGlobal::Failure);
                            let f_val = cx.fb.load_with(
                                Scalar::Ptr,
                                Value::Local(g),
                                0,
                                LoadMeta::tagged(TbaaTag::MutableGlobal),
                            );
                            cx.fb.assign(cx.v(*error), Value::Local(f_val));
                            let zero = cx.fb.null();
                            cx.fb.store_with(
                                Scalar::Ptr,
                                Value::Local(g),
                                0,
                                Value::Local(zero),
                                StoreMeta::tagged(TbaaTag::MutableGlobal),
                            );
                            self.seq(cx, *body, None);
                        }
                        _ => self.internal(format!("Flow IR failure edge in {}", f.name)),
                    }
                    if !cx.fb.is_terminated() {
                        cx.fb.br(cont);
                    }
                    cx.fb.at(next_b);
                }
                cx.fb.br(cont);
                cx.fb.at(cont);
            }
            Stmt::If {
                dst,
                cond,
                then,
                else_,
            } => {
                let then_b = cx.fb.block();
                let else_b = cx.fb.block();
                let end_b = cx.fb.block();
                let cond = self.operand(cx, cond);
                cx.fb.br_if(cond, then_b, else_b);
                let y = Yield {
                    dst: *dst,
                    end: end_b,
                };
                cx.fb.at(then_b);
                self.seq(cx, *then, Some(y));
                cx.fb.at(else_b);
                self.seq(cx, *else_, Some(y));
                cx.fb.at(end_b);
            }
            Stmt::Switch {
                dst,
                on,
                cases,
                default,
            } => {
                let end_b = cx.fb.block();
                let y = Yield {
                    dst: *dst,
                    end: end_b,
                };
                let mut arms = Vec::new();
                for case in cases {
                    let b = cx.fb.block();
                    arms.push((case.keys.clone(), b, case.body));
                }
                let def_b = cx.fb.block();
                let (scrutinee, ty) = match on {
                    SwitchOn::Tag(v) => {
                        if self.values.agg(f.vars[*v].ty).is_some() {
                            // A by-value record has one constructor.
                            let zero = cx.fb.i32(0);
                            (Value::Local(zero), Scalar::I32)
                        } else {
                            let base = Value::Local(cx.v(*v));
                            if f.vars[*v].repr == Repr::Ref {
                                let t = self.ext_word(cx, RuntimeFn::Tag, vec![base]);
                                (Value::Local(t), Scalar::I32)
                            } else {
                                (base, Scalar::I32)
                            }
                        }
                    }
                    SwitchOn::Lit(v) => {
                        let t = f.vars[*v].repr;
                        (Value::Local(cx.v(*v)), crate::layout::word_scalar(t))
                    }
                };
                let mut pairs = Vec::new();
                for (keys, b, _) in &arms {
                    for key in keys {
                        let k = match key {
                            emela_lir::CaseKey::Variant(k) => *k as i64,
                            emela_lir::CaseKey::Lit(c) => match c {
                                emela_lir::Const::Int(n) => *n as i64,
                                emela_lir::Const::Int64(n) => *n,
                                emela_lir::Const::Bool(b) => i64::from(*b),
                                _ => {
                                    self.internal("non-integer switch key");
                                    0
                                }
                            },
                        };
                        pairs.push((k, *b));
                    }
                }
                cx.fb.switch(scrutinee, ty, pairs, def_b);
                for (_, b, body) in arms {
                    cx.fb.at(b);
                    self.seq(cx, body, Some(y));
                }
                cx.fb.at(def_b);
                match default {
                    Some(d) => self.seq(cx, *d, Some(y)),
                    None => cx.unreachable(self),
                }
                cx.fb.at(end_b);
            }
            Stmt::Loop {
                dst,
                vars,
                inits,
                body,
            } => {
                let head = cx.fb.block();
                let end_b = cx.fb.block();
                let locals: Vec<LocalId> = vars.iter().map(|&v| cx.v(v)).collect();
                for (&v, init) in vars.iter().zip(inits) {
                    let init = self.operand(cx, init);
                    self.copy_to(cx, v, init);
                }
                cx.fb.br(head);
                cx.fb.at(head);
                cx.loops.push((locals, head));
                self.seq(
                    cx,
                    *body,
                    Some(Yield {
                        dst: *dst,
                        end: end_b,
                    }),
                );
                cx.loops.pop();
                cx.fb.at(end_b);
            }
            Stmt::Block { dst, label, body } => {
                let end_b = cx.fb.block();
                cx.labels.insert(
                    *label,
                    Yield {
                        dst: *dst,
                        end: end_b,
                    },
                );
                self.seq(
                    cx,
                    *body,
                    Some(Yield {
                        dst: *dst,
                        end: end_b,
                    }),
                );
                cx.fb.at(end_b);
            }
            Stmt::Protect { .. } => self.internal(format!("protect left in {}", f.name)),
            Stmt::Dup(v) => {
                // A by-value aggregate has only scalar leaves and owns nothing.
                if self.values.agg(f.vars[*v].ty).is_some() {
                    return;
                }
                let val = Value::Local(cx.v(*v));
                self.ext_void(cx, RuntimeFn::Dup, vec![val]);
            }
            Stmt::Drop(v) => {
                if self.values.agg(f.vars[*v].ty).is_some() {
                    return;
                }
                if let Some(unpack) = f.unpacks.get(&id) {
                    self.unpack(cx, *v, unpack);
                    return;
                }
                let op: RuntimeFn = match f.drop_kinds.get(&id) {
                    Some(DropKind::Cell(slots)) => {
                        let n = cx.fb.i64(*slots as i64);
                        self.ext_void(
                            cx,
                            RuntimeFn::CellDrop,
                            vec![Value::Local(cx.v(*v)), Value::Local(n)],
                        );
                        return;
                    }
                    Some(DropKind::Static) => return,
                    Some(DropKind::Block) => RuntimeFn::DropBlock,
                    Some(DropKind::Generic) | None => RuntimeFn::Drop,
                };
                self.ext_void(cx, op, vec![Value::Local(cx.v(*v))]);
            }
        }
    }

    fn unpack(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, v: VarId, unpack: &Unpack) {
        let f = cx.f;
        let v = Value::Local(cx.v(v));
        let uniq = self.ext_word(cx, RuntimeFn::Unique, vec![v]);
        let then_b = cx.fb.block();
        let else_b = cx.fb.block();
        let end_b = cx.fb.block();
        let zero = cx.fb.i32(0);
        let is_uniq = cx.fb.cmp(
            crate::types::CmpOp::Ne,
            Scalar::I32,
            Value::Local(uniq),
            Value::Local(zero),
        );
        cx.fb.br_if(Value::Local(is_uniq), then_b, else_b);
        cx.fb.at(then_b);
        // A moved value held by value owns nothing: its slot in the matched cell is a box that
        // nothing takes over, so drop the box and do not `dup` the moved local.
        let mut rest = unpack.rest.clone();
        for &(slot, x) in &unpack.moved {
            if self.values.agg(f.vars[x].ty).is_some() {
                rest.push(slot);
            }
        }
        rest.sort_unstable();
        for slot in rest {
            let p = cx.fb.load_with(
                Scalar::Ptr,
                v,
                crate::layout::slot_offset(slot as i64),
                LoadMeta::tagged(TbaaTag::HeapSlot),
            );
            self.ext_void(cx, RuntimeFn::Drop, vec![Value::Local(p)]);
        }
        match unpack.cell {
            Some(cell) => cx.fb.assign(cx.v(cell), v),
            None => {
                let n = cx.fb.i64(unpack.slots as i64);
                self.ext_void(cx, RuntimeFn::CellFree, vec![v, Value::Local(n)]);
            }
        }
        cx.fb.br(end_b);
        cx.fb.at(else_b);
        for &(_, x) in &unpack.moved {
            if self.values.agg(f.vars[x].ty).is_some() {
                continue;
            }
            let l = Value::Local(cx.v(x));
            self.ext_void(cx, RuntimeFn::Dup, vec![l]);
        }
        self.ext_void(cx, RuntimeFn::DropShared, vec![v]);
        if let Some(cell) = unpack.cell {
            let null = cx.fb.null();
            cx.fb.assign(cx.v(cell), Value::Local(null));
        }
        cx.fb.br(end_b);
        cx.fb.at(end_b);
    }

    fn suspend_edge(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        edge: &emela_lir::Suspend,
        dst: Option<VarId>,
    ) {
        let f = cx.f;
        let Some(machine) = cx.machine else {
            self.internal(format!(
                "a suspension edge outside a state machine in {}",
                f.name
            ));
            return;
        };
        let mut refs = vec![false, false, true];
        refs.extend(edge.saved.iter().map(|&v| f.vars[v].repr == Repr::Ref));
        let desc = self.statics.desc(DescKey {
            kind: emela_runtime_c::abi::EM_KIND_FIELDS,
            nfields: refs.len(),
            tag: 0,
            enum_id: -1,
            name: crate::names::display_name(&f.name).to_owned(),
            show: None,
            refs,
            value_size: 0,
        });
        let flag = self.ext_word(cx, RuntimeFn::Suspending, vec![]);
        let zero = cx.fb.i32(0);
        let is_susp = cx.fb.cmp(
            crate::types::CmpOp::Ne,
            Scalar::I32,
            Value::Local(flag),
            Value::Local(zero),
        );
        let susp_b = cx.fb.block();
        let skip_b = cx.fb.block();
        cx.fb.br_if(Value::Local(is_susp), susp_b, skip_b);
        cx.fb.at(susp_b);
        let desc_p = cx.fb.data(desc);
        let resume_p = cx.fb.func(machine);
        let state = cx.fb.i32(edge.state as i32);
        let nsaved = cx.fb.i64(edge.saved.len() as i64);
        let fr = self.ext_word(
            cx,
            RuntimeFn::FrameNew,
            vec![
                Value::Local(desc_p),
                Value::Local(resume_p),
                Value::Local(state),
                Value::Local(nsaved),
            ],
        );
        for (i, &v) in edge.saved.iter().enumerate() {
            let w = self.word(cx, &Operand::Var(v));
            cx.fb.store_with(
                Scalar::I64,
                Value::Local(fr),
                crate::layout::slot_offset(3 + i as i64),
                Value::Local(w),
                StoreMeta::tagged(TbaaTag::HeapSlot),
            );
        }
        self.ext_void(cx, RuntimeFn::FramePush, vec![Value::Local(fr)]);
        cx.ret_dummy(self);
        cx.fb.at(skip_b);
        // The resume label of this point: the `_sm` entry dispatches directly here.
        let resume_block = cx.fb.block();
        cx.fb.br(resume_block);
        cx.fb.at(resume_block);
        cx.resumes.push(ResumePoint {
            state: edge.state,
            saved: edge
                .saved
                .iter()
                .map(|&v| (cx.v(v), f.vars[v].repr, self.values.agg(f.vars[v].ty)))
                .collect(),
            dst: dst.map(|d| (cx.v(d), f.vars[d].repr, self.values.agg(f.vars[d].ty))),
        });
        cx.resume_blocks.push(resume_block);
    }
}

pub(super) fn is_machine(f: &LirFunction) -> bool {
    f.suspends
        && f.body.is_some()
        && f.stmts.iter().any(|(_, s)| {
            matches!(
                s,
                Stmt::Let {
                    on_suspend: Some(_),
                    ..
                }
            )
        })
}

/// The destination locals of a call returning `ty`: two `I64` locals for the two integer
/// registers of `em_bytes` (`Ty::Pair`), none for `Void`, and one local of `ty` otherwise.
pub(in crate::emit) fn ret_locals(fb: &mut FnBuilder<'_, '_, '_>, ty: Ty) -> Vec<LocalId> {
    match ty {
        Ty::Void => Vec::new(),
        Ty::Pair => (0..2).map(|_| fb.local(Ty::I64)).collect(),
        _ => vec![fb.local(ty)],
    }
}

/// The runtime's constant for a representation (`EM_REPR_*` in `emela_runtime.h`).
pub(crate) fn repr_code(r: Repr) -> i32 {
    emela_runtime_c::abi::repr_code(r) as i32
}
