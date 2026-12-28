//! LIR (`Stage::RefCounted`) → internal SSA intermediate representation lowering.
//!
//! This lowers the Heap IR into the LLVM backend's private typed SSA IR (basic blocks, instructions
//! and data objects) with the shared Layer 6 by-value representation. It is not shared with the C
//! or WASM emitters: no C syntax, no C-specific by-value struct layout, no program-specific C glue.

mod builtin;
mod entry;
mod expr;
mod values;

use crate::nir::{
    BlockId, Callee, Const, DataId, ExternId, FuncId, FunctionBuilder, Linkage, LocalId, Module,
    Op, Sig, Term as NirTerm, Ty, Value,
};
use emela_lir::{
    DropKind, FnId as LirFnId, Function as LirFunction, LabelId, Module as LirModule, OnFail,
    Operand, Repr, SeqId, Stage, Stmt, StmtId, SwitchOn, Term, Unpack, VarId,
    analysis::owned_append::OwnedAppends,
};
use rustc_hash::FxHashMap;

use crate::nir::abi;
use crate::nir::layout::{self, DescKey, Statics};
use crate::nir::values::Values;
use crate::nir::{LowerError, LowerErrorKind};

/// The output of [`lower`]: the NIR module plus the host C files it needs.
#[derive(Debug, Clone)]
pub struct Output {
    pub nir: crate::nir::Module,
    pub bundled: Vec<(String, String)>,
    pub host_files: Vec<String>,
}

/// What runs the program: `main` and its exports, or the test functions.
#[derive(Debug, Clone)]
pub enum Run {
    Main(Option<LirFnId>, Vec<(LirFnId, Vec<String>)>),
    Tests(Vec<(String, LirFnId)>),
}

impl Run {
    /// The functions the output calls first: `main`, then the exports, or the tests in order.
    pub fn roots(&self) -> Vec<LirFnId> {
        match self {
            Run::Main(main, exports) => main
                .iter()
                .copied()
                .chain(exports.iter().map(|(id, _)| *id))
                .collect(),
            Run::Tests(tests) => tests.iter().map(|&(_, id)| id).collect(),
        }
    }

    /// Replaces the roots with their indices after
    /// [`prune_functions`](emela_lir::analysis::reach::prune_functions).
    pub fn set_roots(&mut self, roots: &[LirFnId]) {
        let mut roots = roots.iter().copied();
        match self {
            Run::Main(main, exports) => {
                if main.is_some() {
                    *main = roots.next();
                }
                for (id, _) in exports {
                    *id = roots.next().expect("an export is a root");
                }
            }
            Run::Tests(tests) => {
                for (_, id) in tests {
                    *id = roots.next().expect("a test is a root");
                }
            }
        }
    }
}

/// Where a `yield` or `break` goes in the NIR CFG.
#[derive(Clone, Copy)]
struct Yield {
    dst: Option<VarId>,
    end: BlockId,
}

/// One saved variable of a state-machine resume point: its NIR local, ABI representation and
/// optional by-value aggregate layout (the frame slot holds a box of it).
struct ResumePoint {
    state: u32,
    saved: Vec<(LocalId, Repr, Option<crate::nir::AggId>)>,
    dst: Option<(LocalId, Repr, Option<crate::nir::AggId>)>,
}

/// The function being lowered.
struct Cx<'a> {
    lir_fid: LirFnId,
    f: &'a LirFunction,
    fb: FunctionBuilder,
    vars: Vec<LocalId>,
    labels: FxHashMap<LabelId, Yield>,
    /// Loop variables as NIR locals, and the loop head block.
    loops: Vec<(Vec<LocalId>, BlockId)>,
    machine: Option<FuncId>,
    /// Resume points, in the order their suspension edges appear.
    resumes: Vec<ResumePoint>,
    /// The basic block of each resume point (where `_sm` jumps when restoring a frame).
    resume_blocks: Vec<BlockId>,
    cell: Option<VarId>,
    /// Set while lowering the `String.append` half of an [`OwnedAppends`] pair.
    owned_append: bool,
}

impl Cx<'_> {
    fn v(&self, v: VarId) -> LocalId {
        self.vars[ix(v)]
    }

    fn ret_dummy(&mut self) {
        let ret = self.fb.func.sig.ret;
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
                let z = self.fb.ins(Ty::Agg(id), Op::AggZero(id));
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

    fn unreachable(&mut self, lower: &mut Lowerer<'_>) {
        let e = lower.ext("em_unreachable");
        lower.call(
            self,
            Vec::new(),
            Callee::Extern(e),
            Sig::new([], Ty::Void),
            Vec::new(),
        );
        self.fb.unreachable();
    }
}

struct Lowerer<'m> {
    lir: &'m LirModule,
    scheduler: &'m [LirFnId],
    statics: Statics<'m>,
    /// NIR function index for each LIR function (all declared upfront).
    funcs: Vec<FuncId>,
    /// NIR `_sm` state machine function for each LIR function that needs one.
    machines: FxHashMap<LirFnId, FuncId>,
    /// NIR `_init` const body for each constant LIR function.
    inits: FxHashMap<LirFnId, FuncId>,
    /// NIR `_resume` wrapper for each state machine.
    resumes: FxHashMap<LirFnId, FuncId>,
    /// `em_const` data cell for each constant LIR function.
    const_cells: FxHashMap<FuncId, DataId>,
    /// Entry thunks for main/tests/exports.
    thunks: FxHashMap<LirFnId, FuncId>,
    errors: Vec<LowerError>,
    bundled: Vec<String>,
    host_files: Vec<String>,
    cleanup: Option<FuncId>,
    error_shows: FxHashMap<emela_core::EnumId, FuncId>,
    /// The Layer 6 by-value layouts from the shared `emela_lir` analysis.
    values: Values<'m>,
    /// Owned `String.append` + `Drop` pairs shared by the C and LLVM backends.
    owned_appends: OwnedAppends,
}

pub(crate) fn ix<T>(id: la_arena::Idx<T>) -> usize {
    u32::from(id.into_raw()) as usize
}

pub fn lower(
    lir: &LirModule,
    entry: &Run,
    scheduler: &[LirFnId],
) -> Result<Output, Vec<LowerError>> {
    let mut module = Module::default();
    assert_eq!(
        lir.stage,
        Stage::RefCounted,
        "the NIR lowerer reads the Heap IR"
    );
    let values = Values::new(lir, scheduler, &entry.roots());
    for agg in values.all_aggs() {
        module.add_agg(agg.clone());
    }

    let mut lower = Lowerer {
        lir,
        scheduler,
        statics: Statics::new(&mut module),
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
        values,
        owned_appends: OwnedAppends::analyze(lir),
    };

    // Declare all LIR functions first, so calls (including recursion) have stable indices.
    for (id, f) in lir.functions.iter() {
        let name = crate::nir::names::function(ix(id), &f.name);
        let sig = lower.lir_sig(f);
        let sig = sig.clone();
        let fid = lower.declare(name, Linkage::Internal, sig.clone());
        lower.funcs.push(fid);
        if f.constant {
            let init = lower.declare(
                format!(
                    "{}_{}",
                    crate::nir::names::function(ix(id), &f.name),
                    "init"
                ),
                Linkage::Internal,
                sig.clone(),
            );
            lower.inits.insert(id, init);
        }
        if is_machine(f) {
            let mut sm_params = vec![Ty::Ptr, Ty::I64];
            sm_params.extend(sig.params.iter().copied());
            let sm = lower.declare(
                format!("{}_{}", crate::nir::names::function(ix(id), &f.name), "sm"),
                Linkage::Internal,
                Sig::new(sm_params, sig.ret),
            );
            lower.machines.insert(id, sm);
            let resume = lower.declare(
                format!(
                    "{}_{}",
                    crate::nir::names::function(ix(id), &f.name),
                    "resume"
                ),
                Linkage::Internal,
                Sig::new([Ty::Ptr, Ty::I64], Ty::I64),
            );
            lower.resumes.insert(id, resume);
        }
    }
    lower.error_shows = lir
        .error_shows
        .iter()
        .map(|&(e, fid)| (e, lower.funcs[ix(fid)]))
        .collect();
    let funcs = lower.funcs.clone();
    let inits = lower.inits.clone();
    let machines = lower.machines.clone();

    for ((lid, f), &fid) in lir.functions.iter().zip(&funcs) {
        if let Some(ext) = &f.external {
            lower.external(fid, f, ext);
        } else if f.constant {
            // A constant's body lives in its `_init` function; `fid` is the memoising wrapper.
            let init = inits[&lid];
            lower.function(fid, init, f);
        } else if let Some(&sm) = machines.get(&lid) {
            // A suspending function's body lives in its `_sm` function; `fid` is the wrapper.
            lower.function(fid, sm, f);
        } else {
            lower.function(fid, fid, f);
        }
    }

    lower.scheduler();
    lower.cleanup();
    match entry {
        Run::Main(main, exports) => {
            if let Some(id) = main {
                lower.entry_thunk(*id);
            }
            lower.exports(exports);
            lower.main_func(*main);
        }
        Run::Tests(tests) => lower.test_main(tests),
    }

    if lower.errors.is_empty() {
        let nir = lower.statics.module();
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
        Ok(Output {
            nir: std::mem::take(nir),
            bundled,
            host_files,
        })
    } else {
        Err(lower.errors)
    }
}

impl<'m> Lowerer<'m> {
    fn nir_ty(&self, ty: emela_core::TypeId) -> Ty {
        self.values.nir_ty(ty)
    }

    fn lir(&self) -> &'m LirModule {
        &self.lir
    }

    fn core(&self) -> &'m emela_core::Module {
        &self.lir().core
    }

    fn declare(&mut self, name: String, linkage: Linkage, sig: Sig) -> FuncId {
        self.statics.module().add_function(crate::nir::Function {
            name,
            linkage,
            sig: sig.clone(),
            locals: sig.params.clone(),
            entry: 0,
            blocks: vec![crate::nir::Block {
                insts: Vec::new(),
                term: NirTerm::Unreachable,
            }],
        })
    }

    fn define(&mut self, id: FuncId, fb: FunctionBuilder) {
        self.statics.module().functions[id as usize] = crate::nir::ssa::construct(fb.finish());
    }

    fn ext(&mut self, name: &str) -> ExternId {
        abi::ext(self.statics.module(), name)
    }

    fn call(
        &mut self,
        cx: &mut Cx<'_>,
        dst: Vec<LocalId>,
        callee: Callee,
        sig: Sig,
        args: Vec<Value>,
    ) {
        cx.fb.call(dst, callee, sig, args);
    }

    fn ext_call_fb(
        &mut self,
        fb: &mut FunctionBuilder,
        name: &str,
        args: Vec<Value>,
    ) -> Vec<LocalId> {
        let e = self.ext(name);
        let sig = self.statics.module().externs[e as usize].sig.clone();
        let dst = ret_locals(fb, sig.ret);
        fb.call(dst.clone(), Callee::Extern(e), sig, args);
        dst
    }

    fn ext_void(&mut self, cx: &mut Cx<'_>, name: &str, args: Vec<Value>) {
        self.ext_call_fb(&mut cx.fb, name, args);
    }

    fn ext_void_fb(&mut self, fb: &mut FunctionBuilder, name: &str, args: Vec<Value>) {
        self.ext_call_fb(fb, name, args);
    }

    fn ext_word(&mut self, cx: &mut Cx<'_>, name: &str, args: Vec<Value>) -> LocalId {
        self.ext_word_fb(&mut cx.fb, name, args)
    }

    fn ext_word_fb(&mut self, fb: &mut FunctionBuilder, name: &str, args: Vec<Value>) -> LocalId {
        self.ext_call_fb(fb, name, args)
            .into_iter()
            .next()
            .unwrap_or_else(|| panic!("void runtime call `{name}` used as a word"))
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
            format!("internal error in the NIR lowerer: {}", message.into()),
        ));
    }

    fn operand(&mut self, cx: &Cx<'_>, o: &Operand) -> Value {
        match o {
            Operand::Var(v) => Value::Local(cx.v(*v)),
            Operand::Const(c) => match c {
                emela_lir::Const::Int(n) => Value::Const(Const::I32(*n)),
                emela_lir::Const::Int64(n) => Value::Const(Const::I64(*n)),
                emela_lir::Const::Float(x) => Value::Const(Const::F64Bits(x.to_bits())),
                emela_lir::Const::Bool(b) => Value::Const(Const::I32(i32::from(*b))),
                emela_lir::Const::String(s) => {
                    let d = self.statics.literal(s.as_bytes());
                    Value::Data(d)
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
    /// Coerces an integer local of a different width to `ty`, so NIR arithmetic operands always
    /// agree with their declared scalar type.
    pub(super) fn scalar_arg(
        &mut self,
        cx: &mut Cx<'_>,
        l: LocalId,
        ty: crate::nir::Scalar,
    ) -> LocalId {
        let actual = match cx.fb.func.local_ty(l) {
            Some(Ty::I32) => Some(crate::nir::Scalar::I32),
            Some(Ty::I64) => Some(crate::nir::Scalar::I64),
            Some(Ty::F64) => Some(crate::nir::Scalar::F64),
            Some(Ty::Ptr) => Some(crate::nir::Scalar::Ptr),
            _ => None,
        };
        match (actual, ty) {
            (Some(a), t) if a == t => l,
            (Some(a), t) if a.is_int() && t.is_int() => cx.fb.convert(t, l),
            _ => l,
        }
    }

    fn word(&mut self, cx: &mut Cx<'_>, o: &Operand) -> LocalId {
        if let Operand::Var(v) = o
            && let Some(id) = self.values.agg(cx.f.vars[*v].ty)
        {
            let boxed = self.box_agg(cx, id, Value::Local(cx.v(*v)));
            return cx.fb.bitcast(crate::nir::Scalar::I64, Value::Local(boxed));
        }
        let v = self.operand(cx, o);
        match Self::operand_repr(cx.f, o) {
            Repr::F64 => cx.fb.bitcast(crate::nir::Scalar::I64, v),
            Repr::Void => cx.fb.i64(0),
            Repr::I32 => {
                let w = cx.fb.local(Ty::I64);
                cx.fb.op(
                    vec![w],
                    Op::Convert {
                        value: v,
                        to: crate::nir::Scalar::I64,
                    },
                );
                w
            }
            Repr::I64 => cx.fb.copy(Ty::I64, v),
            Repr::Ref => cx.fb.bitcast(crate::nir::Scalar::I64, v),
        }
    }

    /// Reads a scalar of `repr` from `base + offset`, as an NIR local of the LIR var's ABI type.
    fn load(&mut self, cx: &mut Cx<'_>, repr: Repr, base: Value, offset: i64) -> LocalId {
        self.load_fb(&mut cx.fb, repr, base, offset)
    }

    fn load_fb(
        &mut self,
        fb: &mut FunctionBuilder,
        repr: Repr,
        base: Value,
        offset: i64,
    ) -> LocalId {
        let scalar = layout::word_scalar(repr);
        let l = fb.load(scalar, base, offset);
        if repr == Repr::Ref {
            fb.bitcast(crate::nir::Scalar::Ptr, Value::Local(l))
        } else {
            l
        }
    }

    /// `em_defect` / `em_failure` global address.
    fn global(&mut self, cx: &mut Cx<'_>, name: &str) -> LocalId {
        self.global_fb(&mut cx.fb, name)
    }

    fn global_fb(&mut self, fb: &mut FunctionBuilder, name: &str) -> LocalId {
        let e = self.ext(name);
        fb.ins(Ty::Ptr, Op::AddrOfExtern(e))
    }

    fn function(&mut self, fid: FuncId, id: FuncId, f: &'m LirFunction) {
        let Some(body) = f.body else {
            self.internal(format!("fn {} has no body", f.name));
            return;
        };
        let machine = is_machine(f);
        let sig = if machine {
            let mut params = vec![Ty::Ptr, Ty::I64];
            params.extend(self.lir_sig(f).params);
            Sig::new(params, self.lir_sig(f).ret)
        } else {
            self.lir_sig(f)
        };
        let mut fb = FunctionBuilder::new(
            self.statics.module().functions[id as usize].name.clone(),
            Linkage::Internal,
            sig,
        );
        let dispatch = if machine { Some(fb.block()) } else { None };
        let body_entry = if machine { fb.block() } else { fb.current() };
        if let Some(d) = dispatch {
            fb.func.entry = d;
        }
        fb.at(body_entry);
        // NIR parameters are locals `0..sig.params.len()`. For a state machine, locals 0 and 1
        // are `em_fr` and `em_in`, so LIR parameter `i` is local `2 + i`. Map by `VarId` rather
        // than by position: closure conversion can allocate non-parameter variables before a
        // lifted function's parameters.
        let offset = usize::from(machine) * 2;
        let param_locals: FxHashMap<VarId, LocalId> = f
            .params
            .iter()
            .enumerate()
            .map(|(i, &v)| (v, (offset + i) as LocalId))
            .collect();
        let vars: Vec<LocalId> = f
            .vars
            .iter()
            .enumerate()
            .map(|(l, (_, v))| {
                let vid = VarId::from_raw(la_arena::RawIdx::from(l as u32));
                match param_locals.get(&vid) {
                    Some(&local) => local,
                    None => fb.local(self.nir_ty(v.ty)),
                }
            })
            .collect();
        let mut cx = Cx {
            lir_fid: self.find_lir_id(fid),
            f,
            fb,
            vars,
            labels: FxHashMap::default(),
            loops: Vec::new(),
            machine: if machine {
                self.machines.get(&self.find_lir_id(fid)).copied()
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
        self.define(id, cx.fb);
        if machine {
            let lid = self.find_lir_id(fid);
            self.machine_wrappers(lid);
            self.resume_wrapper(lid, &resumes);
        }
        if f.constant {
            self.const_wrapper(fid, f);
        }
    }

    fn find_lir_id(&self, fid: FuncId) -> LirFnId {
        self.funcs
            .iter()
            .position(|&x| x == fid)
            .map(|i| LirFnId::from_raw(la_arena::RawIdx::from(i as u32)))
            .expect("a declared LIR function")
    }

    fn seq(&mut self, cx: &mut Cx<'_>, id: SeqId, y: Option<Yield>) {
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

    fn term(&mut self, cx: &mut Cx<'_>, term: &Term, y: Option<Yield>) {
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
                let vals: Vec<Value> = v
                    .iter()
                    .map(|o| self.operand_for(cx, o, cx.f.ret))
                    .collect();
                cx.fb.ret(vals);
            }
            Term::Fail(v) => {
                let v = self.operand(cx, v);
                let g = self.global(cx, "em_failure");
                cx.fb.store(crate::nir::Scalar::Ptr, Value::Local(g), 0, v);
                cx.ret_dummy();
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
                        let want = cx.fb.func.local_ty(var).unwrap();
                        let v = self.operand_for_ty(cx, a, want);
                        let l = match v {
                            Value::Local(l) => l,
                            _ => {
                                let ty = match v {
                                    Value::Const(c) => c.ty(),
                                    _ => Ty::Ptr,
                                };
                                cx.fb.copy(ty, v)
                            }
                        };
                        let ty = cx.fb.func.local_ty(l).unwrap();
                        cx.fb.copy(ty, Value::Local(l))
                    })
                    .collect();
                for (&v, &val) in vars.iter().zip(&vals) {
                    cx.fb.op(vec![v], Op::Copy(Value::Local(val)));
                }
                cx.fb.br(head);
            }
            Term::Unwind => cx.ret_dummy(),
            Term::Unreachable => cx.unreachable(self),
            Term::Defect(..) => self.internal(format!("defect left in {}", cx.f.name)),
        }
    }

    fn operand_value(&mut self, cx: &mut Cx<'_>, o: &Operand) -> LocalId {
        let v = self.operand(cx, o);
        match v {
            Value::Local(l) => l,
            _ => {
                let ty = match v {
                    Value::Const(c) => c.ty(),
                    _ => Ty::Ptr,
                };
                cx.fb.copy(ty, v)
            }
        }
    }

    fn stmt(&mut self, cx: &mut Cx<'_>, id: StmtId) {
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
                    let g = self.global(cx, "em_defect");
                    let d = cx.fb.load(crate::nir::Scalar::Ptr, Value::Local(g), 0);
                    let null = cx.fb.null();
                    let is_defect = cx.fb.cmp(
                        crate::nir::CmpOp::Ne,
                        crate::nir::Scalar::Ptr,
                        Value::Local(d),
                        Value::Local(null),
                    );
                    cx.fb.br_if(Value::Local(is_defect), land_b, next_b);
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
                    let g = self.global(cx, "em_failure");
                    let f_val = cx.fb.load(crate::nir::Scalar::Ptr, Value::Local(g), 0);
                    let null = cx.fb.null();
                    let is_fail = cx.fb.cmp(
                        crate::nir::CmpOp::Ne,
                        crate::nir::Scalar::Ptr,
                        Value::Local(f_val),
                        Value::Local(null),
                    );
                    cx.fb.br_if(Value::Local(is_fail), land_b, next_b);
                    cx.fb.at(land_b);
                    match on_fail {
                        OnFail::Handle { error, body } => {
                            let g = self.global(cx, "em_failure");
                            let f_val = cx.fb.load(crate::nir::Scalar::Ptr, Value::Local(g), 0);
                            cx.fb.op(vec![cx.v(*error)], Op::Copy(Value::Local(f_val)));
                            let zero = cx.fb.null();
                            cx.fb.store(
                                crate::nir::Scalar::Ptr,
                                Value::Local(g),
                                0,
                                Value::Local(zero),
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
                            (Value::Local(zero), crate::nir::Scalar::I32)
                        } else {
                            let base = Value::Local(cx.v(*v));
                            if f.vars[*v].repr == Repr::Ref {
                                let t = self.ext_word(cx, "em_nrt_tag", vec![base]);
                                (Value::Local(t), crate::nir::Scalar::I32)
                            } else {
                                (base, crate::nir::Scalar::I32)
                            }
                        }
                    }
                    SwitchOn::Lit(v) => {
                        let t = f.vars[*v].repr;
                        (Value::Local(cx.v(*v)), layout::word_scalar(t))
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
                self.ext_void(cx, "em_nrt_dup", vec![val]);
            }
            Stmt::Drop(v) => {
                if self.values.agg(f.vars[*v].ty).is_some() {
                    return;
                }
                if let Some(unpack) = f.unpacks.get(&id) {
                    self.unpack(cx, *v, unpack);
                    return;
                }
                let op = match f.drop_kinds.get(&id) {
                    Some(DropKind::Cell(slots)) => {
                        let n = cx.fb.i64(*slots as i64);
                        self.ext_void(
                            cx,
                            "em_nrt_cell_drop",
                            vec![Value::Local(cx.v(*v)), Value::Local(n)],
                        );
                        return;
                    }
                    Some(DropKind::Static) => return,
                    Some(DropKind::Block) => "em_nrt_drop_block",
                    Some(DropKind::Generic) | None => "em_nrt_drop",
                };
                self.ext_void(cx, op, vec![Value::Local(cx.v(*v))]);
            }
        }
    }

    fn unpack(&mut self, cx: &mut Cx<'_>, v: VarId, unpack: &Unpack) {
        let f = cx.f;
        let v = Value::Local(cx.v(v));
        let uniq = self.ext_word(cx, "em_nrt_unique", vec![v]);
        let then_b = cx.fb.block();
        let else_b = cx.fb.block();
        let end_b = cx.fb.block();
        let zero = cx.fb.i32(0);
        let is_uniq = cx.fb.cmp(
            crate::nir::CmpOp::Ne,
            crate::nir::Scalar::I32,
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
            let p = cx
                .fb
                .load(crate::nir::Scalar::Ptr, v, layout::slot_offset(slot as i64));
            self.ext_void(cx, "em_nrt_drop", vec![Value::Local(p)]);
        }
        match unpack.cell {
            Some(cell) => cx.fb.op(vec![cx.v(cell)], Op::Copy(v)),
            None => {
                let n = cx.fb.i64(unpack.slots as i64);
                self.ext_void(cx, "em_nrt_cell_free", vec![v, Value::Local(n)]);
            }
        }
        cx.fb.br(end_b);
        cx.fb.at(else_b);
        for &(_, x) in &unpack.moved {
            if self.values.agg(f.vars[x].ty).is_some() {
                continue;
            }
            let l = Value::Local(cx.v(x));
            self.ext_void(cx, "em_nrt_dup", vec![l]);
        }
        self.ext_void(cx, "em_nrt_drop_shared", vec![v]);
        if let Some(cell) = unpack.cell {
            let null = cx.fb.null();
            cx.fb.op(vec![cx.v(cell)], Op::Copy(Value::Local(null)));
        }
        cx.fb.br(end_b);
        cx.fb.at(end_b);
    }

    fn suspend_edge(&mut self, cx: &mut Cx<'_>, edge: &emela_lir::Suspend, dst: Option<VarId>) {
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
            name: crate::nir::names::display_name(&f.name).to_owned(),
            show: None,
            refs,
            value_size: 0,
        });
        let flag = self.ext_word(cx, "em_nrt_suspending", vec![]);
        let zero = cx.fb.i32(0);
        let is_susp = cx.fb.cmp(
            crate::nir::CmpOp::Ne,
            crate::nir::Scalar::I32,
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
            "em_frame_new",
            vec![
                Value::Local(desc_p),
                Value::Local(resume_p),
                Value::Local(state),
                Value::Local(nsaved),
            ],
        );
        for (i, &v) in edge.saved.iter().enumerate() {
            let w = self.word(cx, &Operand::Var(v));
            cx.fb.store(
                crate::nir::Scalar::I64,
                Value::Local(fr),
                layout::slot_offset(3 + i as i64),
                Value::Local(w),
            );
        }
        self.ext_void(cx, "em_frame_push", vec![Value::Local(fr)]);
        cx.ret_dummy();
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

    /// The descriptor of an array of `em_word` elements.
    fn array_desc(&mut self, cx: &mut Cx<'_>, refs: bool) -> LocalId {
        let e = self.ext(if refs {
            "em_desc_array_ref"
        } else {
            "em_desc_array_val"
        });
        cx.fb.ins(Ty::Ptr, Op::AddrOfExtern(e))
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
pub(super) fn ret_locals(fb: &mut FunctionBuilder, ty: Ty) -> Vec<LocalId> {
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
