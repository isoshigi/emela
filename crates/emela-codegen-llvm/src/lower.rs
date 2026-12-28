//! Lowers a verified SSA [`crate::nir::Module`] to LLVM IR.
//!
//! Each NIR SSA local maps directly to an LLVM SSA value: parameters to function parameters,
//! each instruction result to its emitted value, and each `Op::Phi` to an LLVM `phi` at the start
//! of its block. No `alloca`s or `mem2reg` are needed.

use std::collections::{HashMap, HashSet};

use crate::nir::{
    BlockId, Callee, Const, DataId, ExternId, FuncId, Function, Inst, Linkage, Module, Op, Scalar,
    Sig, Symbol, Term, Ty, Value,
};
use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::{Linkage as LlvmLinkage, Module as LlvmModule};
use inkwell::types::{
    AsTypeRef, BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType, IntType, StructType,
};
use inkwell::values::BasicValue;
use inkwell::values::{
    AsValueRef, BasicMetadataValueEnum, BasicValueEnum, FunctionValue, GlobalValue, IntValue,
    PhiValue, PointerValue, ValueKind,
};

use crate::{EmitError, rt_shims};

fn internal(detail: impl Into<String>) -> EmitError {
    EmitError::Internal(detail.into())
}

enum DataSegment<'a> {
    Raw(&'a [u8]),
    Reloc(&'a crate::nir::Reloc),
}

#[derive(Clone, Copy)]
enum ExternSymbol<'ctx> {
    Function(FunctionValue<'ctx>),
    Global(GlobalValue<'ctx>),
}

impl<'ctx> ExternSymbol<'ctx> {
    fn pointer(self) -> PointerValue<'ctx> {
        match self {
            ExternSymbol::Function(f) => f.as_global_value().as_pointer_value(),
            ExternSymbol::Global(g) => g.as_pointer_value(),
        }
    }
}

pub(super) fn lower_module<'ctx>(
    context: &'ctx Context,
    module: &LlvmModule<'ctx>,
    nir: &Module,
) -> Result<(), EmitError> {
    let mut lower = Lowerer {
        context,
        module,
        builder: context.create_builder(),
        nir,
        functions: Vec::new(),
        data: Vec::new(),
        externs: Vec::new(),
        values: Vec::new(),
        blocks: Vec::new(),
        phi_nodes: Vec::new(),
        pending_incoming: Vec::new(),
    };
    rt_shims::link_shims(context, module)?;
    lower.declare_all()?;
    lower.emit_functions()?;
    Ok(())
}

struct Lowerer<'ctx, 'm, 'a> {
    context: &'ctx Context,
    module: &'m LlvmModule<'ctx>,
    builder: Builder<'ctx>,
    nir: &'a Module,
    functions: Vec<FunctionValue<'ctx>>,
    data: Vec<GlobalValue<'ctx>>,
    externs: Vec<ExternSymbol<'ctx>>,
    /// LLVM SSA leaves of the current function, indexed by `LocalId`. A scalar local has one
    /// leaf; a `Ty::Agg` local has one leaf per scalar of its layout.
    values: Vec<Option<Vec<BasicValueEnum<'ctx>>>>,
    /// LLVM basic blocks of the current function, indexed by `BlockId`.
    blocks: Vec<BasicBlock<'ctx>>,
    /// LLVM `phi` instruction of each leaf of each phi SSA local.
    phi_nodes: Vec<Vec<PhiValue<'ctx>>>,
    /// Incoming `(predecessor, leaves)` pairs collected for each phi SSA local.
    pending_incoming: Vec<Vec<(BlockId, Vec<BasicValueEnum<'ctx>>)>>,
}

impl<'ctx, 'm, 'a> Lowerer<'ctx, 'm, 'a> {
    fn ptr_type(&self) -> inkwell::types::PointerType<'ctx> {
        self.context.ptr_type(inkwell::AddressSpace::default())
    }

    fn i8_type(&self) -> IntType<'ctx> {
        self.context.i8_type()
    }

    fn i32_type(&self) -> IntType<'ctx> {
        self.context.i32_type()
    }

    fn i64_type(&self) -> IntType<'ctx> {
        self.context.i64_type()
    }

    fn f64_type(&self) -> inkwell::types::FloatType<'ctx> {
        self.context.f64_type()
    }

    /// LLVM's C-ABI return type of `{ uint8_t *data; size_t len; }`: two i64 registers
    /// (`rax:rdx` on x86-64 SysV).
    fn pair_type(&self) -> StructType<'ctx> {
        self.context
            .struct_type(&[self.i64_type().into(), self.i64_type().into()], false)
    }

    fn scalar_basic_type(&self, ty: Scalar) -> BasicTypeEnum<'ctx> {
        match ty {
            Scalar::I32 => self.i32_type().into(),
            Scalar::I64 => self.i64_type().into(),
            Scalar::F64 => self.f64_type().into(),
            Scalar::Ptr => self.ptr_type().into(),
        }
    }

    /// The ABI alignment of a scalar: 4 bytes for `i32`, 8 for 64-bit integers, floats and
    /// pointers. Runtime headers and `em_word` slots are at least 8-byte aligned.
    fn scalar_align(&self, ty: Scalar) -> u32 {
        match ty {
            Scalar::I32 => 4,
            Scalar::I64 | Scalar::F64 | Scalar::Ptr => 8,
        }
    }

    fn value_basic_type(&self, ty: Ty) -> Option<BasicTypeEnum<'ctx>> {
        match ty {
            Ty::I32 => Some(self.i32_type().into()),
            Ty::I64 => Some(self.i64_type().into()),
            Ty::F64 => Some(self.f64_type().into()),
            Ty::Ptr => Some(self.ptr_type().into()),
            Ty::Void | Ty::Pair | Ty::Agg(_) => None,
        }
    }

    /// The LLVM leaf types of `ty`, in NIR leaf order.
    fn leaf_types(&self, ty: Ty) -> Vec<BasicTypeEnum<'ctx>> {
        match ty {
            Ty::Void => Vec::new(),
            Ty::Agg(id) => self.nir.aggs[id as usize]
                .leaves
                .iter()
                .map(|&s| self.scalar_basic_type(s))
                .collect(),
            t => vec![self.value_basic_type(t).expect("non-void scalar type")],
        }
    }

    /// LLVM's C-ABI return type of `Ty::Agg(id)`: one struct of the scalar leaves (or the
    /// single leaf itself), matching the C backend's struct-by-value return.
    fn agg_ret_type(&self, id: u32) -> BasicTypeEnum<'ctx> {
        let leaves = self.leaf_types(Ty::Agg(id));
        match leaves.len() {
            1 => leaves[0],
            _ => self.context.struct_type(&leaves, false).into(),
        }
    }

    fn fn_type(&self, sig: &Sig) -> Result<FunctionType<'ctx>, EmitError> {
        let mut params = Vec::new();
        for &ty in &sig.params {
            for leaf in self.leaf_types(ty) {
                params.push(BasicMetadataTypeEnum::from(leaf));
            }
        }
        Ok(match sig.ret {
            Ty::Void => self.context.void_type().fn_type(&params, false),
            Ty::Pair => self.pair_type().fn_type(&params, false),
            Ty::Agg(id) => self.agg_ret_type(id).fn_type(&params, false),
            ret => self
                .value_basic_type(ret)
                .ok_or_else(|| internal(format!("invalid return type {}", ret.name())))?
                .fn_type(&params, false),
        })
    }

    fn llvm_linkage(linkage: Linkage) -> LlvmLinkage {
        match linkage {
            Linkage::Internal => LlvmLinkage::Internal,
            Linkage::External => LlvmLinkage::External,
        }
    }

    fn add_attr(
        context: &Context,
        func: FunctionValue<'ctx>,
        loc: inkwell::attributes::AttributeLoc,
        name: &str,
    ) {
        let id = inkwell::attributes::Attribute::get_named_enum_kind_id(name);
        if id != 0 {
            func.add_attribute(loc, context.create_enum_attribute(id, 0));
        }
    }

    /// Every generated definition and runtime declaration is `nounwind`. Slow or diverging paths
    /// that leave the program (defects, unreachable) are `cold` / `noreturn`.
    fn common_fn_attrs(context: &Context, func: FunctionValue<'ctx>, name: &str) {
        use inkwell::attributes::AttributeLoc;
        Self::add_attr(context, func, AttributeLoc::Function, "nounwind");
        if name == "em_unreachable" {
            Self::add_attr(context, func, AttributeLoc::Function, "noreturn");
            Self::add_attr(context, func, AttributeLoc::Function, "cold");
        } else if name.starts_with("em_raise") {
            // `em_raise*` records a pending defect and returns to the caller, so they are cold but
            // must not be marked `noreturn`.
            Self::add_attr(context, func, AttributeLoc::Function, "cold");
        }
    }

    fn extern_fn_attrs(context: &Context, func: FunctionValue<'ctx>, name: &str) {
        use inkwell::attributes::AttributeLoc;
        Self::common_fn_attrs(context, func, name);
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
            Self::add_attr(context, func, AttributeLoc::Return, "noalias");
            Self::add_attr(context, func, AttributeLoc::Return, "nonnull");
        }
        if matches!(
            name,
            "em_float_to_int_defect" | "em_alloc_slow" | "em_free_block"
        ) {
            Self::add_attr(context, func, AttributeLoc::Function, "cold");
        }
    }

    /// Declares every symbol before any initializer or body is emitted, so that forward
    /// references between data objects, functions and externs resolve to a single LLVM symbol.
    fn declare_all(&mut self) -> Result<(), EmitError> {
        for f in &self.nir.functions {
            let ty = self.fn_type(&f.sig)?;
            let value = self
                .module
                .add_function(&f.name, ty, Some(Self::llvm_linkage(f.linkage)));
            Self::common_fn_attrs(self.context, value, &f.name);
            self.functions.push(value);
        }
        // The LLVM type of a data global need not be `[N x i8]`: a packed struct of byte chunks
        // and `i64` relocation slots has the exact byte layout and lets LLVM emit one 8-byte
        // symbol relocation per relocation without aggregate bitcasts (which LLVM 23 forbids).
        for d in &self.nir.data {
            let ty = self.data_type(d)?;
            let g = self
                .module
                .add_global(ty, Some(inkwell::AddressSpace::default()), &d.name);
            g.set_linkage(Self::llvm_linkage(d.linkage));
            g.set_alignment(d.align);
            g.set_constant(d.constant);
            self.data.push(g);
        }

        let data_by_name: HashMap<&str, usize> = self
            .nir
            .data
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name.as_str(), i))
            .collect();
        let func_by_name: HashMap<&str, usize> = self
            .nir
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect();
        let mut called: HashSet<ExternId> = HashSet::new();
        for f in &self.nir.functions {
            for b in &f.blocks {
                for inst in &b.insts {
                    let Inst::Assign { op, .. } = inst;
                    if let Op::Call {
                        callee: Callee::Extern(e),
                        ..
                    } = op
                    {
                        called.insert(*e);
                    }
                }
            }
        }
        for (i, ext) in self.nir.externs.iter().enumerate() {
            let e = i as ExternId;
            let symbol = if let Some(shim) = ext
                .name
                .strip_prefix("em_nrt_")
                .and_then(|n| self.module.get_function(&format!("emela_rt_{n}")))
            {
                // Hot paths are private functions defined in this LLVM module, never extern calls.
                ExternSymbol::Function(shim)
            } else if let Some(&d) = data_by_name.get(ext.name.as_str()) {
                // The module defines this symbol itself (for example `em_sched`): use that
                // definition rather than emitting a second LLVM symbol with the same name.
                ExternSymbol::Global(self.data[d])
            } else if let Some(&f) = func_by_name.get(ext.name.as_str()) {
                ExternSymbol::Function(self.functions[f])
            } else if called.contains(&e) {
                let func = if let Some(f) = self.module.get_function(&ext.name) {
                    f
                } else {
                    let ty = self.fn_type(&ext.sig)?;
                    let f = self
                        .module
                        .add_function(&ext.name, ty, Some(LlvmLinkage::External));
                    Self::extern_fn_attrs(self.context, f, &ext.name);
                    f
                };
                ExternSymbol::Function(func)
            } else if let Some(g) = self.module.get_global(&ext.name) {
                // A C global declared by the runtime shims (for example `em_desc_cons_ref`).
                ExternSymbol::Global(g)
            } else {
                // A C global variable of which only the address is taken (`em_defect`,
                // `em_desc_*`, ...). Declaring it as an opaque external `i8` global produces
                // the exact symbol relocation without claiming a function signature.
                let g = self.module.add_global(
                    self.i8_type(),
                    Some(inkwell::AddressSpace::default()),
                    &ext.name,
                );
                g.set_linkage(LlvmLinkage::External);
                ExternSymbol::Global(g)
            };
            self.externs.push(symbol);
        }
        // Data initializers may refer to data, functions and externs, so they run last.
        for (i, d) in self.nir.data.iter().enumerate() {
            let init = self.data_initializer(d)?;
            self.data[i].set_initializer(&init);
        }
        Ok(())
    }

    fn symbol_pointer(&self, symbol: Symbol) -> PointerValue<'ctx> {
        match symbol {
            Symbol::Data(d) => self.data[d as usize].as_pointer_value(),
            Symbol::Func(f) => self.functions[f as usize]
                .as_global_value()
                .as_pointer_value(),
            Symbol::Extern(e) => self.externs[e as usize].pointer(),
        }
    }

    /// Splits a data object into raw byte runs and 8-byte relocation slots in offset order.
    fn data_segments<'d>(d: &'d crate::nir::DataObject) -> Result<Vec<DataSegment<'d>>, EmitError> {
        let mut relocs: Vec<&crate::nir::Reloc> = d.relocs.iter().collect();
        relocs.sort_by_key(|r| r.offset);
        let mut segments = Vec::new();
        let mut cursor = 0usize;
        for r in &relocs {
            let start = r.offset as usize;
            if start < cursor || start + 8 > d.bytes.len() {
                return Err(internal(format!(
                    "relocation at {start} in data `{}` overlaps or is out of range",
                    d.name
                )));
            }
            if start > cursor {
                segments.push(DataSegment::Raw(&d.bytes[cursor..start]));
            }
            segments.push(DataSegment::Reloc(r));
            cursor = start + 8;
        }
        if cursor < d.bytes.len() {
            segments.push(DataSegment::Raw(&d.bytes[cursor..]));
        }
        Ok(segments)
    }

    fn raw_array(&self, bytes: &[u8]) -> BasicValueEnum<'ctx> {
        let elems: Vec<IntValue<'ctx>> = bytes
            .iter()
            .map(|&b| self.i8_type().const_int(b as u64, false))
            .collect();
        self.i8_type().const_array(&elems).into()
    }

    fn data_type(&self, d: &crate::nir::DataObject) -> Result<BasicTypeEnum<'ctx>, EmitError> {
        let segments = Self::data_segments(d)?;
        if d.relocs.is_empty() {
            return Ok(self.i8_type().array_type(d.bytes.len() as u32).into());
        }
        let fields: Vec<BasicTypeEnum<'ctx>> = segments
            .iter()
            .map(|s| match s {
                DataSegment::Raw(bytes) => self.i8_type().array_type(bytes.len() as u32).into(),
                DataSegment::Reloc(_) => self.i64_type().into(),
            })
            .collect();
        Ok(self.context.struct_type(&fields, true).into())
    }

    fn data_initializer(
        &self,
        d: &crate::nir::DataObject,
    ) -> Result<BasicValueEnum<'ctx>, EmitError> {
        let segments = Self::data_segments(d)?;
        if d.relocs.is_empty() {
            return Ok(self.raw_array(&d.bytes));
        }
        let values: Vec<BasicValueEnum<'ctx>> = segments
            .iter()
            .map(|s| match s {
                DataSegment::Raw(bytes) => Ok(self.raw_array(bytes)),
                DataSegment::Reloc(r) => Ok(self
                    .symbol_pointer(r.target)
                    .const_to_int(self.i64_type())
                    .const_add(self.i64_type().const_int(r.addend as u64, true))
                    .into()),
            })
            .collect::<Result<_, EmitError>>()?;
        Ok(self.context.const_struct(&values, true).into())
    }

    fn emit_functions(&mut self) -> Result<(), EmitError> {
        for (i, f) in self.nir.functions.iter().enumerate() {
            self.emit_function(i as FuncId, f)?;
        }
        Ok(())
    }

    fn emit_function(&mut self, id: FuncId, f: &'a Function) -> Result<(), EmitError> {
        let fn_value = self.functions[id as usize];
        self.values = vec![None; f.locals.len()];
        self.blocks.clear();
        self.phi_nodes = vec![Vec::new(); f.locals.len()];
        self.pending_incoming = vec![Vec::new(); f.locals.len()];

        let mut pi = 0u32;
        for (i, &ty) in f.sig.params.iter().enumerate() {
            let n = self.leaf_types(ty).len();
            let mut leaves = Vec::with_capacity(n);
            for k in 0..n {
                let value = fn_value.get_nth_param(pi + k as u32).ok_or_else(|| {
                    internal(format!(
                        "missing parameter {} of `{}`",
                        pi + k as u32,
                        f.name
                    ))
                })?;
                leaves.push(value);
            }
            pi += n as u32;
            self.values[i] = Some(leaves);
        }

        // Append LLVM blocks in dominator order so `f.entry` is the function's first LLVM block
        // (LLVM's entry) even when its NIR block index is not 0.
        let order = crate::nir::ssa::dom_preorder(f);
        let mut slots: Vec<Option<BasicBlock<'ctx>>> = vec![None; f.blocks.len()];
        for &bi in &order {
            slots[bi as usize] = Some(self.context.append_basic_block(fn_value, &format!("b{bi}")));
        }
        self.blocks = slots.into_iter().map(Option::unwrap).collect();

        // Create all phi nodes first so they can be referenced by other blocks' terminators.
        for (bi, block) in f.blocks.iter().enumerate() {
            self.builder.position_at_end(self.blocks[bi]);
            for inst in &block.insts {
                let Inst::Assign {
                    dst,
                    op: Op::Phi(_),
                } = inst
                else {
                    break;
                };
                let l = dst[0];
                let phis: Vec<PhiValue<'ctx>> = self
                    .leaf_types(f.locals[l as usize])
                    .into_iter()
                    .enumerate()
                    .map(|(k, ty)| {
                        self.builder
                            .build_phi(ty, &format!("phi{}.{k}", l))
                            .map_err(|e| internal(format!("phi for local #{l}: {e}")))
                    })
                    .collect::<Result<_, _>>()?;
                self.phi_nodes[l as usize] = phis.clone();
                self.values[l as usize] =
                    Some(phis.into_iter().map(|p| p.as_basic_value()).collect());
            }
        }

        // Emit blocks in dominator-tree preorder so every SSA definition is lowered before uses.
        for &bi in &order {
            let block = &f.blocks[bi as usize];
            self.builder.position_at_end(self.blocks[bi as usize]);
            for inst in &block.insts {
                self.emit_inst(f, inst)?;
            }
            self.emit_term(f, bi, &block.term)?;
        }
        for (dst, phis) in self.phi_nodes.iter().enumerate() {
            for (k, phi) in phis.iter().enumerate() {
                let incoming: Vec<(&dyn BasicValue<'ctx>, BasicBlock<'ctx>)> = self
                    .pending_incoming[dst]
                    .iter()
                    .map(|(pred, leaves)| {
                        (
                            &leaves[k] as &dyn BasicValue<'ctx>,
                            self.blocks[*pred as usize],
                        )
                    })
                    .collect();
                phi.add_incoming(&incoming);
            }
        }
        Ok(())
    }

    /// Records the phi incoming values along the edge from `cur` to `target`.
    fn record_edge(
        &mut self,
        f: &'a Function,
        cur: BlockId,
        target: BlockId,
    ) -> Result<(), EmitError> {
        for inst in &f.blocks[target as usize].insts {
            let Inst::Assign {
                dst,
                op: Op::Phi(incoming),
            } = inst
            else {
                break;
            };
            let val = incoming
                .iter()
                .find(|(pred, _)| *pred == cur)
                .map(|&(_, v)| v)
                .ok_or_else(|| {
                    internal(format!("phi in b{target} missing incoming from b{cur}"))
                })?;
            let value = self.value_leaves(val)?;
            self.pending_incoming[dst[0] as usize].push((cur, value));
        }
        Ok(())
    }

    fn value_leaves(&self, v: Value) -> Result<Vec<BasicValueEnum<'ctx>>, EmitError> {
        Ok(match v {
            Value::Local(l) => self
                .values
                .get(l as usize)
                .and_then(|v| v.clone())
                .ok_or_else(|| internal(format!("local #{l} has no definition")))?,
            Value::Const(c) => vec![self.constant(c)?],
            Value::Null => vec![self.ptr_type().const_null().into()],
            Value::Data(d) => vec![self.data[d as usize].as_pointer_value().into()],
            Value::Func(f) => vec![
                self.functions[f as usize]
                    .as_global_value()
                    .as_pointer_value()
                    .into(),
            ],
            Value::Extern(e) => vec![self.externs[e as usize].pointer().into()],
        })
    }

    fn value(&self, v: Value) -> Result<BasicValueEnum<'ctx>, EmitError> {
        let mut leaves = self.value_leaves(v)?;
        if leaves.len() != 1 {
            return Err(internal("expected a scalar value"));
        }
        Ok(leaves.pop().unwrap())
    }

    fn constant(&self, c: Const) -> Result<BasicValueEnum<'ctx>, EmitError> {
        Ok(match c {
            Const::I32(n) => self.i32_type().const_int(n as u64, true).into(),
            Const::I64(n) => self.i64_type().const_int(n as u64, true).into(),
            Const::F64Bits(bits) => {
                let i = self.i64_type().const_int(bits, false);
                let f = unsafe {
                    inkwell::llvm_sys::core::LLVMConstBitCast(
                        i.as_value_ref(),
                        self.f64_type().as_type_ref(),
                    )
                };
                unsafe { BasicValueEnum::new(f) }
            }
        })
    }

    /// `base + offset` bytes using an `i8` GEP.
    fn byte_ptr(&self, base: Value, offset: i64) -> Result<PointerValue<'ctx>, EmitError> {
        let base = match self.value(base)? {
            BasicValueEnum::PointerValue(p) => p,
            _ => return Err(internal("byte_ptr expected a pointer")),
        };
        let off = self.i64_type().const_int(offset as u64, true);
        // LLVM GEP requires the pointee type for opaque pointers; `i8` selects byte offsets.
        Ok(unsafe {
            self.builder
                .build_in_bounds_gep(self.i8_type(), base, &[off], "ptr.off")
                .map_err(|e| internal(format!("byte GEP: {e}")))?
        })
    }

    fn emit_inst(&mut self, f: &Function, inst: &Inst) -> Result<(), EmitError> {
        let Inst::Assign { dst, op } = inst;
        if matches!(op, Op::Phi(_)) {
            return Ok(());
        }
        let results = self.emit_op(op)?;
        let mut results = results.into_iter();
        for &l in dst {
            let n = self.leaf_types(f.locals[l as usize]).len();
            let leaves = (0..n)
                .map(|_| {
                    results
                        .next()
                        .ok_or_else(|| internal("instruction has too few results"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            self.values[l as usize] = Some(leaves);
        }
        if results.next().is_some() {
            return Err(internal("instruction has too many results"));
        }
        Ok(())
    }

    fn emit_op(&self, op: &Op) -> Result<Vec<BasicValueEnum<'ctx>>, EmitError> {
        let one = |v: BasicValueEnum<'ctx>| Ok(vec![v]);
        match op {
            Op::Phi(_) => Ok(Vec::new()),
            Op::Const(c) => one(self.constant(*c)?),
            Op::Null => one(self.ptr_type().const_null().into()),
            Op::AddrOfData(d) => one(self.address_of_data(*d)?.into()),
            Op::AddrOfFunc(f) => one(self.address_of_func(*f)?.into()),
            Op::AddrOfExtern(e) => one(self.externs[*e as usize].pointer().into()),
            Op::AggZero(id) => Ok(self
                .leaf_types(Ty::Agg(*id))
                .into_iter()
                .map(|ty| match ty {
                    BasicTypeEnum::IntType(i) => i.const_zero().into(),
                    BasicTypeEnum::FloatType(f) => f.const_zero().into(),
                    BasicTypeEnum::PointerType(p) => p.const_null().into(),
                    _ => unreachable!("aggregate leaf must be a scalar"),
                })
                .collect()),
            Op::Agg(values) => values
                .iter()
                .map(|&v| self.value(v))
                .collect::<Result<_, _>>(),
            Op::AggGet { base, index } => {
                let leaves = self.value_leaves(*base)?;
                let v = *leaves
                    .get(*index as usize)
                    .ok_or_else(|| internal("agg_get index out of range"))?;
                one(v)
            }
            Op::Copy(v) => self.value_leaves(*v),
            Op::Select { cond, then_, else_ } => {
                let cond = self
                    .builder
                    .build_int_compare(
                        inkwell::IntPredicate::NE,
                        self.as_int(self.value(*cond)?)?,
                        self.i32_type().const_zero(),
                        "sel.cond",
                    )
                    .map_err(|e| internal(format!("select condition: {e}")))?;
                let t = self.value_leaves(*then_)?;
                let f = self.value_leaves(*else_)?;
                if t.len() != f.len() {
                    return Err(internal("select arms have different leaf counts"));
                }
                t.into_iter()
                    .zip(f)
                    .map(|(t, f)| {
                        self.builder
                            .build_select(cond, t, f, "select")
                            .map_err(|e| internal(format!("select: {e}")))
                    })
                    .collect()
            }
            Op::Convert { value, to } => one(self.emit_convert(*value, *to)?),
            Op::Bitcast { value, to } => one(self.emit_bitcast(*value, *to)?),
            Op::PtrAdd { base, offset } => {
                let base = self.as_pointer(self.value(*base)?)?;
                let off = self.as_int(self.value(*offset)?)?;
                let ptr = unsafe {
                    self.builder
                        .build_in_bounds_gep(self.i8_type(), base, &[off], "ptradd")
                        .map_err(|e| internal(format!("ptradd: {e}")))?
                };
                one(ptr.into())
            }
            Op::IntBin { op, ty, a, b } => one(self.emit_int_bin(*op, *ty, *a, *b)?),
            Op::F64Bin { op, a, b } => one(self.emit_f64_bin(*op, *a, *b)?),
            Op::Un { op, ty, a } => one(self.emit_un(*op, *ty, *a)?),
            Op::Cmp { op, ty, a, b } => one(self.emit_cmp(*op, *ty, *a, *b)?),
            Op::Load { ty, base, offset } => {
                let addr = self.byte_ptr(*base, *offset)?;
                let val = self
                    .builder
                    .build_load(self.scalar_basic_type(*ty), addr, "load")
                    .map_err(|e| internal(format!("load: {e}")))?;
                if let Some(inst) = val.as_instruction_value() {
                    let _ = inst.set_alignment(self.scalar_align(*ty));
                }
                one(val)
            }
            Op::Store {
                ty,
                base,
                offset,
                value,
            } => {
                let addr = self.byte_ptr(*base, *offset)?;
                let val = self.value(*value)?;
                let inst = self
                    .builder
                    .build_store(addr, val)
                    .map_err(|e| internal(format!("store: {e}")))?;
                let _ = inst.set_alignment(self.scalar_align(*ty));
                Ok(Vec::new())
            }
            Op::Call { callee, sig, args } => self.emit_call(*callee, sig, args),
        }
    }

    fn address_of_data(&self, d: DataId) -> Result<PointerValue<'ctx>, EmitError> {
        self.data
            .get(d as usize)
            .map(|g| g.as_pointer_value())
            .ok_or_else(|| internal(format!("data #{d} out of range")))
    }

    fn address_of_func(&self, f: FuncId) -> Result<PointerValue<'ctx>, EmitError> {
        self.functions
            .get(f as usize)
            .map(|f| f.as_global_value().as_pointer_value())
            .ok_or_else(|| internal(format!("function #{f} out of range")))
    }

    fn as_int(&self, v: BasicValueEnum<'ctx>) -> Result<IntValue<'ctx>, EmitError> {
        match v {
            BasicValueEnum::IntValue(i) => Ok(i),
            _ => Err(internal("expected an integer value")),
        }
    }

    fn as_pointer(&self, v: BasicValueEnum<'ctx>) -> Result<PointerValue<'ctx>, EmitError> {
        match v {
            BasicValueEnum::PointerValue(p) => Ok(p),
            _ => Err(internal("expected a pointer value")),
        }
    }

    fn as_float(
        &self,
        v: BasicValueEnum<'ctx>,
    ) -> Result<inkwell::values::FloatValue<'ctx>, EmitError> {
        match v {
            BasicValueEnum::FloatValue(f) => Ok(f),
            _ => Err(internal("expected a float value")),
        }
    }

    fn emit_convert(&self, v: Value, to: Scalar) -> Result<BasicValueEnum<'ctx>, EmitError> {
        let src = self.value(v)?;
        match src {
            BasicValueEnum::IntValue(i) => match to {
                Scalar::I32 | Scalar::I64 => {
                    let dst_ty = match to {
                        Scalar::I32 => self.i32_type(),
                        _ => self.i64_type(),
                    };
                    let from_bits = i.get_type().get_bit_width();
                    let to_bits = dst_ty.get_bit_width();
                    let result = if from_bits == to_bits {
                        i
                    } else if from_bits < to_bits {
                        self.builder
                            .build_int_z_extend(i, dst_ty, "zext")
                            .map_err(|e| internal(format!("convert zext: {e}")))?
                    } else {
                        self.builder
                            .build_int_truncate(i, dst_ty, "trunc")
                            .map_err(|e| internal(format!("convert trunc: {e}")))?
                    };
                    Ok(result.into())
                }
                Scalar::F64 => Ok(self
                    .builder
                    .build_signed_int_to_float(i, self.f64_type(), "sitofp")
                    .map_err(|e| internal(format!("convert sitofp: {e}")))?
                    .into()),
                Scalar::Ptr => Err(internal("cannot convert an integer to a pointer")),
            },
            BasicValueEnum::PointerValue(p) => match to {
                Scalar::I32 | Scalar::I64 => {
                    let ty = match to {
                        Scalar::I32 => self.i32_type(),
                        _ => self.i64_type(),
                    };
                    Ok(self
                        .builder
                        .build_ptr_to_int(p, ty, "ptrtoint")
                        .map_err(|e| internal(format!("convert ptrtoint: {e}")))?
                        .into())
                }
                _ => Err(internal("cannot convert a pointer except to an integer")),
            },
            _ => Err(internal("invalid source type for Convert")),
        }
    }

    fn emit_bitcast(&self, v: Value, to: Scalar) -> Result<BasicValueEnum<'ctx>, EmitError> {
        let src = self.value(v)?;
        match (src, to) {
            (BasicValueEnum::IntValue(i), Scalar::Ptr) => Ok(self
                .builder
                .build_int_to_ptr(i, self.ptr_type(), "inttoptr")
                .map_err(|e| internal(format!("bitcast inttoptr: {e}")))?
                .into()),
            (BasicValueEnum::PointerValue(p), Scalar::I64) => Ok(self
                .builder
                .build_ptr_to_int(p, self.i64_type(), "ptrtoint")
                .map_err(|e| internal(format!("bitcast ptrtoint: {e}")))?
                .into()),
            (BasicValueEnum::IntValue(i), Scalar::F64) => self
                .builder
                .build_bit_cast(i, self.f64_type(), "bitcast")
                .map_err(|e| internal(format!("bitcast i64->f64: {e}"))),
            (BasicValueEnum::FloatValue(f), Scalar::I64) => self
                .builder
                .build_bit_cast(f, self.i64_type(), "bitcast")
                .map_err(|e| internal(format!("bitcast f64->i64: {e}"))),
            _ => Err(internal("invalid operands for Bitcast")),
        }
    }

    fn emit_int_bin(
        &self,
        op: crate::nir::IntBinOp,
        ty: Scalar,
        a: Value,
        b: Value,
    ) -> Result<BasicValueEnum<'ctx>, EmitError> {
        use crate::nir::IntBinOp;
        let lhs = self.value(a)?;
        let rhs = self.value(b)?;
        // Pointer arithmetic is performed on i64 words, then cast back to a pointer.
        let is_ptr = ty == Scalar::Ptr;
        let (lhs, rhs): (IntValue<'ctx>, IntValue<'ctx>) = if is_ptr {
            (
                self.builder
                    .build_ptr_to_int(self.as_pointer(lhs)?, self.i64_type(), "lhs")
                    .map_err(|e| internal(format!("ptrtoint: {e}")))?,
                self.builder
                    .build_ptr_to_int(self.as_pointer(rhs)?, self.i64_type(), "rhs")
                    .map_err(|e| internal(format!("ptrtoint: {e}")))?,
            )
        } else {
            (self.as_int(lhs)?, self.as_int(rhs)?)
        };
        let int_ty = lhs.get_type();
        let bits = int_ty.get_bit_width();
        let wrapped_shift = |rhs: IntValue<'ctx>| -> Result<IntValue<'ctx>, EmitError> {
            let mask = int_ty.const_int((bits - 1) as u64, false);
            self.builder
                .build_and(rhs, mask, "shift.mask")
                .map_err(|e| internal(format!("shift mask: {e}")))
        };
        let result = match op {
            IntBinOp::Add => self
                .builder
                .build_int_add(lhs, rhs, "add")
                .map_err(|e| internal(format!("add: {e}")))?,
            IntBinOp::Sub => self
                .builder
                .build_int_sub(lhs, rhs, "sub")
                .map_err(|e| internal(format!("sub: {e}")))?,
            IntBinOp::Mul => self
                .builder
                .build_int_mul(lhs, rhs, "mul")
                .map_err(|e| internal(format!("mul: {e}")))?,
            IntBinOp::SDiv => self
                .builder
                .build_int_signed_div(lhs, rhs, "sdiv")
                .map_err(|e| internal(format!("sdiv: {e}")))?,
            IntBinOp::SRem => self
                .builder
                .build_int_signed_rem(lhs, rhs, "srem")
                .map_err(|e| internal(format!("srem: {e}")))?,
            IntBinOp::UDiv => self
                .builder
                .build_int_unsigned_div(lhs, rhs, "udiv")
                .map_err(|e| internal(format!("udiv: {e}")))?,
            IntBinOp::URem => self
                .builder
                .build_int_unsigned_rem(lhs, rhs, "urem")
                .map_err(|e| internal(format!("urem: {e}")))?,
            IntBinOp::BitAnd => self
                .builder
                .build_and(lhs, rhs, "and")
                .map_err(|e| internal(format!("and: {e}")))?,
            IntBinOp::BitOr => self
                .builder
                .build_or(lhs, rhs, "or")
                .map_err(|e| internal(format!("or: {e}")))?,
            IntBinOp::BitXor => self
                .builder
                .build_xor(lhs, rhs, "xor")
                .map_err(|e| internal(format!("xor: {e}")))?,
            IntBinOp::Shl => self
                .builder
                .build_left_shift(lhs, wrapped_shift(rhs)?, "shl")
                .map_err(|e| internal(format!("shl: {e}")))?,
            IntBinOp::Shr => self
                .builder
                .build_right_shift(lhs, wrapped_shift(rhs)?, true, "ashr")
                .map_err(|e| internal(format!("ashr: {e}")))?,
            IntBinOp::UShr => self
                .builder
                .build_right_shift(lhs, wrapped_shift(rhs)?, false, "lshr")
                .map_err(|e| internal(format!("lshr: {e}")))?,
        };
        if is_ptr {
            Ok(self
                .builder
                .build_int_to_ptr(result, self.ptr_type(), "inttoptr")
                .map_err(|e| internal(format!("inttoptr: {e}")))?
                .into())
        } else {
            Ok(result.into())
        }
    }

    fn emit_f64_bin(
        &self,
        op: crate::nir::F64BinOp,
        a: Value,
        b: Value,
    ) -> Result<BasicValueEnum<'ctx>, EmitError> {
        use crate::nir::F64BinOp;
        let lhs = self.as_float(self.value(a)?)?;
        let rhs = self.as_float(self.value(b)?)?;
        Ok(match op {
            F64BinOp::Add => self
                .builder
                .build_float_add(lhs, rhs, "fadd")
                .map_err(|e| internal(format!("fadd: {e}")))?,
            F64BinOp::Sub => self
                .builder
                .build_float_sub(lhs, rhs, "fsub")
                .map_err(|e| internal(format!("fsub: {e}")))?,
            F64BinOp::Mul => self
                .builder
                .build_float_mul(lhs, rhs, "fmul")
                .map_err(|e| internal(format!("fmul: {e}")))?,
            F64BinOp::Div => self
                .builder
                .build_float_div(lhs, rhs, "fdiv")
                .map_err(|e| internal(format!("fdiv: {e}")))?,
            F64BinOp::Rem => self
                .builder
                .build_float_rem(lhs, rhs, "frem")
                .map_err(|e| internal(format!("frem: {e}")))?,
        }
        .into())
    }

    fn emit_un(
        &self,
        op: crate::nir::UnOp,
        ty: Scalar,
        a: Value,
    ) -> Result<BasicValueEnum<'ctx>, EmitError> {
        use crate::nir::UnOp;
        let v = self.value(a)?;
        Ok(match op {
            UnOp::Neg => match ty {
                Scalar::F64 => self
                    .builder
                    .build_float_neg(self.as_float(v)?, "fneg")
                    .map_err(|e| internal(format!("fneg: {e}")))?
                    .into(),
                Scalar::I32 | Scalar::I64 => self
                    .builder
                    .build_int_neg(self.as_int(v)?, "neg")
                    .map_err(|e| internal(format!("neg: {e}")))?
                    .into(),
                Scalar::Ptr => {
                    return Err(internal("cannot negate a pointer"));
                }
            },
            UnOp::BitNot => self
                .builder
                .build_not(self.as_int(v)?, "not")
                .map_err(|e| internal(format!("not: {e}")))?
                .into(),
            UnOp::LogNot => {
                let zero = match ty {
                    Scalar::F64 => self.f64_type().const_zero().into(),
                    Scalar::Ptr => self.ptr_type().const_null().into(),
                    _ => self.as_int(v)?.get_type().const_zero().into(),
                };
                let cmp = match (v, zero) {
                    (BasicValueEnum::FloatValue(f), BasicValueEnum::FloatValue(z)) => self
                        .builder
                        .build_float_compare(inkwell::FloatPredicate::OEQ, f, z, "lognot")
                        .map_err(|e| internal(format!("lognot: {e}")))?,
                    (BasicValueEnum::IntValue(i), BasicValueEnum::IntValue(z)) => self
                        .builder
                        .build_int_compare(inkwell::IntPredicate::EQ, i, z, "lognot")
                        .map_err(|e| internal(format!("lognot: {e}")))?,
                    (BasicValueEnum::PointerValue(p), BasicValueEnum::PointerValue(z)) => self
                        .builder
                        .build_int_compare(inkwell::IntPredicate::EQ, p, z, "lognot")
                        .map_err(|e| internal(format!("lognot: {e}")))?,
                    _ => return Err(internal("lognot operand mismatch")),
                };
                self.builder
                    .build_int_z_extend(cmp, self.i32_type(), "lognot.i32")
                    .map_err(|e| internal(format!("lognot zext: {e}")))?
                    .into()
            }
        })
    }

    fn emit_cmp(
        &self,
        op: crate::nir::CmpOp,
        ty: Scalar,
        a: Value,
        b: Value,
    ) -> Result<BasicValueEnum<'ctx>, EmitError> {
        use crate::nir::CmpOp;
        let lhs = self.value(a)?;
        let rhs = self.value(b)?;
        let cmp = match (ty, lhs, rhs) {
            (Scalar::F64, BasicValueEnum::FloatValue(l), BasicValueEnum::FloatValue(r)) => {
                let pred = match op {
                    // IEEE `!=` holds for NaN (`Float.is_nan` is `x != x`); `ONE` is ordered
                    // not-equal and is false for NaN.
                    CmpOp::Eq => inkwell::FloatPredicate::OEQ,
                    CmpOp::Ne => inkwell::FloatPredicate::UNE,
                    CmpOp::Lt | CmpOp::Flt => inkwell::FloatPredicate::OLT,
                    CmpOp::Le | CmpOp::Fle => inkwell::FloatPredicate::OLE,
                    CmpOp::Gt | CmpOp::Fgt => inkwell::FloatPredicate::OGT,
                    CmpOp::Ge | CmpOp::Fge => inkwell::FloatPredicate::OGE,
                    _ => return Err(internal(format!("invalid float comparison {op:?}"))),
                };
                self.builder
                    .build_float_compare(pred, l, r, "fcmp")
                    .map_err(|e| internal(format!("fcmp: {e}")))?
            }
            (_, BasicValueEnum::IntValue(l), BasicValueEnum::IntValue(r)) => {
                let signed = !matches!(op, CmpOp::Ult | CmpOp::Ule | CmpOp::Ugt | CmpOp::Uge);
                let pred = int_predicate(op, signed);
                self.builder
                    .build_int_compare(pred, l, r, "icmp")
                    .map_err(|e| internal(format!("icmp: {e}")))?
            }
            (Scalar::Ptr, BasicValueEnum::PointerValue(l), BasicValueEnum::PointerValue(r)) => {
                let pred = int_predicate(op, false);
                self.builder
                    .build_int_compare(pred, l, r, "icmp.ptr")
                    .map_err(|e| internal(format!("icmp.ptr: {e}")))?
            }
            _ => return Err(internal(format!("invalid comparison operands for {op:?}"))),
        };
        Ok(self
            .builder
            .build_int_z_extend(cmp, self.i32_type(), "cmp.i32")
            .map_err(|e| internal(format!("cmp zext: {e}")))?
            .into())
    }

    fn emit_call(
        &self,
        callee: Callee,
        sig: &Sig,
        args: &[Value],
    ) -> Result<Vec<BasicValueEnum<'ctx>>, EmitError> {
        if args.len() != sig.params.len() {
            return Err(internal(format!(
                "call has {} arguments, signature has {}",
                args.len(),
                sig.params.len()
            )));
        }
        let mut call_args: Vec<BasicMetadataValueEnum<'ctx>> = Vec::new();
        for &a in args {
            for leaf in self.value_leaves(a)? {
                call_args.push(leaf.into());
            }
        }
        let fn_ty = self.fn_type(sig)?;
        let site = match callee {
            Callee::Direct(f) => {
                let func = self
                    .functions
                    .get(f as usize)
                    .ok_or_else(|| internal(format!("function #{f} out of range")))?;
                self.builder
                    .build_call(*func, &call_args, "call")
                    .map_err(|e| internal(format!("direct call to f{f}: {e}")))?
            }
            Callee::Extern(e) => match self.externs.get(e as usize) {
                Some(ExternSymbol::Function(func)) => self
                    .builder
                    .build_call(*func, &call_args, "call")
                    .map_err(|e| internal(format!("call to extern e{e}: {e}")))?,
                _ => return Err(internal(format!("extern e{e} is not callable"))),
            },
            Callee::Indirect(v) => {
                let ptr = self.as_pointer(self.value(v)?)?;
                self.builder
                    .build_indirect_call(fn_ty, ptr, &call_args, "icall")
                    .map_err(|e| internal(format!("indirect call: {e}")))?
            }
        };
        Ok(match site.try_as_basic_value() {
            ValueKind::Instruction(_) => Vec::new(),
            ValueKind::Basic(v) => match sig.ret {
                Ty::Pair => {
                    let pair = match v {
                        BasicValueEnum::StructValue(s) => s,
                        _ => return Err(internal("pair call result")),
                    };
                    let a = self
                        .builder
                        .build_extract_value(pair, 0, "pair.0")
                        .map_err(|e| internal(format!("extract pair.0: {e}")))?;
                    let b = self
                        .builder
                        .build_extract_value(pair, 1, "pair.1")
                        .map_err(|e| internal(format!("extract pair.1: {e}")))?;
                    vec![a, b]
                }
                Ty::Agg(id) => {
                    let n = self.nir.aggs[id as usize].leaves.len();
                    if n == 1 {
                        vec![v]
                    } else {
                        let s = match v {
                            BasicValueEnum::StructValue(s) => s,
                            _ => return Err(internal("aggregate call result")),
                        };
                        (0..n)
                            .map(|i| {
                                self.builder
                                    .build_extract_value(s, i as u32, "agg.leaf")
                                    .map_err(|e| internal(format!("extract agg leaf {i}: {e}")))
                            })
                            .collect::<Result<_, _>>()?
                    }
                }
                _ => vec![v],
            },
        })
    }

    fn emit_term(&mut self, f: &'a Function, cur: BlockId, term: &Term) -> Result<(), EmitError> {
        match term {
            Term::Br(b) => {
                self.record_edge(f, cur, *b)?;
                self.builder
                    .build_unconditional_branch(self.block(*b)?)
                    .map_err(|e| internal(format!("br: {e}")))?;
            }
            Term::BrIf { cond, then_, else_ } => {
                let cond = self
                    .as_int(self.value(*cond)?)
                    .map_err(|_| internal("br_if condition is not an integer"))?;
                let test = self
                    .builder
                    .build_int_compare(
                        inkwell::IntPredicate::NE,
                        cond,
                        self.i32_type().const_zero(),
                        "br.cond",
                    )
                    .map_err(|e| internal(format!("br_if condition: {e}")))?;
                self.record_edge(f, cur, *then_)?;
                self.record_edge(f, cur, *else_)?;
                self.builder
                    .build_conditional_branch(test, self.block(*then_)?, self.block(*else_)?)
                    .map_err(|e| internal(format!("br_if: {e}")))?;
            }
            Term::Switch {
                on,
                ty,
                cases,
                default,
            } => {
                let scrutinee = self
                    .as_int(self.value(*on)?)
                    .map_err(|_| internal("switch scrutinee is not an integer"))?;
                let ty = match ty {
                    Scalar::I32 => self.i32_type(),
                    Scalar::I64 => self.i64_type(),
                    _ => return Err(internal("switch scrutinee must be i32 or i64")),
                };
                let mut case_vals: Vec<(IntValue<'ctx>, BasicBlock<'ctx>)> = Vec::new();
                for &(key, b) in cases {
                    self.record_edge(f, cur, b)?;
                    case_vals.push((ty.const_int(key as u64, true), self.block(b)?));
                }
                self.record_edge(f, cur, *default)?;
                self.builder
                    .build_switch(scrutinee, self.block(*default)?, &case_vals)
                    .map_err(|e| internal(format!("switch: {e}")))?;
            }
            Term::Return(values) => match values.len() {
                0 => {
                    self.builder
                        .build_return(None)
                        .map_err(|e| internal(format!("ret void: {e}")))?;
                }
                1 if matches!(f.sig.ret, Ty::Agg(_)) => {
                    let leaves = self.value_leaves(values[0])?;
                    let v = match f.sig.ret {
                        Ty::Agg(id) if self.nir.aggs[id as usize].leaves.len() == 1 => leaves[0],
                        Ty::Agg(_) => {
                            let ty = self.agg_ret_type(match f.sig.ret {
                                Ty::Agg(id) => id,
                                _ => unreachable!(),
                            });
                            let mut agg = match ty {
                                BasicTypeEnum::StructType(s) => {
                                    inkwell::values::AggregateValueEnum::StructValue(s.get_undef())
                                }
                                _ => return Err(internal("expected an aggregate return type")),
                            };
                            for (i, leaf) in leaves.iter().enumerate() {
                                agg = self
                                    .builder
                                    .build_insert_value(agg, *leaf, i as u32, "agg.leaf")
                                    .map_err(|e| internal(format!("ret agg insert {i}: {e}")))?;
                            }
                            match agg {
                                inkwell::values::AggregateValueEnum::StructValue(s) => {
                                    BasicValueEnum::StructValue(s)
                                }
                                _ => return Err(internal("ret agg: expected a struct")),
                            }
                        }
                        _ => unreachable!(),
                    };
                    self.builder
                        .build_return(Some(&v))
                        .map_err(|e| internal(format!("ret agg: {e}")))?;
                }
                1 => {
                    let v = self.value(values[0])?;
                    self.builder
                        .build_return(Some(&v))
                        .map_err(|e| internal(format!("ret: {e}")))?;
                }
                2 => {
                    let a = self.as_int(self.value(values[0])?)?;
                    let b = self.as_int(self.value(values[1])?)?;
                    let undef = self.pair_type().get_undef();
                    let pair = self
                        .builder
                        .build_insert_value(undef, a, 0, "pair.0")
                        .map_err(|e| internal(format!("ret pair insert 0: {e}")))?;
                    let pair = self
                        .builder
                        .build_insert_value(pair, b, 1, "pair.1")
                        .map_err(|e| internal(format!("ret pair insert 1: {e}")))?;
                    let value = match pair {
                        inkwell::values::AggregateValueEnum::StructValue(s) => {
                            BasicValueEnum::StructValue(s)
                        }
                        _ => return Err(internal("ret pair: expected a struct")),
                    };
                    self.builder
                        .build_return(Some(&value))
                        .map_err(|e| internal(format!("ret pair: {e}")))?;
                }
                _ => return Err(internal("return has more than two values")),
            },
            Term::Unreachable => {
                self.builder
                    .build_unreachable()
                    .map_err(|e| internal(format!("unreachable: {e}")))?;
            }
        }
        Ok(())
    }

    fn block(&self, b: BlockId) -> Result<BasicBlock<'ctx>, EmitError> {
        self.blocks
            .get(b as usize)
            .copied()
            .ok_or_else(|| internal(format!("block #{b} out of range")))
    }
}

fn int_predicate(op: crate::nir::CmpOp, signed: bool) -> inkwell::IntPredicate {
    use crate::nir::CmpOp;
    use inkwell::IntPredicate;
    match (op, signed) {
        (CmpOp::Eq, _) => IntPredicate::EQ,
        (CmpOp::Ne, _) => IntPredicate::NE,
        (CmpOp::Lt | CmpOp::Flt, true) => IntPredicate::SLT,
        (CmpOp::Le | CmpOp::Fle, true) => IntPredicate::SLE,
        (CmpOp::Gt | CmpOp::Fgt, true) => IntPredicate::SGT,
        (CmpOp::Ge | CmpOp::Fge, true) => IntPredicate::SGE,
        (CmpOp::Lt | CmpOp::Flt | CmpOp::Ult, false) => IntPredicate::ULT,
        (CmpOp::Le | CmpOp::Fle | CmpOp::Ule, false) => IntPredicate::ULE,
        (CmpOp::Gt | CmpOp::Fgt | CmpOp::Ugt, false) => IntPredicate::UGT,
        (CmpOp::Ge | CmpOp::Fge | CmpOp::Uge, false) => IntPredicate::UGE,
        (CmpOp::Ult | CmpOp::Ule | CmpOp::Ugt | CmpOp::Uge, true) => {
            unreachable!("unsigned comparison must not use signed predicates")
        }
    }
}
