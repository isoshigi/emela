//! A direct LLVM IR builder for one function.
//!
//! LIR locals are mapped to LLVM `alloca`s created in a dedicated entry block; every operation
//! is emitted straight into LLVM IR with `inkwell`. There is no intermediate SSA IR or CFG: the
//! builder wrapper only keeps Rust-side handles (local slots, block ids and LLVM values). LLVM's
//! `mem2reg`/SROA passes recover SSA values during optimisation, and at `OptLevel::None` the
//! stack-resident locals are still valid, verified LLVM IR. This avoids rebuilding a second SSA
//! construction pass while keeping the lowering identical in behaviour at every optimisation
//! level.

use inkwell::AddressSpace;
use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::types::{
    AsTypeRef, BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType, IntType, PointerType,
    StructType,
};
use inkwell::values::{
    AsValueRef, BasicMetadataValueEnum, BasicValue, BasicValueEnum, CallSiteValue, FunctionValue,
    GlobalValue, InstructionValue, IntValue, MetadataValue, PointerValue, ValueKind,
};

use crate::types::{AggId, Const, Scalar, Sig, Ty};
use crate::values::Values;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct LocalId(u32);

impl LocalId {
    #[inline]
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl std::fmt::Display for LocalId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

/// A block handle returned by [`FnBuilder::block`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct BlockId(u32);

/// An operand to a builder operation: a local, a constant, null, or an already-built scalar LLVM
/// value (a global pointer, a constant bit pattern, ...). Aggregates always live in a local with
/// one alloca per scalar leaf.
#[derive(Debug, Clone, Copy)]
pub(super) enum Value<'ctx> {
    Local(LocalId),
    Const(Const),
    Null,
    Scalar(BasicValueEnum<'ctx>),
}

impl<'ctx> From<LocalId> for Value<'ctx> {
    fn from(l: LocalId) -> Self {
        Value::Local(l)
    }
}

impl<'ctx> From<BasicValueEnum<'ctx>> for Value<'ctx> {
    fn from(v: BasicValueEnum<'ctx>) -> Self {
        Value::Scalar(v)
    }
}

impl<'ctx> From<PointerValue<'ctx>> for Value<'ctx> {
    fn from(v: PointerValue<'ctx>) -> Self {
        Value::Scalar(v.into())
    }
}

/// Branch weights for a conditional branch, attached as LLVM `!prof` metadata in
/// `!{!"branch_weights", i32 then, i32 else}` order.
///
/// Weights are attached only to branches whose cold direction follows from the LIR structure
/// (a defect or failure edge, a bounds check, a null check, a failed allocation or a runtime
/// slow path). Loops, backedges and branches without structural evidence keep no weights.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct BranchWeights {
    pub then: u32,
    pub else_: u32,
}

impl BranchWeights {
    pub const fn new(then: u32, else_: u32) -> Self {
        Self { then, else_ }
    }
}

/// A branch whose `then` edge is the cold path and whose `else` edge is the hot path.
pub(super) const COLD_THEN: BranchWeights = BranchWeights::new(1, 16);
/// A branch whose `else` edge is the cold runtime slow path and whose `then` edge is the hot path.
pub(super) const SLOW_ELSE: BranchWeights = BranchWeights::new(4, 1);

/// Coarse, mutually disjoint memory regions for LLVM TBAA (`!tbaa`).
///
/// The tags describe where an object lives, not its language type, so type-punned views of the
/// same storage share one tag:
///
/// * [`TbaaTag::Static`]: immutable descriptors, string literals, static nullary objects and
///   static closures emitted as constant globals by [`crate::layout::Statics`].
/// * [`TbaaTag::HeapHeader`]: the `rc`, `aux` and `desc` header fields of heap objects,
///   including the recycled-object `next` word that overlaps `rc`/`aux`.
/// * [`TbaaTag::HeapSlot`]: every `em_word` slot of a heap object, array element and boxed
///   value. Float, Int64, record and array views all use this one tag.
/// * [`TbaaTag::Stack`]: `alloca`s of the current function, including local leaves and stack
///   byte slots.
/// * [`TbaaTag::MutableGlobal`]: mutable runtime globals such as `em_const` cells, export slots,
///   `em_defect`, `em_failure`, `em_sched`, `em_live`, `em_bins` and `em_suspending`.
///
/// Tags must only be attached when the provenance of the accessed pointer is statically known.
/// Accesses whose pointer could be a static object or a heap object (for example the slot of a
/// closure that may be a static closure), accesses to static/heap string data, and accesses
/// crossing runtime calls in a way that could alias another category are left untagged: no TBAA
/// is always sound, while an unjustified tag could produce a false no-alias and miscompile.
#[allow(dead_code)] // Static/HeapHeader are currently attached by the textual runtime shims.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TbaaTag {
    Static,
    HeapHeader,
    HeapSlot,
    Stack,
    MutableGlobal,
}

/// Metadata for a load instruction.
///
/// `invariant` (`!invariant.load`) may only be set when the loaded location is truly immutable
/// for the whole execution: constant descriptors, static string literals and static nullary or
/// closure objects. It must never be set for heap headers, heap slots, `em_const` cells,
/// mutable globals, `em_sched` or `em_bins`.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct LoadMeta {
    pub tbaa: Option<TbaaTag>,
    pub invariant: bool,
}

impl LoadMeta {
    pub const fn tagged(tag: TbaaTag) -> Self {
        Self {
            tbaa: Some(tag),
            invariant: false,
        }
    }

    /// An immutable static-data load: tagged [`TbaaTag::Static`] and `!invariant.load`.
    ///
    /// The direct lowering has no immutable static-data loads at present (descriptor fields are
    /// loaded in the runtime shims); the constructor keeps the typed API complete for future
    /// static loads and is exercised by the shim metadata tests through the same tags.
    #[allow(dead_code)]
    pub const fn invariant_static() -> Self {
        Self {
            tbaa: Some(TbaaTag::Static),
            invariant: true,
        }
    }
}

/// Metadata for a store instruction. Stores never carry `!invariant.load`.
#[derive(Debug, Clone, Copy, Default)]
pub(super) struct StoreMeta {
    pub tbaa: Option<TbaaTag>,
}

impl StoreMeta {
    pub const fn tagged(tag: TbaaTag) -> Self {
        Self { tbaa: Some(tag) }
    }
}

struct TbaaMetadata<'ctx> {
    static_: MetadataValue<'ctx>,
    heap_header: MetadataValue<'ctx>,
    heap_slot: MetadataValue<'ctx>,
    stack: MetadataValue<'ctx>,
    mutable_global: MetadataValue<'ctx>,
}

impl<'ctx> TbaaMetadata<'ctx> {
    fn new(context: &'ctx Context) -> Self {
        // Standard LLVM TBAA shape: a root type node with one child type node per memory region,
        // and an access tag `!{type, type, 0}` per region. Sibling type nodes do not alias.
        let root = context.metadata_node(&[context.metadata_string("emela-tbaa").into()]);
        let tag = |name: &str| {
            let zero = context.i64_type().const_zero();
            let ty = context.metadata_node(&[
                context.metadata_string(name).into(),
                root.into(),
                zero.into(),
            ]);
            context.metadata_node(&[ty.into(), ty.into(), zero.into()])
        };
        Self {
            static_: tag("emela-static"),
            heap_header: tag("emela-heap-header"),
            heap_slot: tag("emela-heap-slot"),
            stack: tag("emela-stack"),
            mutable_global: tag("emela-mutable-global"),
        }
    }

    fn get(&self, tag: TbaaTag) -> MetadataValue<'ctx> {
        match tag {
            TbaaTag::Static => self.static_,
            TbaaTag::HeapHeader => self.heap_header,
            TbaaTag::HeapSlot => self.heap_slot,
            TbaaTag::Stack => self.stack,
            TbaaTag::MutableGlobal => self.mutable_global,
        }
    }
}

/// Where a call goes.
#[derive(Clone, Copy)]
pub(super) enum Callee<'ctx> {
    Direct(FunctionValue<'ctx>),
    /// The value is a pointer to a C-ABI function (a closure's `em_fnptr`).
    Indirect(Value<'ctx>),
}

#[derive(Clone)]
struct LocalSlot<'ctx> {
    ty: Ty,
    leaves: Vec<PointerValue<'ctx>>,
    leaf_types: Vec<BasicTypeEnum<'ctx>>,
}

pub(super) struct FnBuilder<'ctx, 'v, 'm> {
    context: &'ctx Context,
    values: &'v Values<'m>,
    func: FunctionValue<'ctx>,
    sig: Sig,
    alloca_builder: Builder<'ctx>,
    builder: Builder<'ctx>,
    blocks: Vec<BasicBlock<'ctx>>,
    current: BlockId,
    entry_block: BlockId,
    locals: Vec<LocalSlot<'ctx>>,
    /// Pointer locals holding the creation reference of an `Agg -> Any` box created at one
    /// conversion site, released by the lowering on every return path.
    view_slots: Vec<LocalId>,
    /// Whether semantic metadata (`!prof`, `!tbaa`, `!invariant.load`) is attached.
    metadata: bool,
    prof_kind: u32,
    tbaa_kind: u32,
    invariant_load_kind: u32,
    invariant_load_md: Option<MetadataValue<'ctx>>,
    tbaa: Option<TbaaMetadata<'ctx>>,
}

impl<'ctx, 'v, 'm> FnBuilder<'ctx, 'v, 'm> {
    pub(super) fn new(
        context: &'ctx Context,
        values: &'v Values<'m>,
        func: FunctionValue<'ctx>,
        sig: Sig,
        metadata: bool,
    ) -> Self {
        let (prof_kind, tbaa_kind, invariant_load_kind, invariant_load_md, tbaa) = if metadata {
            (
                context.get_kind_id("prof"),
                context.get_kind_id("tbaa"),
                context.get_kind_id("invariant.load"),
                Some(context.metadata_node(&[])),
                Some(TbaaMetadata::new(context)),
            )
        } else {
            (0, 0, 0, None, None)
        };
        let alloca_block = context.append_basic_block(func, "allocas");
        let body_entry = context.append_basic_block(func, "entry");
        let alloca_builder = context.create_builder();
        alloca_builder.position_at_end(alloca_block);
        let builder = context.create_builder();
        builder.position_at_end(body_entry);
        let params = sig.params.clone();
        let mut fb = FnBuilder {
            context,
            values,
            func,
            sig,
            alloca_builder,
            builder,
            blocks: vec![alloca_block, body_entry],
            current: BlockId(1),
            entry_block: BlockId(1),
            locals: Vec::new(),
            view_slots: Vec::new(),
            metadata,
            prof_kind,
            tbaa_kind,
            invariant_load_kind,
            invariant_load_md,
            tbaa,
        };
        // Parameters are locals `0..sig.params.len()`. Aggregate parameters arrive as one LLVM
        // argument per scalar leaf.
        let mut pi = 0u32;
        for (i, &ty) in params.iter().enumerate() {
            let l = fb.local(ty);
            let n = fb.leaf_types(ty).len();
            let mut vals = Vec::with_capacity(n);
            for k in 0..n {
                let value = func
                    .get_nth_param(pi + k as u32)
                    .unwrap_or_else(|| panic!("missing parameter {} of function", pi + k as u32));
                vals.push(value);
            }
            pi += n as u32;
            fb.store_param(l, &vals);
            debug_assert_eq!(l.index(), i);
        }
        fb
    }

    pub(super) fn ret_ty(&self) -> Ty {
        self.sig.ret
    }

    pub(super) fn set_entry(&mut self, b: BlockId) {
        self.entry_block = b;
    }

    pub(super) fn local_ty(&self, l: LocalId) -> Option<Ty> {
        self.locals.get(l.index()).map(|s| s.ty)
    }

    pub(super) fn param(&self, i: usize) -> LocalId {
        LocalId::new(i as u32)
    }

    pub(super) fn ptr_type(&self) -> PointerType<'ctx> {
        self.context.ptr_type(AddressSpace::default())
    }

    pub(super) fn i8_type(&self) -> IntType<'ctx> {
        self.context.i8_type()
    }

    pub(super) fn i32_type(&self) -> IntType<'ctx> {
        self.context.i32_type()
    }

    pub(super) fn i64_type(&self) -> IntType<'ctx> {
        self.context.i64_type()
    }

    pub(super) fn f64_type(&self) -> inkwell::types::FloatType<'ctx> {
        self.context.f64_type()
    }

    pub(super) fn pair_type(&self) -> StructType<'ctx> {
        self.context
            .struct_type(&[self.i64_type().into(), self.i64_type().into()], false)
    }

    pub(super) fn scalar_basic_type(&self, ty: Scalar) -> BasicTypeEnum<'ctx> {
        match ty {
            Scalar::I32 => self.i32_type().into(),
            Scalar::I64 => self.i64_type().into(),
            Scalar::F64 => self.f64_type().into(),
            Scalar::Ptr => self.ptr_type().into(),
        }
    }

    fn scalar_align(&self, ty: Scalar) -> u32 {
        match ty {
            Scalar::I32 => 4,
            Scalar::I64 | Scalar::F64 | Scalar::Ptr => 8,
        }
    }

    fn type_align(&self, ty: BasicTypeEnum<'ctx>) -> u32 {
        match ty {
            BasicTypeEnum::IntType(i) => {
                if i.get_bit_width() == 32 {
                    4
                } else {
                    8
                }
            }
            BasicTypeEnum::FloatType(_) | BasicTypeEnum::PointerType(_) => 8,
            _ => 8,
        }
    }

    fn zero_value(&self, ty: BasicTypeEnum<'ctx>) -> BasicValueEnum<'ctx> {
        match ty {
            BasicTypeEnum::IntType(i) => i.const_zero().into(),
            BasicTypeEnum::FloatType(f) => f.const_zero().into(),
            BasicTypeEnum::PointerType(p) => p.const_null().into(),
            _ => unreachable!("local leaf must be a scalar"),
        }
    }

    pub(super) fn leaf_types(&self, ty: Ty) -> Vec<BasicTypeEnum<'ctx>> {
        match ty {
            Ty::Void => Vec::new(),
            Ty::Agg(id) => self
                .values
                .get(id)
                .leaves
                .iter()
                .map(|&s| self.scalar_basic_type(s))
                .collect(),
            Ty::Pair => vec![self.i64_type().into(), self.i64_type().into()],
            t => vec![self.scalar_basic_type(match t {
                Ty::I32 => Scalar::I32,
                Ty::I64 => Scalar::I64,
                Ty::F64 => Scalar::F64,
                Ty::Ptr => Scalar::Ptr,
                Ty::Void | Ty::Pair | Ty::Agg(_) => unreachable!(),
            })],
        }
    }

    pub(super) fn agg_ret_type(&self, id: AggId) -> BasicTypeEnum<'ctx> {
        let leaves = self.leaf_types(Ty::Agg(id));
        match leaves.len() {
            1 => leaves[0],
            _ => self.context.struct_type(&leaves, false).into(),
        }
    }

    pub(super) fn fn_type(&self, sig: &Sig) -> FunctionType<'ctx> {
        let mut params = Vec::new();
        for &ty in &sig.params {
            for leaf in self.leaf_types(ty) {
                params.push(BasicMetadataTypeEnum::from(leaf));
            }
        }
        match sig.ret {
            Ty::Void => self.context.void_type().fn_type(&params, false),
            Ty::Pair => self.pair_type().fn_type(&params, false),
            Ty::Agg(id) => self.agg_ret_type(id).fn_type(&params, false),
            ret => {
                let ty = self.leaf_types(ret);
                ty[0].fn_type(&params, false)
            }
        }
    }

    fn apply_load_meta(&self, inst: InstructionValue<'ctx>, meta: LoadMeta) {
        if !self.metadata {
            return;
        }
        let tbaa = self.tbaa.as_ref().expect("metadata enabled");
        if let Some(tag) = meta.tbaa {
            let _ = inst.set_metadata(tbaa.get(tag), self.tbaa_kind);
        }
        if meta.invariant {
            debug_assert!(
                matches!(meta.tbaa, Some(TbaaTag::Static)),
                "invariant loads are limited to immutable static data"
            );
            let md = self
                .invariant_load_md
                .expect("metadata enabled has an invariant.load marker");
            let _ = inst.set_metadata(md, self.invariant_load_kind);
        }
    }

    fn apply_store_meta(&self, inst: InstructionValue<'ctx>, meta: StoreMeta) {
        if !self.metadata {
            return;
        }
        if let Some(tag) = meta.tbaa {
            let tbaa = self.tbaa.as_ref().expect("metadata enabled");
            let _ = inst.set_metadata(tbaa.get(tag), self.tbaa_kind);
        }
    }

    fn branch_weights_md(&self, weights: BranchWeights) -> MetadataValue<'ctx> {
        let kind = self.context.metadata_string("branch_weights");
        let then = self.i32_type().const_int(u64::from(weights.then), false);
        let else_ = self.i32_type().const_int(u64::from(weights.else_), false);
        self.context
            .metadata_node(&[kind.into(), then.into(), else_.into()])
    }

    fn build_alloca(&mut self, ty: BasicTypeEnum<'ctx>, name: &str) -> PointerValue<'ctx> {
        let p = self
            .alloca_builder
            .build_alloca(ty, name)
            .expect("LLVM alloca");
        if let Some(inst) = p.as_instruction_value() {
            let _ = inst.set_alignment(self.type_align(ty));
        }
        p
    }

    pub(super) fn local(&mut self, ty: Ty) -> LocalId {
        let index = self.locals.len() as u32;
        let leaf_types = self.leaf_types(ty);
        let mut leaves = Vec::with_capacity(leaf_types.len());
        for (k, &bt) in leaf_types.iter().enumerate() {
            let p = self.build_alloca(bt, &format!("l{index}.{k}"));
            let z = self.zero_value(bt);
            let inst = self
                .alloca_builder
                .build_store(p, z)
                .expect("LLVM local zero init");
            let _ = inst.set_alignment(self.type_align(bt));
            self.apply_store_meta(inst, StoreMeta::tagged(TbaaTag::Stack));
            leaves.push(p);
        }
        self.locals.push(LocalSlot {
            ty,
            leaves,
            leaf_types,
        });
        LocalId::new(index)
    }

    fn store_param(&mut self, l: LocalId, vals: &[BasicValueEnum<'ctx>]) {
        let slot = self.locals[l.index()].clone();
        debug_assert_eq!(slot.leaves.len(), vals.len());
        for ((p, &bt), &v) in slot.leaves.iter().zip(&slot.leaf_types).zip(vals.iter()) {
            let inst = self
                .alloca_builder
                .build_store(*p, v)
                .expect("LLVM parameter store");
            let _ = inst.set_alignment(self.type_align(bt));
            self.apply_store_meta(inst, StoreMeta::tagged(TbaaTag::Stack));
        }
    }

    pub(super) fn block(&mut self) -> BlockId {
        let bb = self
            .context
            .append_basic_block(self.func, &format!("b{}", self.blocks.len()));
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(bb);
        id
    }

    pub(super) fn at(&mut self, b: BlockId) {
        self.current = b;
        self.builder.position_at_end(self.blocks[b.0 as usize]);
    }

    pub(super) fn current_id(&self) -> BlockId {
        self.current
    }

    pub(super) fn new_view_slot(&mut self) -> LocalId {
        let slot = self.local(Ty::Ptr);
        self.view_slots.push(slot);
        slot
    }

    pub(super) fn view_slots(&self) -> Vec<LocalId> {
        self.view_slots.clone()
    }

    pub(super) fn is_terminated(&self) -> bool {
        self.blocks[self.current.0 as usize]
            .get_terminator()
            .is_some()
    }

    fn load_leaf(&self, ptr: PointerValue<'ctx>, ty: BasicTypeEnum<'ctx>) -> BasicValueEnum<'ctx> {
        let v = self.builder.build_load(ty, ptr, "l").expect("LLVM load");
        if let Some(inst) = v.as_instruction_value() {
            let _ = inst.set_alignment(self.type_align(ty));
            self.apply_load_meta(inst, LoadMeta::tagged(TbaaTag::Stack));
        }
        v
    }

    fn store_leaf(
        &mut self,
        ptr: PointerValue<'ctx>,
        ty: BasicTypeEnum<'ctx>,
        val: BasicValueEnum<'ctx>,
    ) {
        let inst = self.builder.build_store(ptr, val).expect("LLVM store");
        let _ = inst.set_alignment(self.type_align(ty));
        self.apply_store_meta(inst, StoreMeta::tagged(TbaaTag::Stack));
    }

    fn load_local(&self, l: LocalId) -> Vec<BasicValueEnum<'ctx>> {
        let slot = &self.locals[l.index()];
        slot.leaves
            .iter()
            .zip(&slot.leaf_types)
            .map(|(&p, &bt)| self.load_leaf(p, bt))
            .collect()
    }

    fn store_leaves(&mut self, l: LocalId, leaves: &[BasicValueEnum<'ctx>]) {
        let (leaves_ptrs, leaf_types) = {
            let slot = &self.locals[l.index()];
            (slot.leaves.clone(), slot.leaf_types.clone())
        };
        if leaves_ptrs.is_empty() {
            return;
        }
        assert_eq!(
            leaves_ptrs.len(),
            leaves.len(),
            "local {l} expects {} leaves, got {}",
            leaves_ptrs.len(),
            leaves.len()
        );
        for ((&p, &bt), &v) in leaves_ptrs.iter().zip(&leaf_types).zip(leaves.iter()) {
            self.store_leaf(p, bt, v);
        }
    }

    pub(super) fn value_leaves(&self, v: Value<'ctx>) -> Vec<BasicValueEnum<'ctx>> {
        match v {
            Value::Local(l) => self.load_local(l),
            Value::Const(c) => vec![self.constant(c)],
            Value::Null => vec![self.ptr_type().const_null().into()],
            Value::Scalar(v) => vec![v],
        }
    }

    pub(super) fn scalar(&self, v: Value<'ctx>) -> BasicValueEnum<'ctx> {
        let mut leaves = self.value_leaves(v);
        assert_eq!(leaves.len(), 1, "expected a scalar value");
        leaves.pop().unwrap()
    }

    fn as_int_value(&self, v: BasicValueEnum<'ctx>) -> IntValue<'ctx> {
        match v {
            BasicValueEnum::IntValue(i) => i,
            other => panic!("expected an integer value, got {other:?}"),
        }
    }

    fn as_pointer_value(&self, v: BasicValueEnum<'ctx>) -> PointerValue<'ctx> {
        match v {
            BasicValueEnum::PointerValue(p) => p,
            other => panic!("expected a pointer value, got {other:?}"),
        }
    }

    fn as_float_value(&self, v: BasicValueEnum<'ctx>) -> inkwell::values::FloatValue<'ctx> {
        match v {
            BasicValueEnum::FloatValue(f) => f,
            other => panic!("expected a float value, got {other:?}"),
        }
    }

    pub(super) fn constant(&self, c: Const) -> BasicValueEnum<'ctx> {
        match c {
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
        }
    }

    pub(super) fn const_(&mut self, c: Const) -> LocalId {
        let l = self.local(c.ty());
        let v = self.constant(c);
        self.store_leaves(l, &[v]);
        l
    }

    pub(super) fn i32(&mut self, n: i32) -> LocalId {
        self.const_(Const::I32(n))
    }

    pub(super) fn i64(&mut self, n: i64) -> LocalId {
        self.const_(Const::I64(n))
    }

    pub(super) fn f64(&mut self, bits: u64) -> LocalId {
        self.const_(Const::F64Bits(bits))
    }

    pub(super) fn null(&mut self) -> LocalId {
        let l = self.local(Ty::Ptr);
        let v = self.ptr_type().const_null();
        self.store_leaves(l, &[v.into()]);
        l
    }

    pub(super) fn data(&mut self, g: GlobalValue<'ctx>) -> LocalId {
        let l = self.local(Ty::Ptr);
        let v = g.as_pointer_value();
        self.store_leaves(l, &[v.into()]);
        l
    }

    pub(super) fn func(&mut self, f: FunctionValue<'ctx>) -> LocalId {
        let l = self.local(Ty::Ptr);
        let v = f.as_global_value().as_pointer_value();
        self.store_leaves(l, &[v.into()]);
        l
    }

    pub(super) fn copy(&mut self, ty: Ty, value: impl Into<Value<'ctx>>) -> LocalId {
        let l = self.local(ty);
        let leaves = self.value_leaves(value.into());
        self.store_leaves(l, &leaves);
        l
    }

    pub(super) fn assign(&mut self, dst: LocalId, value: impl Into<Value<'ctx>>) {
        let leaves = self.value_leaves(value.into());
        self.store_leaves(dst, &leaves);
    }

    pub(super) fn stack_slot(&mut self, bytes: u32, align: u32) -> LocalId {
        assert!(align.is_power_of_two() && align >= 1);
        let ty = self.i8_type().array_type(bytes);
        let arr = self
            .alloca_builder
            .build_alloca(ty, "stack")
            .expect("LLVM stack slot alloca");
        if let Some(inst) = arr.as_instruction_value() {
            let _ = inst.set_alignment(align);
        }
        let l = self.local(Ty::Ptr);
        let ptr = {
            let slot = &self.locals[l.index()];
            slot.leaves[0]
        };
        let inst = self
            .alloca_builder
            .build_store(ptr, arr)
            .expect("LLVM stack slot pointer store");
        let _ = inst.set_alignment(8);
        self.apply_store_meta(inst, StoreMeta::tagged(TbaaTag::Stack));
        l
    }

    pub(super) fn agg_zero(&mut self, id: AggId) -> LocalId {
        self.local(Ty::Agg(id))
    }

    pub(super) fn agg(&mut self, id: AggId, leaves: Vec<Value<'ctx>>) -> LocalId {
        let l = self.local(Ty::Agg(id));
        let mut vals = Vec::new();
        for v in leaves {
            vals.extend(self.value_leaves(v));
        }
        self.store_leaves(l, &vals);
        l
    }

    pub(super) fn agg_get(&mut self, ty: Ty, base: impl Into<Value<'ctx>>, index: u32) -> LocalId {
        let leaves = self.value_leaves(base.into());
        let v = *leaves
            .get(index as usize)
            .expect("aggregate leaf index out of range");
        let l = self.local(ty);
        self.store_leaves(l, &[v]);
        l
    }

    fn byte_ptr(&self, base: Value<'ctx>, offset: i64) -> PointerValue<'ctx> {
        let base = self.as_pointer_value(self.scalar(base));
        let off = self.i64_type().const_int(offset as u64, true);
        unsafe {
            self.builder
                .build_in_bounds_gep(self.i8_type(), base, &[off], "ptr.off")
                .expect("LLVM byte GEP")
        }
    }

    pub(super) fn convert(&mut self, to: Scalar, value: impl Into<Value<'ctx>>) -> LocalId {
        let src = self.scalar(value.into());
        let result: BasicValueEnum<'ctx> = match src {
            BasicValueEnum::IntValue(i) => match to {
                Scalar::I32 | Scalar::I64 => {
                    let dst_ty = match to {
                        Scalar::I32 => self.i32_type(),
                        _ => self.i64_type(),
                    };
                    let from_bits = i.get_type().get_bit_width();
                    let to_bits = dst_ty.get_bit_width();
                    if from_bits == to_bits {
                        i.into()
                    } else if from_bits < to_bits {
                        self.builder
                            .build_int_z_extend(i, dst_ty, "zext")
                            .expect("convert zext")
                            .into()
                    } else {
                        self.builder
                            .build_int_truncate(i, dst_ty, "trunc")
                            .expect("convert trunc")
                            .into()
                    }
                }
                Scalar::F64 => self
                    .builder
                    .build_signed_int_to_float(i, self.f64_type(), "sitofp")
                    .expect("convert sitofp")
                    .into(),
                Scalar::Ptr => panic!("cannot convert an integer to a pointer"),
            },
            BasicValueEnum::PointerValue(p) => match to {
                Scalar::I32 | Scalar::I64 => {
                    let ty = match to {
                        Scalar::I32 => self.i32_type(),
                        _ => self.i64_type(),
                    };
                    self.builder
                        .build_ptr_to_int(p, ty, "ptrtoint")
                        .expect("convert ptrtoint")
                        .into()
                }
                _ => panic!("cannot convert a pointer except to an integer"),
            },
            other => panic!("invalid source type for Convert: {other:?}"),
        };
        let l = self.local(to.ty());
        self.store_leaves(l, &[result]);
        l
    }

    pub(super) fn bitcast(&mut self, to: Scalar, value: impl Into<Value<'ctx>>) -> LocalId {
        let src = self.scalar(value.into());
        let dst_ty = self.scalar_basic_type(to);
        let result: BasicValueEnum<'ctx> = if src.get_type() == dst_ty {
            src
        } else {
            match (src, to) {
                (BasicValueEnum::IntValue(i), Scalar::Ptr) => self
                    .builder
                    .build_int_to_ptr(i, self.ptr_type(), "inttoptr")
                    .expect("bitcast inttoptr")
                    .into(),
                (BasicValueEnum::PointerValue(p), Scalar::I64 | Scalar::I32) => {
                    let ty = if to == Scalar::I32 {
                        self.i32_type()
                    } else {
                        self.i64_type()
                    };
                    self.builder
                        .build_ptr_to_int(p, ty, "ptrtoint")
                        .expect("bitcast ptrtoint")
                        .into()
                }
                (BasicValueEnum::IntValue(i), Scalar::F64) => self
                    .builder
                    .build_bit_cast(i, self.f64_type(), "bitcast")
                    .expect("bitcast i64->f64"),
                (BasicValueEnum::FloatValue(f), Scalar::I64) => self
                    .builder
                    .build_bit_cast(f, self.i64_type(), "bitcast")
                    .expect("bitcast f64->i64"),
                (BasicValueEnum::IntValue(i), Scalar::I64 | Scalar::I32)
                    if i.get_type().get_bit_width() as u32 == self.type_align(dst_ty) * 8 =>
                {
                    src
                }
                _ => panic!("invalid operands for Bitcast: {src:?} to {to:?}"),
            }
        };
        let l = self.local(to.ty());
        self.store_leaves(l, &[result]);
        l
    }

    pub(super) fn ptr_add(
        &mut self,
        base: impl Into<Value<'ctx>>,
        offset: impl Into<Value<'ctx>>,
    ) -> LocalId {
        let base = self.as_pointer_value(self.scalar(base.into()));
        let off = self.as_int_value(self.scalar(offset.into()));
        let ptr = unsafe {
            self.builder
                .build_in_bounds_gep(self.i8_type(), base, &[off], "ptradd")
                .expect("LLVM ptradd GEP")
        };
        let l = self.local(Ty::Ptr);
        self.store_leaves(l, &[ptr.into()]);
        l
    }

    pub(super) fn int_bin(
        &mut self,
        op: crate::types::IntBinOp,
        ty: Scalar,
        a: impl Into<Value<'ctx>>,
        b: impl Into<Value<'ctx>>,
    ) -> LocalId {
        use crate::types::IntBinOp;
        let lhs = self.scalar(a.into());
        let rhs = self.scalar(b.into());
        let is_ptr = ty == Scalar::Ptr;
        let (lhs, rhs): (IntValue<'ctx>, IntValue<'ctx>) = if is_ptr {
            (
                self.builder
                    .build_ptr_to_int(self.as_pointer_value(lhs), self.i64_type(), "lhs")
                    .expect("ptrtoint"),
                self.builder
                    .build_ptr_to_int(self.as_pointer_value(rhs), self.i64_type(), "rhs")
                    .expect("ptrtoint"),
            )
        } else {
            (self.as_int_value(lhs), self.as_int_value(rhs))
        };
        let int_ty = lhs.get_type();
        let bits = int_ty.get_bit_width();
        let wrapped_shift = |rhs: IntValue<'ctx>| -> IntValue<'ctx> {
            let mask = int_ty.const_int((bits - 1) as u64, false);
            self.builder
                .build_and(rhs, mask, "shift.mask")
                .expect("shift mask")
        };
        let result = match op {
            IntBinOp::Add => self.builder.build_int_add(lhs, rhs, "add").expect("add"),
            IntBinOp::Sub => self.builder.build_int_sub(lhs, rhs, "sub").expect("sub"),
            IntBinOp::Mul => self.builder.build_int_mul(lhs, rhs, "mul").expect("mul"),
            IntBinOp::UDiv => self
                .builder
                .build_int_unsigned_div(lhs, rhs, "udiv")
                .expect("udiv"),
            IntBinOp::URem => self
                .builder
                .build_int_unsigned_rem(lhs, rhs, "urem")
                .expect("urem"),
            IntBinOp::BitAnd => self.builder.build_and(lhs, rhs, "and").expect("and"),
            IntBinOp::BitOr => self.builder.build_or(lhs, rhs, "or").expect("or"),
            IntBinOp::BitXor => self.builder.build_xor(lhs, rhs, "xor").expect("xor"),
            IntBinOp::Shl => self
                .builder
                .build_left_shift(lhs, wrapped_shift(rhs), "shl")
                .expect("shl"),
            IntBinOp::Shr => self
                .builder
                .build_right_shift(lhs, wrapped_shift(rhs), true, "ashr")
                .expect("ashr"),
            IntBinOp::UShr => self
                .builder
                .build_right_shift(lhs, wrapped_shift(rhs), false, "lshr")
                .expect("lshr"),
        };
        let result: BasicValueEnum<'ctx> = if is_ptr {
            self.builder
                .build_int_to_ptr(result, self.ptr_type(), "inttoptr")
                .expect("inttoptr")
                .into()
        } else {
            result.into()
        };
        let l = self.local(ty.ty());
        self.store_leaves(l, &[result]);
        l
    }

    pub(super) fn f64_bin(
        &mut self,
        op: crate::types::F64BinOp,
        a: impl Into<Value<'ctx>>,
        b: impl Into<Value<'ctx>>,
    ) -> LocalId {
        use crate::types::F64BinOp;
        let lhs = self.as_float_value(self.scalar(a.into()));
        let rhs = self.as_float_value(self.scalar(b.into()));
        let result = match op {
            F64BinOp::Add => self
                .builder
                .build_float_add(lhs, rhs, "fadd")
                .expect("fadd"),
            F64BinOp::Sub => self
                .builder
                .build_float_sub(lhs, rhs, "fsub")
                .expect("fsub"),
            F64BinOp::Mul => self
                .builder
                .build_float_mul(lhs, rhs, "fmul")
                .expect("fmul"),
            F64BinOp::Div => self
                .builder
                .build_float_div(lhs, rhs, "fdiv")
                .expect("fdiv"),
        };
        let l = self.local(Ty::F64);
        self.store_leaves(l, &[result.into()]);
        l
    }

    pub(super) fn un(
        &mut self,
        op: crate::types::UnOp,
        ty: Scalar,
        a: impl Into<Value<'ctx>>,
    ) -> LocalId {
        use crate::types::UnOp;
        let v = self.scalar(a.into());
        let result: BasicValueEnum<'ctx> = match op {
            UnOp::Neg => match ty {
                Scalar::F64 => self
                    .builder
                    .build_float_neg(self.as_float_value(v), "fneg")
                    .expect("fneg")
                    .into(),
                Scalar::I32 | Scalar::I64 => self
                    .builder
                    .build_int_neg(self.as_int_value(v), "neg")
                    .expect("neg")
                    .into(),
                Scalar::Ptr => panic!("cannot negate a pointer"),
            },
            UnOp::BitNot => self
                .builder
                .build_not(self.as_int_value(v), "not")
                .expect("not")
                .into(),
            UnOp::LogNot => {
                let zero = match ty {
                    Scalar::F64 => self.f64_type().const_zero().into(),
                    Scalar::Ptr => self.ptr_type().const_null().into(),
                    _ => self.as_int_value(v).get_type().const_zero().into(),
                };
                let cmp = match (v, zero) {
                    (BasicValueEnum::FloatValue(f), BasicValueEnum::FloatValue(z)) => self
                        .builder
                        .build_float_compare(inkwell::FloatPredicate::OEQ, f, z, "lognot")
                        .expect("lognot"),
                    (BasicValueEnum::IntValue(i), BasicValueEnum::IntValue(z)) => self
                        .builder
                        .build_int_compare(inkwell::IntPredicate::EQ, i, z, "lognot")
                        .expect("lognot"),
                    (BasicValueEnum::PointerValue(p), BasicValueEnum::PointerValue(z)) => self
                        .builder
                        .build_int_compare(inkwell::IntPredicate::EQ, p, z, "lognot")
                        .expect("lognot"),
                    _ => panic!("lognot operand mismatch"),
                };
                self.builder
                    .build_int_z_extend(cmp, self.i32_type(), "lognot.i32")
                    .expect("lognot zext")
                    .into()
            }
        };
        let result_ty = match op {
            UnOp::LogNot => Ty::I32,
            _ => ty.ty(),
        };
        let l = self.local(result_ty);
        self.store_leaves(l, &[result]);
        l
    }

    pub(super) fn cmp(
        &mut self,
        op: crate::types::CmpOp,
        ty: Scalar,
        a: impl Into<Value<'ctx>>,
        b: impl Into<Value<'ctx>>,
    ) -> LocalId {
        use crate::types::CmpOp;
        let lhs = self.scalar(a.into());
        let rhs = self.scalar(b.into());
        let cmp = match (ty, lhs, rhs) {
            (Scalar::F64, BasicValueEnum::FloatValue(l), BasicValueEnum::FloatValue(r)) => {
                let pred = match op {
                    CmpOp::Eq => inkwell::FloatPredicate::OEQ,
                    CmpOp::Ne => inkwell::FloatPredicate::UNE,
                    CmpOp::Lt => inkwell::FloatPredicate::OLT,
                    CmpOp::Le => inkwell::FloatPredicate::OLE,
                    CmpOp::Gt => inkwell::FloatPredicate::OGT,
                    CmpOp::Ge => inkwell::FloatPredicate::OGE,
                    _ => panic!("invalid float comparison {op:?}"),
                };
                self.builder
                    .build_float_compare(pred, l, r, "fcmp")
                    .expect("fcmp")
            }
            (_, BasicValueEnum::IntValue(l), BasicValueEnum::IntValue(r)) => {
                let signed = !matches!(op, CmpOp::Ult | CmpOp::Ule | CmpOp::Ugt | CmpOp::Uge);
                let pred = int_predicate(op, signed);
                self.builder
                    .build_int_compare(pred, l, r, "icmp")
                    .expect("icmp")
            }
            (Scalar::Ptr, BasicValueEnum::PointerValue(l), BasicValueEnum::PointerValue(r)) => {
                let pred = int_predicate(op, false);
                self.builder
                    .build_int_compare(pred, l, r, "icmp.ptr")
                    .expect("icmp.ptr")
            }
            _ => panic!("invalid comparison operands for {op:?}"),
        };
        let i32v = self
            .builder
            .build_int_z_extend(cmp, self.i32_type(), "cmp.i32")
            .expect("cmp zext");
        let l = self.local(Ty::I32);
        self.store_leaves(l, &[i32v.into()]);
        l
    }

    /// Loads a scalar with typed metadata (`!tbaa` and/or `!invariant.load`). Pass
    /// `LoadMeta::default()` to omit TBAA when the pointer provenance is uncertain.
    pub(super) fn load_with(
        &mut self,
        ty: Scalar,
        base: impl Into<Value<'ctx>>,
        offset: i64,
        meta: LoadMeta,
    ) -> LocalId {
        let addr = self.byte_ptr(base.into(), offset);
        let val = self
            .builder
            .build_load(self.scalar_basic_type(ty), addr, "load")
            .expect("LLVM load");
        if let Some(inst) = val.as_instruction_value() {
            let _ = inst.set_alignment(self.scalar_align(ty));
            self.apply_load_meta(inst, meta);
        }
        let l = self.local(ty.ty());
        self.store_leaves(l, &[val]);
        l
    }

    /// Stores a scalar with typed metadata (`!tbaa`). Pass `StoreMeta::default()` to omit TBAA
    /// when the pointer provenance is uncertain.
    pub(super) fn store_with(
        &mut self,
        ty: Scalar,
        base: impl Into<Value<'ctx>>,
        offset: i64,
        value: impl Into<Value<'ctx>>,
        meta: StoreMeta,
    ) {
        let addr = self.byte_ptr(base.into(), offset);
        let val = self.scalar(value.into());
        let inst = self.builder.build_store(addr, val).expect("LLVM store");
        let _ = inst.set_alignment(self.scalar_align(ty));
        self.apply_store_meta(inst, meta);
    }

    pub(super) fn call(
        &mut self,
        dst: Vec<LocalId>,
        callee: Callee<'ctx>,
        sig: Sig,
        args: Vec<Value<'ctx>>,
    ) {
        assert_eq!(
            args.len(),
            sig.params.len(),
            "call has {} arguments, signature has {}",
            args.len(),
            sig.params.len()
        );
        let mut call_args: Vec<BasicMetadataValueEnum<'ctx>> = Vec::new();
        for a in args {
            for leaf in self.value_leaves(a) {
                call_args.push(leaf.into());
            }
        }
        let site: CallSiteValue<'ctx> = match callee {
            Callee::Direct(f) => self
                .builder
                .build_call(f, &call_args, "call")
                .expect("direct call"),
            Callee::Indirect(v) => {
                let ptr = self.as_pointer_value(self.scalar(v));
                let fn_ty = self.fn_type(&sig);
                self.builder
                    .build_indirect_call(fn_ty, ptr, &call_args, "icall")
                    .expect("indirect call")
            }
        };
        match site.try_as_basic_value() {
            ValueKind::Instruction(_) => {}
            ValueKind::Basic(v) => match sig.ret {
                Ty::Pair => {
                    let pair = match v {
                        BasicValueEnum::StructValue(s) => s,
                        _ => panic!("pair call result"),
                    };
                    let a = self
                        .builder
                        .build_extract_value(pair, 0, "pair.0")
                        .expect("extract pair.0");
                    let b = self
                        .builder
                        .build_extract_value(pair, 1, "pair.1")
                        .expect("extract pair.1");
                    self.store_leaves(dst[0], &[a]);
                    self.store_leaves(dst[1], &[b]);
                }
                Ty::Agg(id) => {
                    let n = self.values.get(id).leaves.len();
                    if n == 1 {
                        self.store_leaves(dst[0], &[v]);
                    } else {
                        let s = match v {
                            BasicValueEnum::StructValue(s) => s,
                            _ => panic!("aggregate call result"),
                        };
                        let mut leaves = Vec::with_capacity(n);
                        for i in 0..n {
                            let leaf = self
                                .builder
                                .build_extract_value(s, i as u32, "agg.leaf")
                                .expect("extract agg leaf");
                            leaves.push(leaf);
                        }
                        self.store_leaves(dst[0], &leaves);
                    }
                }
                Ty::Void => {}
                _ => self.store_leaves(dst[0], &[v]),
            },
        }
    }

    pub(super) fn br(&mut self, target: BlockId) {
        self.builder
            .build_unconditional_branch(self.blocks[target.0 as usize])
            .expect("br");
    }

    pub(super) fn br_if(&mut self, cond: Value<'ctx>, then_: BlockId, else_: BlockId) {
        self.br_if_with(cond, then_, else_, None);
    }

    /// A conditional branch with `!prof` branch weights. Only branches with structural cold
    /// evidence (defects, failures, bounds/null checks, allocation slow paths) use this.
    pub(super) fn br_if_weighted(
        &mut self,
        cond: Value<'ctx>,
        then_: BlockId,
        else_: BlockId,
        weights: BranchWeights,
    ) {
        self.br_if_with(cond, then_, else_, Some(weights));
    }

    fn br_if_with(
        &mut self,
        cond: Value<'ctx>,
        then_: BlockId,
        else_: BlockId,
        weights: Option<BranchWeights>,
    ) {
        let cond = self.as_int_value(self.scalar(cond));
        let test = self
            .builder
            .build_int_compare(
                inkwell::IntPredicate::NE,
                cond,
                self.i32_type().const_zero(),
                "br.cond",
            )
            .expect("br_if condition");
        let inst = self
            .builder
            .build_conditional_branch(
                test,
                self.blocks[then_.0 as usize],
                self.blocks[else_.0 as usize],
            )
            .expect("br_if");
        if let Some(weights) = weights.filter(|_| self.metadata) {
            let md = self.branch_weights_md(weights);
            let _ = inst.set_metadata(md, self.prof_kind);
        }
    }

    pub(super) fn switch(
        &mut self,
        on: Value<'ctx>,
        ty: Scalar,
        cases: Vec<(i64, BlockId)>,
        default: BlockId,
    ) {
        let scrutinee = self.as_int_value(self.scalar(on));
        let ty = match ty {
            Scalar::I32 => self.i32_type(),
            Scalar::I64 => self.i64_type(),
            _ => panic!("switch scrutinee must be i32 or i64"),
        };
        let mut case_vals: Vec<(IntValue<'ctx>, BasicBlock<'ctx>)> = Vec::new();
        for (key, b) in cases {
            case_vals.push((ty.const_int(key as u64, true), self.blocks[b.0 as usize]));
        }
        self.builder
            .build_switch(scrutinee, self.blocks[default.0 as usize], &case_vals)
            .expect("switch");
    }

    pub(super) fn ret(&mut self, values: Vec<Value<'ctx>>) {
        match self.sig.ret {
            Ty::Void => {
                self.builder.build_return(None).expect("ret void");
            }
            Ty::Pair => {
                assert_eq!(values.len(), 2, "pair return expects two values");
                let a = self.as_int_value(self.scalar(values[0]));
                let b = self.as_int_value(self.scalar(values[1]));
                let undef = self.pair_type().get_undef();
                let pair = self
                    .builder
                    .build_insert_value(undef, a, 0, "pair.0")
                    .expect("ret pair insert 0");
                let pair = self
                    .builder
                    .build_insert_value(pair, b, 1, "pair.1")
                    .expect("ret pair insert 1");
                let value = match pair {
                    inkwell::values::AggregateValueEnum::StructValue(s) => {
                        BasicValueEnum::StructValue(s)
                    }
                    _ => panic!("ret pair: expected a struct"),
                };
                self.builder.build_return(Some(&value)).expect("ret pair");
            }
            Ty::Agg(id) => {
                assert_eq!(values.len(), 1, "aggregate return expects one value");
                let leaves = self.value_leaves(values[0]);
                let n = self.values.get(id).leaves.len();
                if n == 1 {
                    self.builder
                        .build_return(Some(&leaves[0]))
                        .expect("ret agg");
                } else {
                    let ty = self.agg_ret_type(id);
                    let mut agg = match ty {
                        BasicTypeEnum::StructType(s) => {
                            inkwell::values::AggregateValueEnum::StructValue(s.get_undef())
                        }
                        _ => panic!("expected an aggregate return type"),
                    };
                    for (i, leaf) in leaves.iter().enumerate() {
                        agg = self
                            .builder
                            .build_insert_value(agg, *leaf, i as u32, "agg.leaf")
                            .expect("ret agg insert");
                    }
                    let value = match agg {
                        inkwell::values::AggregateValueEnum::StructValue(s) => {
                            BasicValueEnum::StructValue(s)
                        }
                        _ => panic!("ret agg: expected a struct"),
                    };
                    self.builder.build_return(Some(&value)).expect("ret agg");
                }
            }
            _ => {
                assert_eq!(values.len(), 1, "scalar return expects one value");
                let v = self.scalar(values[0]);
                self.builder.build_return(Some(&v)).expect("ret");
            }
        }
    }

    pub(super) fn unreachable(&mut self) {
        self.builder.build_unreachable().expect("unreachable");
    }

    pub(super) fn finish(self) {
        self.alloca_builder
            .build_unconditional_branch(self.blocks[self.entry_block.0 as usize])
            .expect("entry branch");
        for i in 0..self.blocks.len() {
            if self.blocks[i].get_terminator().is_none() {
                self.builder.position_at_end(self.blocks[i]);
                self.builder.build_unreachable().expect("unreachable");
            }
        }
    }
}

fn int_predicate(op: crate::types::CmpOp, signed: bool) -> inkwell::IntPredicate {
    use crate::types::CmpOp;
    use inkwell::IntPredicate;
    match (op, signed) {
        (CmpOp::Eq, _) => IntPredicate::EQ,
        (CmpOp::Ne, _) => IntPredicate::NE,
        (CmpOp::Lt, true) => IntPredicate::SLT,
        (CmpOp::Le, true) => IntPredicate::SLE,
        (CmpOp::Gt, true) => IntPredicate::SGT,
        (CmpOp::Ge, true) => IntPredicate::SGE,
        (CmpOp::Lt | CmpOp::Ult, false) => IntPredicate::ULT,
        (CmpOp::Le | CmpOp::Ule, false) => IntPredicate::ULE,
        (CmpOp::Gt | CmpOp::Ugt, false) => IntPredicate::UGT,
        (CmpOp::Ge | CmpOp::Uge, false) => IntPredicate::UGE,
        (CmpOp::Ult | CmpOp::Ule | CmpOp::Ugt | CmpOp::Uge, true) => {
            unreachable!("unsigned comparison must not use signed predicates")
        }
    }
}
