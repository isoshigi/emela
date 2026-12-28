//! Array element lowering for the direct LLVM backend, driven by
//! `emela_lir::ArrayElementForm`.
//!
//! The shared form decides whether an array stores one-word elements or inline all-scalar
//! records/tuples (`value_size = 8 * slots`, `refs[0] = false`). The fixed C runtime uses the same
//! descriptor contract and its `em_array_*_agg` helpers for boxing reads and slow `set` paths. A
//! by-value destination (`Ty::Agg`) reads and writes the scalar leaves directly; a boxed
//! destination (a nested element whose type is boxed, or an excluded type) boxes or copies one
//! element at a time.

use emela_core::{Type, TypeId};
use emela_lir::{ArrayElementForm, ArrayElementLayout, Repr};
use inkwell::values::GlobalValue;

use crate::abi::{RuntimeFn as Rt, RuntimeGlobal as Rg};
use crate::layout::{self, DescKey};
use crate::types::{AggId, CmpOp, IntBinOp, Scalar};

use super::*;

impl<'ctx, 'm, 'v> Lowerer<'ctx, 'm, 'v> {
    /// The element form the LLVM lowering uses for `array_ty`.
    ///
    /// The shared form is the answer for the type. A nested aggregate can be copied as a flat
    /// sequence of slots only when the backend holds that aggregate by value as flattened
    /// leaves; a boxed record stores nested fields as references, so that case keeps one-word
    /// elements.
    pub(super) fn array_element_form(&self, array_ty: TypeId) -> ArrayElementForm {
        let form = ArrayElementForm::of_array(self.core(), array_ty);
        if let ArrayElementForm::Inline(layout) = &form
            && layout.nested
            && let Type::Array(elem) = self.core().ty(array_ty)
            && self.values.agg(*elem).is_none()
        {
            return ArrayElementForm::Word {
                refs: self.lir_repr(*elem) == Repr::Ref,
            };
        }
        form
    }

    /// The form of the array operand `arr` (a runtime operand rather than a destination).
    pub(super) fn array_element_form_of_operand(
        &self,
        f: &emela_lir::Function,
        o: &Operand,
    ) -> ArrayElementForm {
        self.array_element_form(Self::operand_ty(f, o))
    }

    /// The address of the array descriptor for a value of array type `dst_ty`.
    pub(super) fn array_desc_for(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        dst_ty: Option<TypeId>,
    ) -> Value<'ctx> {
        let Some(ty) = dst_ty else {
            let g = self.runtime_global(Rg::DescArrayVal);
            return Value::Local(cx.fb.data(g));
        };
        match self.array_element_form(ty) {
            ArrayElementForm::Word { refs } => {
                let g = if refs {
                    Rg::DescArrayRef
                } else {
                    Rg::DescArrayVal
                };
                let g = self.runtime_global(g);
                Value::Local(cx.fb.data(g))
            }
            ArrayElementForm::Inline(layout) => {
                let form = ArrayElementForm::Inline(layout);
                let (refs0, value_size) = emela_runtime_c::abi::array_descriptor_fields(&form);
                let desc = self.statics.desc(DescKey {
                    kind: emela_runtime_c::abi::EM_KIND_ARRAY,
                    nfields: 0,
                    tag: 0,
                    enum_id: -1,
                    name: "Array".to_owned(),
                    show: None,
                    refs: vec![refs0],
                    value_size,
                });
                Value::Local(cx.fb.data(desc))
            }
        }
    }

    /// The descriptor of the box of one inline element.
    pub(super) fn array_elem_desc(&mut self, layout: &ArrayElementLayout) -> GlobalValue<'ctx> {
        let meta = emela_runtime_c::abi::array_element_descriptor(&ArrayElementForm::Inline(
            layout.clone(),
        ))
        .expect("an inline array element has a box descriptor");
        self.statics.desc(DescKey {
            kind: meta.kind,
            nfields: meta.nfields,
            tag: meta.tag,
            enum_id: -1,
            name: meta.name,
            show: None,
            refs: meta.refs,
            value_size: meta.value_size,
        })
    }

    pub(super) fn array_elem_desc_value(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        layout: &ArrayElementLayout,
    ) -> Value<'ctx> {
        let d = self.array_elem_desc(layout);
        Value::Local(cx.fb.data(d))
    }

    /// Address of 0-based element `index` of `arr`: `arr + SLOT_OFFSET + SLOT_SIZE +
    /// index * stride_bytes` (slot 0 of the array holds its length).
    pub(super) fn array_elem_ptr(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        arr: Value<'ctx>,
        index: LocalId,
        stride_bytes: u32,
    ) -> LocalId {
        let stride = cx.fb.i64(stride_bytes as i64);
        let off = cx.fb.int_bin(
            IntBinOp::Mul,
            Scalar::I64,
            Value::Local(index),
            Value::Local(stride),
        );
        let base = cx
            .fb
            .i64((emela_runtime_c::abi::SLOT_OFFSET + emela_runtime_c::abi::SLOT_SIZE) as i64);
        let off = cx.fb.int_bin(
            IntBinOp::Add,
            Scalar::I64,
            Value::Local(off),
            Value::Local(base),
        );
        cx.fb.ptr_add(arr, Value::Local(off))
    }

    /// The payload bytes of a boxed reference (`obj + SLOT_OFFSET`).
    pub(super) fn box_payload(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, obj: LocalId) -> LocalId {
        let off = cx.fb.i64(emela_runtime_c::abi::SLOT_OFFSET as i64);
        cx.fb.ptr_add(Value::Local(obj), Value::Local(off))
    }

    /// Copies `words` 8-byte slots from `src + src_off` to `dst + dst_off`.
    pub(super) fn copy_words(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        src: LocalId,
        src_off: i64,
        dst: LocalId,
        dst_off: i64,
        words: usize,
    ) {
        for k in 0..words {
            let off = (k * 8) as i64;
            let w = cx.fb.load_with(
                Scalar::I64,
                Value::Local(src),
                src_off + off,
                LoadMeta::tagged(TbaaTag::HeapSlot),
            );
            cx.fb.store_with(
                Scalar::I64,
                Value::Local(dst),
                dst_off + off,
                Value::Local(w),
                StoreMeta::tagged(TbaaTag::HeapSlot),
            );
        }
    }

    /// Writes the scalar leaves of by-value aggregate `val` to `dst` as 8-byte words.
    /// `tag` names the destination storage (a heap array element or a stack byte slot).
    pub(super) fn store_agg_bytes(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        id: AggId,
        val: LocalId,
        dst: LocalId,
        tag: TbaaTag,
    ) {
        let leaves = self.values.get(id).leaves.clone();
        for (i, &s) in leaves.iter().enumerate() {
            let leaf = cx.fb.agg_get(s.ty(), Value::Local(val), i as u32);
            let w = self.leaf_to_word(cx, Value::Local(leaf), s);
            cx.fb.store_with(
                Scalar::I64,
                Value::Local(dst),
                (i * 8) as i64,
                Value::Local(w),
                StoreMeta::tagged(tag),
            );
        }
    }

    /// Materializes by-value aggregate `val` into a fresh stack slot and returns its address.
    pub(super) fn agg_to_bytes(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        id: AggId,
        val: LocalId,
    ) -> LocalId {
        let slots = self.values.get(id).slots();
        let slot = cx.fb.stack_slot((slots * 8) as u32, 8);
        self.store_agg_bytes(cx, id, val, slot, TbaaTag::Stack);
        slot
    }

    /// Reads a by-value aggregate of `id` from the 8-byte words at `ptr`.
    pub(super) fn load_bytes_agg(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        id: AggId,
        ptr: LocalId,
    ) -> LocalId {
        let leaves = self.values.get(id).leaves.clone();
        let mut out = Vec::with_capacity(leaves.len());
        for (i, &s) in leaves.iter().enumerate() {
            let w = cx.fb.load_with(
                Scalar::I64,
                Value::Local(ptr),
                (i * 8) as i64,
                LoadMeta::tagged(TbaaTag::HeapSlot),
            );
            out.push(Value::Local(self.word_to_leaf(cx, Value::Local(w), s)));
        }
        cx.fb.agg(id, out)
    }

    /// Writes the bytes of operand `o` (a by-value aggregate or a boxed element reference) to
    /// `dst` as the inline element layout's 8-byte slots.
    pub(super) fn store_operand_bytes(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        layout: &ArrayElementLayout,
        o: &Operand,
        dst: LocalId,
    ) {
        let ty = Self::operand_ty(cx.f, o);
        let val = self.operand_value(cx, o);
        if let Some(id) = self.values.agg(ty) {
            self.store_agg_bytes(cx, id, val, dst, TbaaTag::HeapSlot);
        } else {
            let payload = self.box_payload(cx, val);
            self.copy_words(cx, payload, 0, dst, 0, layout.slots());
        }
    }

    /// A pointer to the bytes of operand `o` for a runtime `_agg` call.
    pub(super) fn operand_bytes_pointer(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        o: &Operand,
    ) -> LocalId {
        let ty = Self::operand_ty(cx.f, o);
        let val = self.operand_value(cx, o);
        if let Some(id) = self.values.agg(ty) {
            self.agg_to_bytes(cx, id, val)
        } else {
            self.box_payload(cx, val)
        }
    }

    /// Allocates a box of an inline element copying the bytes at `bytes`.
    pub(super) fn box_bytes(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        layout: &ArrayElementLayout,
        bytes: LocalId,
    ) -> LocalId {
        let desc = self.array_elem_desc(layout);
        let desc_p = cx.fb.data(desc);
        self.ext_word(
            cx,
            Rt::BoxValue,
            vec![Value::Local(bytes), Value::Local(desc_p)],
        )
    }

    /// `ArrayGetOr` for an inline element.
    pub(super) fn array_get_or_inline(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        dst: VarId,
        layout: &ArrayElementLayout,
        args: &[Operand],
    ) {
        let arr = self.operand_value(cx, &args[0]);
        let idx = self.operand_value(cx, &args[1]);
        let dst_ty = cx.f.vars[dst].ty;
        if let Some(id) = self.values.agg(dst_ty) {
            let zero = cx.fb.i32(0);
            let neg = cx.fb.cmp(
                CmpOp::Lt,
                Scalar::I32,
                Value::Local(idx),
                Value::Local(zero),
            );
            let check_b = cx.fb.block();
            let in_b = cx.fb.block();
            let out_b = cx.fb.block();
            let end_b = cx.fb.block();
            cx.fb
                .br_if_weighted(Value::Local(neg), out_b, check_b, COLD_THEN);
            cx.fb.at(check_b);
            let len = cx.fb.load_with(
                Scalar::I64,
                Value::Local(arr),
                layout::slot_offset(0),
                LoadMeta::tagged(TbaaTag::HeapSlot),
            );
            let idx64 = cx.fb.convert(Scalar::I64, Value::Local(idx));
            let hi = cx.fb.cmp(
                CmpOp::Uge,
                Scalar::I64,
                Value::Local(idx64),
                Value::Local(len),
            );
            cx.fb
                .br_if_weighted(Value::Local(hi), out_b, in_b, COLD_THEN);
            cx.fb.at(in_b);
            let ptr = self.array_elem_ptr(cx, Value::Local(arr), idx64, layout.size as u32);
            let loaded = self.load_bytes_agg(cx, id, ptr);
            self.copy_to(cx, dst, Value::Local(loaded));
            cx.fb.br(end_b);
            cx.fb.at(out_b);
            let d = self.operand_for(cx, &args[2], dst_ty);
            self.copy_to(cx, dst, d);
            cx.fb.br(end_b);
            cx.fb.at(end_b);
        } else {
            // A boxed destination: let the runtime copy the element or the default bytes, then
            // box the copy.
            let slot = cx.fb.stack_slot(layout.size as u32, 8);
            let d_ptr = self.operand_bytes_pointer(cx, &args[2]);
            self.ext_void(
                cx,
                Rt::ArrayGetOrAgg,
                vec![
                    Value::Local(arr),
                    Value::Local(idx),
                    Value::Local(d_ptr),
                    Value::Local(slot),
                ],
            );
            let boxed = self.box_bytes(cx, layout, slot);
            self.copy_to(cx, dst, Value::Local(boxed));
        }
    }

    /// `ArrayLoadUnchecked` for an inline element.
    pub(super) fn array_load_unchecked_inline(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        dst: VarId,
        layout: &ArrayElementLayout,
        args: &[Operand],
    ) {
        let arr = self.operand_value(cx, &args[0]);
        let idx = self.operand_value(cx, &args[1]);
        let dst_ty = cx.f.vars[dst].ty;
        if let Some(id) = self.values.agg(dst_ty) {
            let idx64 = cx.fb.convert(Scalar::I64, Value::Local(idx));
            let ptr = self.array_elem_ptr(cx, Value::Local(arr), idx64, layout.size as u32);
            let loaded = self.load_bytes_agg(cx, id, ptr);
            self.copy_to(cx, dst, Value::Local(loaded));
        } else {
            let slot = cx.fb.stack_slot(layout.size as u32, 8);
            self.ext_void(
                cx,
                Rt::ArrayLoadUncheckedAgg,
                vec![Value::Local(arr), Value::Local(idx), Value::Local(slot)],
            );
            let boxed = self.box_bytes(cx, layout, slot);
            self.copy_to(cx, dst, Value::Local(boxed));
        }
    }

    /// The defect check and next-iteration step after an `ArrayMapRange` element has been
    /// stored. A defect from the closure shortens the array to the elements already written and
    /// releases it; otherwise `i` advances and the loop continues at `head`.
    pub(super) fn array_map_range_after_store(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        arr: LocalId,
        i: LocalId,
        head: BlockId,
        end_b: BlockId,
    ) {
        let g = self.global(cx, Rg::Defect);
        let def = cx.fb.load_with(
            Scalar::Ptr,
            Value::Local(g),
            0,
            LoadMeta::tagged(TbaaTag::MutableGlobal),
        );
        let null = cx.fb.null();
        let is_def = cx.fb.cmp(
            CmpOp::Ne,
            Scalar::Ptr,
            Value::Local(def),
            Value::Local(null),
        );
        let defect_b = cx.fb.block();
        let next_b = cx.fb.block();
        cx.fb
            .br_if_weighted(Value::Local(is_def), defect_b, next_b, COLD_THEN);
        cx.fb.at(defect_b);
        cx.fb.store_with(
            Scalar::I64,
            Value::Local(arr),
            layout::slot_offset(0),
            Value::Local(i),
            StoreMeta::tagged(TbaaTag::HeapSlot),
        );
        self.ext_void(cx, Rt::Drop, vec![Value::Local(arr)]);
        cx.fb.br(end_b);
        cx.fb.at(next_b);
        let one = cx.fb.i64(1);
        let next = cx.fb.int_bin(
            IntBinOp::Add,
            Scalar::I64,
            Value::Local(i),
            Value::Local(one),
        );
        cx.fb.assign(i, Value::Local(next));
        cx.fb.br(head);
    }
}
