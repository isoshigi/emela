//! Boxing, unboxing and leaf access for by-value aggregates during LIR → NIR lowering.
//!
//! A by-value aggregate is a flattened span of scalar SSA values inside NIR. Where the runtime
//! ABI needs one heap reference (a list head, an enum payload, a closure capture, `Any`, an array
//! element, a suspension frame, ...), [`Lowerer::box_agg`] allocates a box whose descriptor has
//! `value_size = 8 * leaves.len()` and `refs` all false, and writes one 8-byte word per leaf at
//! `SLOT_OFFSET + 8 * i` (a 32-bit scalar is zero-extended, a float or pointer bitcast, matching the C
//! backend's `em_box_value`). [`Lowerer::unbox_agg`] reads those words back.

use emela_core::TypeId;
use emela_lir::Operand;

use crate::nir::{AggId, DataId, Op, Scalar, Ty, Value};

use super::*;
use crate::nir::abi::RuntimeFn as Rt;

impl<'m> Lowerer<'m> {
    /// The descriptor of a box of aggregate `id`, with `value_size = 8 * slots`.
    fn box_desc(&mut self, id: AggId) -> DataId {
        let agg = self.values.get(id);
        let n = agg.slots();
        self.statics.desc(DescKey {
            kind: emela_runtime_c::abi::EM_KIND_FIELDS,
            nfields: n,
            tag: 0,
            enum_id: -1,
            name: agg.name.clone(),
            show: None,
            refs: vec![false; n],
            value_size: (n * 8) as u32,
        })
    }

    /// Converts one scalar leaf to the 8-byte word stored in a box slot.
    pub(super) fn leaf_to_word(&mut self, cx: &mut Cx<'_>, v: Value, s: Scalar) -> LocalId {
        match s {
            Scalar::I32 => cx.fb.convert(Scalar::I64, v),
            Scalar::F64 | Scalar::Ptr => cx.fb.bitcast(Scalar::I64, v),
            Scalar::I64 => cx.fb.copy(Ty::I64, v),
        }
    }

    /// Converts an 8-byte box slot word back to a scalar leaf.
    pub(super) fn word_to_leaf(&mut self, cx: &mut Cx<'_>, w: Value, s: Scalar) -> LocalId {
        match s {
            Scalar::I32 => cx.fb.convert(Scalar::I32, w),
            Scalar::F64 => cx.fb.bitcast(Scalar::F64, w),
            Scalar::Ptr => cx.fb.bitcast(Scalar::Ptr, w),
            Scalar::I64 => cx.fb.copy(Ty::I64, w),
        }
    }

    /// Allocates a box of aggregate `id` holding the leaves of `val` (an SSA value of
    /// `Ty::Agg(id)`), and returns the box pointer.
    pub(super) fn box_agg(&mut self, cx: &mut Cx<'_>, id: AggId, val: Value) -> LocalId {
        let agg = self.values.get(id);
        let n = agg.slots();
        let leaves = agg.leaves.clone();
        let desc = self.box_desc(id);
        let desc_p = cx.fb.data(desc);
        let count = cx.fb.i64(n as i64);
        let obj = self.ext_word(
            cx,
            Rt::Alloc,
            vec![Value::Local(desc_p), Value::Local(count)],
        );
        for (i, &s) in leaves.iter().enumerate() {
            let leaf = cx.fb.agg_get(s.ty(), val, i as u32);
            let w = self.leaf_to_word(cx, Value::Local(leaf), s);
            cx.fb.store(
                Scalar::I64,
                Value::Local(obj),
                layout::slot_offset(i as i64),
                Value::Local(w),
            );
        }
        obj
    }

    /// Reads a box of aggregate `id` into a fresh by-value aggregate SSA value.
    pub(super) fn unbox_agg(&mut self, cx: &mut Cx<'_>, id: AggId, boxed: Value) -> LocalId {
        let agg = self.values.get(id);
        let leaves = agg.leaves.clone();
        let n = leaves.len();
        let mut out = Vec::with_capacity(n);
        for (i, &s) in leaves.iter().enumerate() {
            let w = cx
                .fb
                .load(Scalar::I64, boxed, layout::slot_offset(i as i64));
            out.push(Value::Local(self.word_to_leaf(cx, Value::Local(w), s)));
        }
        cx.fb.agg(id, out)
    }

    /// Same as [`Self::unbox_agg`], on a bare `FunctionBuilder` (resume dispatch).
    pub(super) fn unbox_agg_fb(
        &mut self,
        fb: &mut FunctionBuilder,
        id: AggId,
        boxed: Value,
    ) -> LocalId {
        let agg = self.values.get(id);
        let leaves = agg.leaves.clone();
        let n = leaves.len();
        let mut out = Vec::with_capacity(n);
        for (i, &s) in leaves.iter().enumerate() {
            let w = fb.load(Scalar::I64, boxed, layout::slot_offset(i as i64));
            let leaf = match s {
                Scalar::I32 => fb.convert(Scalar::I32, Value::Local(w)),
                Scalar::F64 => fb.bitcast(Scalar::F64, Value::Local(w)),
                Scalar::Ptr => fb.bitcast(Scalar::Ptr, Value::Local(w)),
                Scalar::I64 => fb.copy(Ty::I64, Value::Local(w)),
            };
            out.push(Value::Local(leaf));
        }
        fb.agg(id, out)
    }

    /// The scalar leaf values of an operand: its leaves if held by value, otherwise the single
    /// reference/scalar operand.
    pub(super) fn leaf_values(&mut self, cx: &mut Cx<'_>, o: &Operand) -> Vec<Value> {
        let f = cx.f;
        if let Operand::Var(v) = o
            && let Some(id) = self.values.agg(f.vars[*v].ty)
        {
            let leaves = self.values.get(id).leaves.clone();
            let base = Value::Local(cx.v(*v));
            return (0..leaves.len())
                .map(|i| Value::Local(cx.fb.agg_get(leaves[i].ty(), base, i as u32)))
                .collect();
        }
        vec![self.operand(cx, o)]
    }

    /// Builds a by-value aggregate in `dst` from the leaves of `elems`.
    /// Returns `false` if `dst` is not held by value.
    pub(super) fn build_agg(&mut self, cx: &mut Cx<'_>, dst: VarId, elems: &[Operand]) -> bool {
        if self.values.agg(cx.f.vars[dst].ty).is_none() {
            return false;
        }
        let mut leaves = Vec::new();
        for o in elems {
            leaves.extend(self.leaf_values(cx, o));
        }
        let _ = cx.cell.take();
        cx.fb.op(vec![cx.v(dst)], Op::Agg(leaves));
        true
    }

    /// Extracts the leaves of field `index` of `base` into `dst`, where `dst` is held by value.
    pub(super) fn field_agg(
        &mut self,
        cx: &mut Cx<'_>,
        dst: VarId,
        base: VarId,
        index: usize,
    ) -> bool {
        let Some(id) = self.values.agg(cx.f.vars[dst].ty) else {
            return false;
        };
        let mut leaves = Vec::new();
        if let Some(bid) = self.values.agg(cx.f.vars[base].ty) {
            let span = self.values.get(bid).field(index);
            let bl = self.values.get(bid).leaves.clone();
            let base_v = Value::Local(cx.v(base));
            for i in span.start..span.start + span.len {
                leaves.push(Value::Local(cx.fb.agg_get(bl[i].ty(), base_v, i as u32)));
            }
            cx.fb.op(vec![cx.v(dst)], Op::Agg(leaves));
        } else {
            // A field of a boxed enum or tuple is a box of the value (E1 step 5): `index` is
            // the slot in the base object, not a field of `dst`'s layout.
            let p = Value::Local(cx.v(base));
            let boxed = cx
                .fb
                .load(Scalar::Ptr, p, layout::slot_offset(index as i64));
            let unboxed = self.unbox_agg(cx, id, Value::Local(boxed));
            cx.fb.op(vec![cx.v(dst)], Op::Copy(Value::Local(unboxed)));
        }
        true
    }

    /// Converts `val` (a scalar or aggregate SSA value) to what a position of Core type
    /// `param_ty` expects: the aggregate itself when `param_ty` is held by value, a box when
    /// `param_ty` is boxed and `val` is an aggregate.
    pub(super) fn operand_for(&mut self, cx: &mut Cx<'_>, o: &Operand, param_ty: TypeId) -> Value {
        let want = self.nir_ty(param_ty);
        self.operand_for_ty(cx, o, want)
    }

    /// Same as [`Self::operand_for`], with the desired NIR type directly.
    pub(super) fn operand_for_ty(&mut self, cx: &mut Cx<'_>, o: &Operand, want: Ty) -> Value {
        let val = self.operand(cx, o);
        match (want, val) {
            (Ty::Agg(_), _) => val,
            (Ty::Ptr, Value::Local(l)) => match cx.fb.func.local_ty(l) {
                Some(Ty::Agg(id)) => Value::Local(self.box_agg(cx, id, Value::Local(l))),
                _ => val,
            },
            _ => val,
        }
    }

    /// Assigns `value` to `dst` (if any), boxing or unboxing as needed.
    pub(super) fn assign(&mut self, cx: &mut Cx<'_>, dst: Option<VarId>, value: Value) {
        if let Some(d) = dst {
            self.copy_to(cx, d, value);
        }
    }

    /// Copies a value into LIR variable `dst`, boxed or unboxed as needed.
    pub(super) fn copy_to(&mut self, cx: &mut Cx<'_>, dst: VarId, val: Value) {
        let want = self.nir_ty(cx.f.vars[dst].ty);
        let val = match (want, val) {
            (Ty::Agg(id), Value::Local(l)) if cx.fb.func.local_ty(l) != Some(Ty::Agg(id)) => {
                Value::Local(self.unbox_agg(cx, id, val))
            }
            (Ty::Ptr, Value::Local(l)) => match cx.fb.func.local_ty(l) {
                Some(Ty::Agg(id)) => Value::Local(self.box_agg(cx, id, val)),
                _ => val,
            },
            _ => val,
        };
        cx.fb.op(vec![cx.v(dst)], Op::Copy(val));
    }
}
