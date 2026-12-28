//! Lowering of LIR `Value` (including `Prim`, `Builtin`, `Fiber` and `Runtime`).

use crate::nir::{
    CmpOp, Const as NirConst, DataId, F64BinOp, IntBinOp, Op, Scalar, Sig, Ty, UnOp, Value,
};
use emela_core::{FiberOp, KernelOp, Type, TypeId};
use emela_lir::{Callee, Const, PrimOp, PrimTy, RuntimeOp, Value as LirValue, enum_repr};

use super::*;
use emela_runtime_c::abi;

impl<'m> Lowerer<'m> {
    pub(super) fn value(&mut self, cx: &mut Cx<'_>, dst: Option<VarId>, value: &LirValue) {
        let f = cx.f;
        match value {
            LirValue::Const(c) => match c {
                Const::Int(n) => self.assign(cx, dst, Value::Const(NirConst::I32(*n))),
                Const::Int64(n) => self.assign(cx, dst, Value::Const(NirConst::I64(*n))),
                Const::Float(x) => {
                    self.assign(cx, dst, Value::Const(NirConst::F64Bits(x.to_bits())))
                }
                Const::Bool(b) => self.assign(cx, dst, Value::Const(NirConst::I32(i32::from(*b)))),
                Const::String(s) => {
                    let d = self.statics.literal(s.as_bytes());
                    let p = cx.fb.data(d);
                    self.assign(cx, dst, Value::Local(p));
                }
                Const::Unit => {
                    if let Some(d) = dst
                        && let Some(id) = self.values.agg(f.vars[d].ty)
                    {
                        let z = cx.fb.ins(Ty::Agg(id), Op::AggZero(id));
                        cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(z)));
                    }
                }
            },
            LirValue::Prim { op, ty, args } => {
                let v = self.prim(cx, *op, *ty, args);
                if let Some(v) = v {
                    self.assign(cx, dst, Value::Local(v));
                }
            }
            LirValue::Call { callee, args, .. } => self.lower_call(cx, dst, callee, args),
            LirValue::Builtin { op, args } => self.builtin(cx, dst, *op, args),
            LirValue::Make { ctor, args } => {
                if enum_repr(self.core(), ctor.enum_id) == Repr::I32 {
                    self.assign(cx, dst, Value::Const(NirConst::I32(ctor.variant as i32)));
                    return;
                }
                if let Some(d) = dst
                    && self.build_agg(cx, d, args)
                {
                    return;
                }
                let def = &self.core().enums[ctor.enum_id];
                let key = DescKey {
                    kind: abi::EM_KIND_FIELDS,
                    nfields: args.len(),
                    tag: ctor.variant as u32,
                    enum_id: if def.error {
                        ix(ctor.enum_id) as i32
                    } else {
                        -1
                    },
                    name: def.variants[ctor.variant].name.clone(),
                    show: if def.error {
                        self.error_shows.get(&ctor.enum_id).copied()
                    } else {
                        None
                    },
                    refs: Self::refs_of(f, args),
                    value_size: 0,
                };
                let desc = self.statics.desc(key);
                if args.is_empty() {
                    let obj = self.statics.nullary(desc);
                    let p = cx.fb.data(obj);
                    self.assign(cx, dst, Value::Local(p));
                } else {
                    self.alloc(cx, dst, desc, None, args);
                }
            }
            LirValue::Field { base, index, .. } | LirValue::TupleGet { base, index } => {
                let Some(d) = dst else { return };
                if self.field_agg(cx, d, *base, *index) {
                    return;
                }
                let repr = f.vars[d].repr;
                let base_agg = self.values.agg(f.vars[*base].ty);
                let p = Value::Local(cx.v(*base));
                if let Some(bid) = base_agg {
                    // `base` is held by value but `dst` is boxed: read the field's first leaf
                    // and box it where a reference is needed.
                    let bid_span = self.values.get(bid).field(*index);
                    let bl = self.values.get(bid).leaves.clone();
                    let leaf = cx
                        .fb
                        .agg_get(bl[bid_span.start].ty(), p, bid_span.start as u32);
                    if repr == Repr::Ref {
                        self.internal(format!("boxed field of a value in {}", f.name));
                    }
                    cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(leaf)));
                    return;
                }
                // Every heap aggregate has `slots[index]`.
                let v = self.load(cx, repr, p, layout::slot_offset(*index as i64));
                cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(v)));
            }
            LirValue::Tag(v) => {
                if self.values.agg(f.vars[*v].ty).is_some() {
                    // A record has one constructor.
                    self.assign(cx, dst, Value::Const(NirConst::I32(0)));
                } else if f.vars[*v].repr == Repr::Ref {
                    let t = self.ext_word(cx, "em_nrt_tag", vec![Value::Local(cx.v(*v))]);
                    self.assign(cx, dst, Value::Local(t));
                } else {
                    self.assign(cx, dst, Value::Local(cx.v(*v)));
                }
            }
            LirValue::Tuple(elems) => {
                if let Some(d) = dst
                    && self.build_agg(cx, d, elems)
                {
                    return;
                }
                let desc = self.statics.desc(DescKey {
                    kind: abi::EM_KIND_FIELDS,
                    nfields: elems.len(),
                    tag: 0,
                    enum_id: -1,
                    name: "tuple".into(),
                    show: None,
                    refs: Self::refs_of(f, elems),
                    value_size: 0,
                });
                self.alloc(cx, dst, desc, None, elems);
            }
            LirValue::List { elems, tail } => {
                let Some(d) = dst else {
                    self.internal(format!("list without a destination in {}", f.name));
                    return;
                };
                let tail_val = match tail {
                    Some(t) => self.operand(cx, t),
                    None => Value::Null,
                };
                let tail_local = cx.fb.copy(Ty::Ptr, tail_val);
                cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(tail_local)));
                for e in elems.iter().rev() {
                    let w = self.word(cx, e);
                    let ref_flag = cx.fb.i32(i32::from(Self::operand_repr(f, e) == Repr::Ref));
                    let cur = Value::Local(cx.v(d));
                    let new = match cx.cell.take() {
                        Some(cell) => {
                            let p = Value::Local(cx.v(cell));
                            self.ext_word(
                                cx,
                                "em_nrt_cons_in",
                                vec![p, Value::Local(w), Value::Local(ref_flag), cur],
                            )
                        }
                        None => self.ext_word(
                            cx,
                            "em_nrt_cons",
                            vec![Value::Local(w), Value::Local(ref_flag), cur],
                        ),
                    };
                    cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(new)));
                }
            }
            LirValue::ListIsEmpty(v) => {
                let null = cx.fb.null();
                let c = cx.fb.cmp(
                    CmpOp::Eq,
                    Scalar::Ptr,
                    Value::Local(cx.v(*v)),
                    Value::Local(null),
                );
                self.assign(cx, dst, Value::Local(c));
            }
            LirValue::ListHead(v) => {
                if let Some(d) = dst {
                    let p = Value::Local(cx.v(*v));
                    if let Some(id) = self.values.agg(f.vars[d].ty) {
                        let boxed = cx
                            .fb
                            .load(crate::nir::Scalar::Ptr, p, layout::slot_offset(0));
                        let l = self.unbox_agg(cx, id, Value::Local(boxed));
                        cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(l)));
                    } else {
                        let r = f.vars[d].repr;
                        let l = self.load(cx, r, p, layout::slot_offset(0));
                        cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(l)));
                    }
                }
            }
            LirValue::ListTail(v) => {
                if let Some(d) = dst {
                    let p = Value::Local(cx.v(*v));
                    let l = cx.fb.load(Scalar::Ptr, p, layout::slot_offset(1));
                    cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(l)));
                }
            }
            LirValue::FnRef(_) | LirValue::Closure(_) => {
                self.internal(format!("unconverted closure in {}", f.name));
            }
            LirValue::MakeClosure { function, captures } => {
                let fid = self.funcs[ix(*function)];
                if captures.is_empty() {
                    let name =
                        crate::nir::names::display_name(&self.lir().functions[*function].name)
                            .to_owned();
                    let d = self.statics.static_closure(fid, &name);
                    let p = cx.fb.data(d);
                    self.assign(cx, dst, Value::Local(p));
                    return;
                }
                let mut refs = vec![false];
                let args: Vec<Operand> = captures.iter().map(|&c| Operand::Var(c)).collect();
                refs.extend(Self::refs_of(f, &args));
                let name = crate::nir::names::display_name(&self.lir().functions[*function].name)
                    .to_owned();
                let desc = self.statics.desc(DescKey {
                    kind: abi::EM_KIND_FIELDS,
                    nfields: args.len() + 1,
                    tag: 0,
                    enum_id: -1,
                    name,
                    show: None,
                    refs,
                    value_size: 0,
                });
                let fn_p = cx.fb.func(fid);
                let fn_word = cx.fb.bitcast(Scalar::I64, Value::Local(fn_p));
                self.alloc(cx, dst, desc, Some(Value::Local(fn_word)), &args);
            }
            LirValue::EnvGet { env, index } => {
                if let Some(d) = dst {
                    let p = Value::Local(cx.v(*env));
                    if let Some(id) = self.values.agg(f.vars[d].ty) {
                        let boxed = cx.fb.load(
                            crate::nir::Scalar::Ptr,
                            p,
                            layout::slot_offset(*index as i64 + 1),
                        );
                        let l = self.unbox_agg(cx, id, Value::Local(boxed));
                        cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(l)));
                    } else {
                        let repr = f.vars[d].repr;
                        let l = self.load(cx, repr, p, layout::slot_offset(*index as i64 + 1));
                        cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(l)));
                    }
                }
            }
            LirValue::EvLookup { ev, effect } => {
                let e = cx.fb.i32(ix(*effect) as i32);
                let h = self.ext_word(
                    cx,
                    "em_ev_lookup",
                    vec![Value::Local(cx.v(*ev)), Value::Local(e)],
                );
                self.assign(cx, dst, Value::Local(h));
            }
            LirValue::EvExtend { base, bindings } => {
                let Some(d) = dst else {
                    self.internal(format!("evidence without a destination in {}", f.name));
                    return;
                };
                if base.is_none() && bindings.is_empty() {
                    let null = cx.fb.null();
                    cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(null)));
                    return;
                }
                let base_v = base.map_or(Value::Null, |v| Value::Local(cx.v(v)));
                let n = cx.fb.i64(bindings.len() as i64);
                let ev = self.ext_word(cx, "em_ev_new", vec![base_v, Value::Local(n)]);
                cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(ev)));
                for (i, (effect, h)) in bindings.iter().enumerate() {
                    let eff = cx.fb.i32(ix(*effect) as i32);
                    let idx = cx.fb.i64(i as i64);
                    self.ext_void(
                        cx,
                        "em_nrt_ev_set",
                        vec![
                            Value::Local(ev),
                            Value::Local(n),
                            Value::Local(idx),
                            Value::Local(eff),
                            Value::Local(cx.v(*h)),
                        ],
                    );
                }
            }
            LirValue::Handler {
                name,
                effect: _,
                ops,
            } => {
                let mut refs = vec![false];
                refs.extend(std::iter::repeat_n(true, ops.len()));
                let desc = self.statics.desc(DescKey {
                    kind: abi::EM_KIND_FIELDS,
                    nfields: refs.len(),
                    tag: 0,
                    enum_id: -1,
                    name: name.clone(),
                    show: None,
                    refs,
                    value_size: 0,
                });
                let zero = cx.fb.i64(0);
                let args: Vec<Operand> = ops.iter().map(|&o| Operand::Var(o)).collect();
                self.alloc(cx, dst, desc, Some(Value::Local(zero)), &args);
            }
            LirValue::Fiber { op, args, .. } => self.fiber(cx, dst, *op, args),
            LirValue::IsError { error, enum_id } => {
                let id = cx.fb.i32(ix(*enum_id) as i32);
                let r = self.ext_word(
                    cx,
                    "em_nrt_is_error",
                    vec![Value::Local(cx.v(*error)), Value::Local(id)],
                );
                if let Some(d) = dst {
                    cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(r)));
                }
            }
            LirValue::AsError { error, .. } => {
                if let Some(d) = dst {
                    cx.fb
                        .op(vec![cx.v(d)], Op::Copy(Value::Local(cx.v(*error))));
                }
            }
            LirValue::Runtime { op, args } => {
                let a: Vec<Value> = args.iter().map(|o| self.operand(cx, o)).collect();
                let name = match op {
                    RuntimeOp::ShowString => "em_show_string",
                    RuntimeOp::Concat => {
                        // The parts are an array of `em_ref`, allocated on the stack via a data
                        // object? `em_string_concat` takes a pointer to an array of `em_ref`;
                        // allocate a temporary heap block of `n` words and drop it after the call.
                        let n = a.len();
                        let desc = self.statics.desc(DescKey {
                            kind: abi::EM_KIND_FIELDS,
                            nfields: n,
                            tag: 0,
                            enum_id: -1,
                            name: "concat".into(),
                            show: None,
                            refs: vec![false; n],
                            value_size: 0,
                        });
                        let desc_p = cx.fb.data(desc);
                        let count = cx.fb.i64(n as i64);
                        let parts = self.ext_word(
                            cx,
                            "em_nrt_alloc",
                            vec![Value::Local(desc_p), Value::Local(count)],
                        );
                        for (i, p) in a.iter().enumerate() {
                            let w = cx.fb.bitcast(Scalar::I64, *p);
                            cx.fb.store(
                                Scalar::I64,
                                Value::Local(parts),
                                layout::slot_offset(i as i64),
                                Value::Local(w),
                            );
                        }
                        // `em_string_concat` takes a plain `const em_ref *` array (no em_hdr),
                        // so pass the address of the block's first slot.
                        let sixteen = cx.fb.i64(abi::SLOT_OFFSET as i64);
                        let parts_ptr = cx.fb.ptr_add(Value::Local(parts), Value::Local(sixteen));
                        let cnt = cx.fb.i64(n as i64);
                        let r = self.ext_word(
                            cx,
                            "em_string_concat",
                            vec![Value::Local(parts_ptr), Value::Local(cnt)],
                        );
                        self.ext_void(cx, "em_nrt_drop_block", vec![Value::Local(parts)]);
                        if let Some(d) = dst {
                            cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(r)));
                        }
                        return;
                    }
                    RuntimeOp::DebugPrint => {
                        self.ext_void(cx, "em_debug_print", a);
                        return;
                    }
                    RuntimeOp::Defect => {
                        self.ext_void(cx, "em_raise", a);
                        return;
                    }
                    RuntimeOp::DefectAt => {
                        self.ext_void(cx, "em_raise_at", a);
                        return;
                    }
                    RuntimeOp::DefectTake => "em_defect_take",
                    RuntimeOp::DefectResume => {
                        self.ext_void(cx, "em_defect_resume", a);
                        return;
                    }
                    RuntimeOp::Hold => {
                        self.ext_void(cx, "em_hold", a);
                        return;
                    }
                    RuntimeOp::Unhold => {
                        self.ext_void(cx, "em_unhold", a);
                        return;
                    }
                    RuntimeOp::Released => {
                        self.ext_void(cx, "em_released", a);
                        return;
                    }
                    RuntimeOp::ReleaseFailed => {
                        self.ext_void(cx, "em_release_failed", a);
                        return;
                    }
                    RuntimeOp::ReleaseRaised => {
                        self.ext_void(cx, "em_release_raised", a);
                        return;
                    }
                    RuntimeOp::Release => unreachable!("releases end before the Heap IR"),
                    RuntimeOp::Point => {
                        self.ext_void(cx, "em_point", a);
                        return;
                    }
                    RuntimeOp::ArrayOwn => "em_nrt_array_own",
                    RuntimeOp::ArrayNew => {
                        let cnt = self.ext_word(cx, "em_nrt_range_size", a[..2].to_vec());
                        let desc = self.array_desc_for(cx, dst.map(|d| f.vars[d].ty));
                        let r = self.ext_word(cx, "em_array_new", vec![Value::Local(cnt), desc]);
                        if let Some(d) = dst {
                            cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(r)));
                        }
                        return;
                    }
                };
                let r = self.ext_word(cx, name, a);
                if let Some(d) = dst {
                    cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(r)));
                }
            }
            LirValue::Coerce(v) => {
                let Some(d) = dst else { return };
                if let Some(id) = self.values.agg(f.vars[d].ty) {
                    let val = self.operand(cx, &Operand::Var(*v));
                    let out = if let Value::Local(l) = val
                        && cx.fb.func.local_ty(l) == Some(Ty::Agg(id))
                    {
                        l
                    } else {
                        // An `Any` box holds a box of the value in slot 0.
                        let p = match val {
                            Value::Local(l) => cx.fb.load(
                                crate::nir::Scalar::Ptr,
                                Value::Local(l),
                                layout::slot_offset(0),
                            ),
                            _ => {
                                let l = cx.fb.copy(Ty::Ptr, val);
                                cx.fb.load(
                                    crate::nir::Scalar::Ptr,
                                    Value::Local(l),
                                    layout::slot_offset(0),
                                )
                            }
                        };
                        self.unbox_agg(cx, id, Value::Local(p))
                    };
                    cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(out)));
                    return;
                }
                let from = f.vars[*v].repr;
                let to = f.vars[d].repr;
                if from == to {
                    cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(cx.v(*v))));
                    return;
                }
                match (from, to) {
                    (Repr::Ref, _) | (_, Repr::Ref) => {
                        // An `Any` box: slot 0 holds the word of the value (an `em_word`).
                        if to == Repr::Ref {
                            let w = self.word(cx, &Operand::Var(*v));
                            let r = self.ext_word(cx, "em_box", vec![Value::Local(w)]);
                            cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(r)));
                        } else {
                            let p = Value::Local(cx.v(*v));
                            let l = cx
                                .fb
                                .load(layout::word_scalar(to), p, layout::slot_offset(0));
                            let l = if to == Repr::Ref {
                                cx.fb.bitcast(Scalar::Ptr, Value::Local(l))
                            } else {
                                l
                            };
                            cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(l)));
                        }
                    }
                    (Repr::I32 | Repr::I64 | Repr::F64, Repr::I32 | Repr::I64 | Repr::F64) => {
                        let l = self.word(cx, &Operand::Var(*v));
                        let out = super::entry::word_to_repr(&mut cx.fb, to, Value::Local(l));
                        cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(out)));
                    }
                    _ => self.internal(format!("a conversion from a value in {}", f.name)),
                }
            }
        }
    }

    /// The runtime's conversion of an `em_word` into the destination's representation (used by
    /// `Coerce` between `Any` and a scalar): `word` is a pointer to an 8-byte word.
    fn prim(
        &mut self,
        cx: &mut Cx<'_>,
        op: PrimOp,
        ty: PrimTy,
        args: &[Operand],
    ) -> Option<LocalId> {
        let mut a: Vec<LocalId> = args.iter().map(|o| self.operand_value(cx, o)).collect();
        let scalar = match ty {
            PrimTy::I32 | PrimTy::Pos | PrimTy::U8 | PrimTy::U32 => Scalar::I32,
            PrimTy::I64 | PrimTy::U64 => Scalar::I64,
            PrimTy::F64 | PrimTy::String => Scalar::F64,
        };
        let signed = matches!(
            ty,
            PrimTy::I32 | PrimTy::Pos | PrimTy::I64 | PrimTy::F64 | PrimTy::String
        );
        let bin = match op {
            PrimOp::Add => Some(IntBinOp::Add),
            PrimOp::Sub => Some(IntBinOp::Sub),
            PrimOp::Mul => Some(IntBinOp::Mul),
            _ => None,
        };
        if ty == PrimTy::String {
            match op {
                PrimOp::Eq => {
                    return Some(self.ext_word(
                        cx,
                        "em_str_eq",
                        vec![Value::Local(a[0]), Value::Local(a[1])],
                    ));
                }
                PrimOp::Ne => {
                    let eq = self.ext_word(
                        cx,
                        "em_str_eq",
                        vec![Value::Local(a[0]), Value::Local(a[1])],
                    );
                    let zero = cx.fb.i32(0);
                    return Some(cx.fb.cmp(
                        CmpOp::Eq,
                        Scalar::I32,
                        Value::Local(eq),
                        Value::Local(zero),
                    ));
                }
                _ => {
                    let cmp = self.ext_word(
                        cx,
                        "em_str_cmp",
                        vec![Value::Local(a[0]), Value::Local(a[1])],
                    );
                    let zero = cx.fb.i32(0);
                    return Some(cx.fb.cmp(
                        cmp_op(op, true),
                        Scalar::I32,
                        Value::Local(cmp),
                        Value::Local(zero),
                    ));
                }
            }
        }
        if ty == PrimTy::F64 {
            return match op {
                PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div => {
                    let fop = match op {
                        PrimOp::Add => F64BinOp::Add,
                        PrimOp::Sub => F64BinOp::Sub,
                        PrimOp::Mul => F64BinOp::Mul,
                        _ => F64BinOp::Div,
                    };
                    Some(cx.fb.f64_bin(fop, Value::Local(a[0]), Value::Local(a[1])))
                }
                PrimOp::Rem => {
                    Some(self.ext_word(cx, "em_fmod", vec![Value::Local(a[0]), Value::Local(a[1])]))
                }
                PrimOp::Neg => Some(cx.fb.un(UnOp::Neg, Scalar::F64, Value::Local(a[0]))),
                PrimOp::Not => Some(cx.fb.un(UnOp::LogNot, Scalar::F64, Value::Local(a[0]))),
                _ => Some(cx.fb.cmp(
                    cmp_op(op, true),
                    Scalar::F64,
                    Value::Local(a[0]),
                    Value::Local(a[1]),
                )),
            };
        }
        if matches!(ty, PrimTy::I32 | PrimTy::I64) && matches!(op, PrimOp::Div | PrimOp::Rem) {
            let name = match (ty, op) {
                (PrimTy::I32, PrimOp::Div) => "em_nrt_idiv",
                (PrimTy::I32, PrimOp::Rem) => "em_nrt_irem",
                (PrimTy::I64, PrimOp::Div) => "em_nrt_ldiv",
                _ => "em_nrt_lrem",
            };
            return Some(self.ext_word(cx, name, vec![Value::Local(a[0]), Value::Local(a[1])]));
        }
        for x in &mut a {
            *x = self.scalar_arg(cx, *x, scalar);
        }
        if let Some(bop) = bin {
            let r = cx
                .fb
                .int_bin(bop, scalar, Value::Local(a[0]), Value::Local(a[1]));
            return Some(if ty == PrimTy::U8 {
                let mask = cx.fb.i32(0xFF);
                cx.fb.int_bin(
                    IntBinOp::BitAnd,
                    Scalar::I32,
                    Value::Local(r),
                    Value::Local(mask),
                )
            } else {
                r
            });
        }
        match op {
            PrimOp::Div => Some(cx.fb.int_bin(
                IntBinOp::UDiv,
                scalar,
                Value::Local(a[0]),
                Value::Local(a[1]),
            )),
            PrimOp::Rem => Some(cx.fb.int_bin(
                IntBinOp::URem,
                scalar,
                Value::Local(a[0]),
                Value::Local(a[1]),
            )),
            PrimOp::Neg => {
                let r = cx.fb.un(UnOp::Neg, scalar, Value::Local(a[0]));
                Some(if ty == PrimTy::U8 {
                    let mask = cx.fb.i32(0xFF);
                    cx.fb.int_bin(
                        IntBinOp::BitAnd,
                        Scalar::I32,
                        Value::Local(r),
                        Value::Local(mask),
                    )
                } else {
                    r
                })
            }
            PrimOp::Not => Some(cx.fb.un(UnOp::LogNot, scalar, Value::Local(a[0]))),
            _ => Some(cx.fb.cmp(
                cmp_op(op, signed),
                scalar,
                Value::Local(a[0]),
                Value::Local(a[1]),
            )),
        }
    }

    pub(super) fn alloc(
        &mut self,
        cx: &mut Cx<'_>,
        dst: Option<VarId>,
        desc: DataId,
        first: Option<Value>,
        args: &[Operand],
    ) {
        let Some(d) = dst else {
            self.internal(format!("allocation without a destination in {}", cx.f.name));
            return;
        };
        let desc_p = cx.fb.data(desc);
        let n = cx
            .fb
            .i64((args.len() + usize::from(first.is_some())) as i64);
        let obj = match cx.cell.take() {
            Some(cell) => self.ext_word(
                cx,
                "em_nrt_alloc_in",
                vec![
                    Value::Local(cx.v(cell)),
                    Value::Local(desc_p),
                    Value::Local(n),
                ],
            ),
            None => self.ext_word(
                cx,
                "em_nrt_alloc",
                vec![Value::Local(desc_p), Value::Local(n)],
            ),
        };
        cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(obj)));
        let mut slot = 0;
        if let Some(first) = first {
            cx.fb.store(
                Scalar::I64,
                Value::Local(obj),
                layout::slot_offset(0),
                first,
            );
            slot = 1;
        }
        for a in args {
            let w = self.word(cx, a);
            cx.fb.store(
                Scalar::I64,
                Value::Local(obj),
                layout::slot_offset(slot as i64),
                Value::Local(w),
            );
            slot += 1;
        }
    }

    pub(super) fn refs_of(f: &LirFunction, args: &[Operand]) -> Vec<bool> {
        args.iter()
            .map(|a| Self::operand_repr(f, a) == Repr::Ref)
            .collect()
    }

    /// The extern address of the descriptor of an array of `em_word` elements.
    pub(super) fn array_desc_for(&mut self, cx: &mut Cx<'_>, dst_ty: Option<TypeId>) -> Value {
        let refs = dst_ty.is_some_and(|t| match self.core().ty(t) {
            Type::Array(elem) => self.lir_repr(*elem) == Repr::Ref,
            _ => false,
        });
        Value::Local(self.array_desc(cx, refs))
    }

    pub(super) fn lir_repr(&self, ty: TypeId) -> Repr {
        emela_lir::repr_of(self.core(), ty)
    }

    fn lower_call(
        &mut self,
        cx: &mut Cx<'_>,
        dst: Option<VarId>,
        callee: &Callee,
        args: &[Operand],
    ) {
        let f = cx.f;
        match callee {
            Callee::Direct(g) => {
                let fid = self.funcs[ix(*g)];
                let callee_f = &self.lir().functions[*g];
                let param_tys: Vec<TypeId> = callee_f
                    .params
                    .iter()
                    .map(|&p| callee_f.vars[p].ty)
                    .collect();
                let a: Vec<Value> = args
                    .iter()
                    .zip(&param_tys)
                    .map(|(o, &t)| self.operand_for(cx, o, t))
                    .collect();
                let sig = self.lir_sig(callee_f);
                let rets = sig.ret_count();
                let d: Vec<LocalId> = (0..rets).map(|_| cx.fb.local(sig.ret)).collect();
                self.call(cx, d.clone(), crate::nir::Callee::Direct(fid), sig, a);
                if let (Some(dst), Some(&l)) = (dst, d.first()) {
                    self.copy_to(cx, dst, Value::Local(l));
                }
            }
            Callee::Indirect(c) => {
                let Type::Fn(fty) = self.core().ty(f.vars[*c].ty) else {
                    self.internal(format!(
                        "calling a value that is not a function in {}",
                        f.name
                    ));
                    return;
                };
                // The lifted closure's NIR signature follows its LIR parameter types, which are
                // the types of the call's operands (a Core `Unit` parameter can be a LIR word or
                // reference), so derive the signature from `args` as the direct call does.
                let sig = Sig::new(
                    std::iter::once(Ty::Ptr)
                        .chain(args.iter().map(|o| self.nir_ty(Self::operand_ty(f, o)))),
                    self.nir_ty(fty.ret),
                );
                let a: Vec<Value> = args.iter().map(|o| self.operand(cx, o)).collect();
                let fnptr = self.ext_word(cx, "em_nrt_closure_fn", vec![Value::Local(cx.v(*c))]);
                let rets = sig.ret_count();
                let d: Vec<LocalId> = (0..rets).map(|_| cx.fb.local(sig.ret)).collect();
                let mut call_args = vec![Value::Local(cx.v(*c))];
                call_args.extend(a);
                self.call(
                    cx,
                    d.clone(),
                    crate::nir::Callee::Indirect(Value::Local(fnptr)),
                    sig,
                    call_args,
                );
                if let (Some(dst), Some(&l)) = (dst, d.first()) {
                    self.copy_to(cx, dst, Value::Local(l));
                }
            }
            Callee::Op {
                handler,
                effect,
                op,
            } => {
                let def = &self.core().effects[*effect].ops[*op];
                let sig = Sig::new(
                    std::iter::once(Ty::Ptr)
                        .chain(args.iter().map(|o| self.nir_ty(Self::operand_ty(f, o)))),
                    self.nir_ty(def.ret),
                );
                let a: Vec<Value> = args.iter().map(|o| self.operand(cx, o)).collect();
                let closure = cx.fb.load(
                    Scalar::Ptr,
                    Value::Local(cx.v(*handler)),
                    layout::slot_offset(*op as i64 + 1),
                );
                let fnptr = self.ext_word(cx, "em_nrt_closure_fn", vec![Value::Local(closure)]);
                let rets = sig.ret_count();
                let d: Vec<LocalId> = (0..rets).map(|_| cx.fb.local(sig.ret)).collect();
                let mut call_args = vec![Value::Local(closure)];
                call_args.extend(a);
                self.call(
                    cx,
                    d.clone(),
                    crate::nir::Callee::Indirect(Value::Local(fnptr)),
                    sig,
                    call_args,
                );
                if let (Some(dst), Some(&l)) = (dst, d.first()) {
                    self.copy_to(cx, dst, Value::Local(l));
                }
            }
        }
    }

    pub(super) fn operand_ty(f: &LirFunction, o: &Operand) -> TypeId {
        match o {
            Operand::Var(v) => f.vars[*v].ty,
            Operand::Const(c) => match c {
                Const::Int(_) => TypeId::INT,
                Const::Int64(_) => TypeId::INT64,
                Const::Float(_) => TypeId::FLOAT,
                Const::Bool(_) => TypeId::BOOL,
                Const::String(_) => TypeId::STRING,
                Const::Unit => TypeId::UNIT,
            },
        }
    }

    fn fiber(&mut self, cx: &mut Cx<'_>, dst: Option<VarId>, op: FiberOp, args: &[Operand]) {
        let f = cx.f;
        let a: Vec<Value> = args.iter().map(|o| self.operand(cx, o)).collect();
        let arg_ty = |i: usize| args.get(i).map(|o| Self::operand_ty(f, o));
        let name = match op {
            FiberOp::CauseKind { .. } => "em_cause_kind",
            FiberOp::CauseToString => "em_cause_to_string",
            FiberOp::CauseRaise { .. } => "em_cause_raise",
            FiberOp::Kernel(k) => match k {
                KernelOp::Capture { .. } => {
                    let repr = arg_ty(0).map_or(Repr::Void, |t| self.inner_repr(t));
                    let code = cx.fb.i32(super::repr_code(repr));
                    let r = self.ext_word(cx, "em_kernel_capture", vec![a[0], Value::Local(code)]);
                    if let Some(d) = dst {
                        cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(r)));
                    }
                    return;
                }
                KernelOp::Code => "em_kernel_code",
                KernelOp::RunCode => "em_kernel_run_code",
                KernelOp::Stop => "em_kernel_stop",
                KernelOp::Launch => "em_kernel_launch",
                KernelOp::Enter => "em_kernel_enter",
                KernelOp::Interruption { .. } => "em_kernel_interruption",
                KernelOp::IsInterruption => "em_kernel_is_interruption",
                KernelOp::Recast { .. } => unreachable!("not in the Flow IR"),
                KernelOp::AddNote => "em_kernel_add_note",
                KernelOp::Marks => "em_kernel_marks",
                KernelOp::WhenDone => "em_kernel_when_done",
                KernelOp::Cancel => "em_kernel_cancel",
                KernelOp::Later => "em_kernel_later",
            },
        };
        let n = match op {
            FiberOp::CauseKind { .. } | FiberOp::CauseToString | FiberOp::CauseRaise { .. } => 1,
            FiberOp::Kernel(k) => match k {
                KernelOp::Stop | KernelOp::Interruption { .. } => 0,
                KernelOp::AddNote | KernelOp::Marks | KernelOp::WhenDone => 2,
                _ => 1,
            },
        };
        let r = if name == "em_cause_raise"
            || name == "em_kernel_run_code"
            || name == "em_kernel_enter"
            || name == "em_kernel_cancel"
            || name == "em_kernel_when_done"
            || name == "em_kernel_add_note"
            || name == "em_kernel_stop"
        {
            self.ext_void(cx, name, a[..n].to_vec());
            None
        } else {
            Some(self.ext_word(cx, name, a[..n].to_vec()))
        };
        if let (Some(d), Some(r)) = (dst, r) {
            cx.fb.op(vec![cx.v(d)], Op::Copy(Value::Local(r)));
        }
    }

    fn inner_repr(&self, ty: TypeId) -> Repr {
        match self.core().ty(ty) {
            Type::Enum(_, args) => args.first().map_or(Repr::Void, |&a| self.lir_repr(a)),
            Type::Array(elem) => self.lir_repr(*elem),
            Type::Fn(ft) => self.lir_repr(ft.ret),
            _ => Repr::Ref,
        }
    }
}

fn cmp_op(op: PrimOp, signed: bool) -> CmpOp {
    match op {
        PrimOp::Eq => CmpOp::Eq,
        PrimOp::Ne => CmpOp::Ne,
        PrimOp::Lt => {
            if signed {
                CmpOp::Lt
            } else {
                CmpOp::Ult
            }
        }
        PrimOp::Le => {
            if signed {
                CmpOp::Le
            } else {
                CmpOp::Ule
            }
        }
        PrimOp::Gt => {
            if signed {
                CmpOp::Gt
            } else {
                CmpOp::Ugt
            }
        }
        PrimOp::Ge => {
            if signed {
                CmpOp::Ge
            } else {
                CmpOp::Uge
            }
        }
        _ => unreachable!("not a comparison"),
    }
}
