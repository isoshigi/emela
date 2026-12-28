//! Lowering of LIR `Value` (including `Prim`, `Builtin`, `Fiber` and `Runtime`).

use emela_core::{FiberOp, KernelOp, Type, TypeId};
use emela_lir::{
    Callee as LirCallee, Const, PrimOp, PrimTy, RuntimeOp, Value as LirValue, enum_repr,
};
use emela_runtime_c::abi;

use super::*;
use crate::abi::RuntimeFn as Rt;
use crate::layout;
use crate::types::{CmpOp, Const as NirConst, F64BinOp, IntBinOp, Scalar, Sig, Ty, UnOp};

impl<'ctx, 'm, 'v> Lowerer<'ctx, 'm, 'v> {
    pub(super) fn value(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        dst: Option<VarId>,
        value: &LirValue,
    ) {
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
                    let g = self.statics.literal(s.as_bytes());
                    let p = cx.fb.data(g);
                    self.assign(cx, dst, Value::Local(p));
                }
                Const::Unit => {
                    if let Some(d) = dst
                        && let Some(id) = self.values.agg(f.vars[d].ty)
                    {
                        let z = cx.fb.agg_zero(id);
                        cx.fb.assign(cx.v(d), Value::Local(z));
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
                    cx.fb.assign(cx.v(d), Value::Local(leaf));
                    return;
                }
                // Every heap aggregate has `slots[index]`.
                let v = self.load(cx, repr, p, layout::slot_offset(*index as i64));
                cx.fb.assign(cx.v(d), Value::Local(v));
            }
            LirValue::Tag(v) => {
                if self.values.agg(f.vars[*v].ty).is_some() {
                    // A record has one constructor.
                    self.assign(cx, dst, Value::Const(NirConst::I32(0)));
                } else if f.vars[*v].repr == Repr::Ref {
                    let t = self.ext_word(cx, Rt::Tag, vec![Value::Local(cx.v(*v))]);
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
                cx.fb.assign(cx.v(d), Value::Local(tail_local));
                for e in elems.iter().rev() {
                    let w = self.word(cx, e);
                    let ref_flag = cx.fb.i32(i32::from(Self::operand_repr(f, e) == Repr::Ref));
                    let cur = Value::Local(cx.v(d));
                    let new = match cx.cell.take() {
                        Some(cell) => {
                            let p = Value::Local(cx.v(cell));
                            self.ext_word(
                                cx,
                                Rt::ConsIn,
                                vec![p, Value::Local(w), Value::Local(ref_flag), cur],
                            )
                        }
                        None => self.ext_word(
                            cx,
                            Rt::Cons,
                            vec![Value::Local(w), Value::Local(ref_flag), cur],
                        ),
                    };
                    cx.fb.assign(cx.v(d), Value::Local(new));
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
                        let boxed = cx.fb.load_with(
                            Scalar::Ptr,
                            p,
                            layout::slot_offset(0),
                            LoadMeta::tagged(TbaaTag::HeapSlot),
                        );
                        let l = self.unbox_agg(cx, id, Value::Local(boxed));
                        cx.fb.assign(cx.v(d), Value::Local(l));
                    } else {
                        let r = f.vars[d].repr;
                        let l = self.load(cx, r, p, layout::slot_offset(0));
                        cx.fb.assign(cx.v(d), Value::Local(l));
                    }
                }
            }
            LirValue::ListTail(v) => {
                if let Some(d) = dst {
                    let p = Value::Local(cx.v(*v));
                    let l = cx.fb.load_with(
                        Scalar::Ptr,
                        p,
                        layout::slot_offset(1),
                        LoadMeta::tagged(TbaaTag::HeapSlot),
                    );
                    cx.fb.assign(cx.v(d), Value::Local(l));
                }
            }
            LirValue::FnRef(_) | LirValue::Closure(_) => {
                self.internal(format!("unconverted closure in {}", f.name));
            }
            LirValue::MakeClosure { function, captures } => {
                let fid = self.funcs[ix(*function)];
                if captures.is_empty() {
                    let name = crate::names::display_name(&self.lir().functions[*function].name)
                        .to_owned();
                    let d = self.statics.static_closure(fid, &name);
                    let p = cx.fb.data(d);
                    self.assign(cx, dst, Value::Local(p));
                    return;
                }
                let mut refs = vec![false];
                let args: Vec<Operand> = captures.iter().map(|&c| Operand::Var(c)).collect();
                refs.extend(Self::refs_of(f, &args));
                let name =
                    crate::names::display_name(&self.lir().functions[*function].name).to_owned();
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
                        let boxed = cx.fb.load_with(
                            Scalar::Ptr,
                            p,
                            layout::slot_offset(*index as i64 + 1),
                            LoadMeta::tagged(TbaaTag::HeapSlot),
                        );
                        let l = self.unbox_agg(cx, id, Value::Local(boxed));
                        cx.fb.assign(cx.v(d), Value::Local(l));
                    } else {
                        let repr = f.vars[d].repr;
                        let l = self.load(cx, repr, p, layout::slot_offset(*index as i64 + 1));
                        cx.fb.assign(cx.v(d), Value::Local(l));
                    }
                }
            }
            LirValue::EvLookup { ev, effect } => {
                let e = cx.fb.i32(ix(*effect) as i32);
                let h = self.ext_word(
                    cx,
                    Rt::EvLookup,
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
                    cx.fb.assign(cx.v(d), Value::Local(null));
                    return;
                }
                let base_v = base.map_or(Value::Null, |v| Value::Local(cx.v(v)));
                let n = cx.fb.i64(bindings.len() as i64);
                let ev = self.ext_word(cx, Rt::EvNew, vec![base_v, Value::Local(n)]);
                cx.fb.assign(cx.v(d), Value::Local(ev));
                for (i, (effect, h)) in bindings.iter().enumerate() {
                    let eff = cx.fb.i32(ix(*effect) as i32);
                    let idx = cx.fb.i64(i as i64);
                    self.ext_void(
                        cx,
                        Rt::EvSet,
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
                    Rt::IsError,
                    vec![Value::Local(cx.v(*error)), Value::Local(id)],
                );
                if let Some(d) = dst {
                    cx.fb.assign(cx.v(d), Value::Local(r));
                }
            }
            LirValue::AsError { error, .. } => {
                if let Some(d) = dst {
                    cx.fb.assign(cx.v(d), Value::Local(cx.v(*error)));
                }
            }
            LirValue::Runtime { op, args } => {
                let a: Vec<Value<'ctx>> = args.iter().map(|o| self.operand(cx, o)).collect();
                let name = match op {
                    RuntimeOp::ShowString => Rt::ShowString,
                    RuntimeOp::Concat => {
                        // The runtime takes an array of `em_ref` parts. Reserve a stack slot in
                        // the function's entry block so concatenation does not allocate and free
                        // a temporary heap object on every interpolation.
                        let n = a.len();
                        let bytes = n.max(1) * abi::SLOT_SIZE;
                        let parts = cx.fb.stack_slot(bytes as u32, abi::SLOT_SIZE as u32);
                        for (i, &p) in a.iter().enumerate() {
                            cx.fb.store_with(
                                Scalar::Ptr,
                                Value::Local(parts),
                                (i * abi::SLOT_SIZE) as i64,
                                p,
                                StoreMeta::tagged(TbaaTag::Stack),
                            );
                        }
                        let cnt = cx.fb.i64(n as i64);
                        let r = self.ext_word(
                            cx,
                            Rt::StringConcat,
                            vec![Value::Local(parts), Value::Local(cnt)],
                        );
                        if let Some(d) = dst {
                            cx.fb.assign(cx.v(d), Value::Local(r));
                        }
                        return;
                    }
                    RuntimeOp::DebugPrint => {
                        self.ext_void(cx, Rt::DebugPrint, a);
                        return;
                    }
                    RuntimeOp::Defect => {
                        self.ext_void(cx, Rt::Raise, a);
                        return;
                    }
                    RuntimeOp::DefectAt => {
                        self.ext_void(cx, Rt::RaiseAt, a);
                        return;
                    }
                    RuntimeOp::DefectTake => Rt::DefectTake,
                    RuntimeOp::DefectResume => {
                        self.ext_void(cx, Rt::DefectResume, a);
                        return;
                    }
                    RuntimeOp::Hold => {
                        self.ext_void(cx, Rt::Hold, a);
                        return;
                    }
                    RuntimeOp::Unhold => {
                        self.ext_void(cx, Rt::Unhold, a);
                        return;
                    }
                    RuntimeOp::Released => {
                        self.ext_void(cx, Rt::Released, a);
                        return;
                    }
                    RuntimeOp::ReleaseFailed => {
                        self.ext_void(cx, Rt::ReleaseFailed, a);
                        return;
                    }
                    RuntimeOp::ReleaseRaised => {
                        self.ext_void(cx, Rt::ReleaseRaised, a);
                        return;
                    }
                    RuntimeOp::Release => unreachable!("releases end before the Heap IR"),
                    RuntimeOp::Point => {
                        self.ext_void(cx, Rt::Point, a);
                        return;
                    }
                    RuntimeOp::ArrayOwn => Rt::ArrayOwn,
                    RuntimeOp::ArrayNew => {
                        let cnt = self.ext_word(cx, Rt::RangeSize, a[..2].to_vec());
                        let desc = self.array_desc_for(cx, dst.map(|d| f.vars[d].ty));
                        let r = self.ext_word(cx, Rt::ArrayNew, vec![Value::Local(cnt), desc]);
                        if let Some(d) = dst {
                            cx.fb.assign(cx.v(d), Value::Local(r));
                        }
                        return;
                    }
                };
                let r = self.ext_word(cx, name, a);
                if let Some(d) = dst {
                    cx.fb.assign(cx.v(d), Value::Local(r));
                }
            }
            LirValue::Coerce(v) => {
                let Some(d) = dst else { return };
                let from_agg = self.values.agg(f.vars[*v].ty);
                let to_agg = self.values.agg(f.vars[d].ty);
                match (from_agg, to_agg) {
                    (Some(id), Some(id2)) => {
                        if id == id2 {
                            self.copy_to(cx, d, Value::Local(cx.v(*v)));
                        } else {
                            self.internal(format!(
                                "a conversion between different aggregates in {}",
                                f.name
                            ));
                        }
                    }
                    (Some(id), None) => {
                        let to = f.vars[d].repr;
                        match to {
                            Repr::Ref => {
                                // Box the value held by value, then wrap it in an `Any` box whose
                                // descriptor owns slot 0. The box is recorded in a view slot and
                                // released on every return path (the LIR treats the conversion as
                                // a view of the by-value source).
                                let boxed = self.box_agg(cx, id, Value::Local(cx.v(*v)));
                                let w = cx.fb.bitcast(Scalar::I64, Value::Local(boxed));
                                let r = self.view_box(cx, Value::Local(w));
                                cx.fb.assign(cx.v(d), Value::Local(r));
                            }
                            Repr::Void => {}
                            _ => self.internal(format!(
                                "a conversion from an aggregate to a scalar in {}",
                                f.name
                            )),
                        }
                    }
                    (None, Some(id)) => {
                        let from = f.vars[*v].repr;
                        match from {
                            Repr::Ref => {
                                // An `Any` box holds a box of the value in slot 0.
                                let p = cx.fb.load_with(
                                    Scalar::Ptr,
                                    Value::Local(cx.v(*v)),
                                    layout::slot_offset(0),
                                    LoadMeta::tagged(TbaaTag::HeapSlot),
                                );
                                let out = self.unbox_agg(cx, id, Value::Local(p));
                                cx.fb.assign(cx.v(d), Value::Local(out));
                            }
                            Repr::Void => {}
                            _ => self.internal(format!(
                                "a conversion from a scalar to an aggregate in {}",
                                f.name
                            )),
                        }
                    }
                    (None, None) => {
                        let from = f.vars[*v].repr;
                        let to = f.vars[d].repr;
                        if to == Repr::Void {
                            // `Any -> Void` drops nothing here; the value has no representation
                            // at the destination and the reference count pass owns its release.
                            return;
                        }
                        if from == to {
                            cx.fb.assign(cx.v(d), Value::Local(cx.v(*v)));
                            return;
                        }
                        match (from, to) {
                            (Repr::Ref, _) => {
                                // An `Any` box: slot 0 holds the word of the value (an `em_word`).
                                let p = Value::Local(cx.v(*v));
                                let l = cx.fb.load_with(
                                    layout::word_scalar(to),
                                    p,
                                    layout::slot_offset(0),
                                    LoadMeta::tagged(TbaaTag::HeapSlot),
                                );
                                cx.fb.assign(cx.v(d), Value::Local(l));
                            }
                            (_, Repr::Ref) => {
                                let w = self.word(cx, &Operand::Var(*v));
                                let r = self.ext_word(cx, Rt::Box, vec![Value::Local(w)]);
                                cx.fb.assign(cx.v(d), Value::Local(r));
                            }
                            (
                                Repr::I32 | Repr::I64 | Repr::F64,
                                Repr::I32 | Repr::I64 | Repr::F64,
                            ) => {
                                let l = self.word(cx, &Operand::Var(*v));
                                let out =
                                    super::entry::word_to_repr(&mut cx.fb, to, Value::Local(l));
                                cx.fb.assign(cx.v(d), Value::Local(out));
                            }
                            _ => self.internal(format!("a conversion from a value in {}", f.name)),
                        }
                    }
                }
            }
        }
    }

    fn prim(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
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
                        Rt::StrEq,
                        vec![Value::Local(a[0]), Value::Local(a[1])],
                    ));
                }
                PrimOp::Ne => {
                    let eq =
                        self.ext_word(cx, Rt::StrEq, vec![Value::Local(a[0]), Value::Local(a[1])]);
                    let zero = cx.fb.i32(0);
                    return Some(cx.fb.cmp(
                        CmpOp::Eq,
                        Scalar::I32,
                        Value::Local(eq),
                        Value::Local(zero),
                    ));
                }
                _ => {
                    let cmp =
                        self.ext_word(cx, Rt::StrCmp, vec![Value::Local(a[0]), Value::Local(a[1])]);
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
                    Some(self.ext_word(cx, Rt::Fmod, vec![Value::Local(a[0]), Value::Local(a[1])]))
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
                (PrimTy::I32, PrimOp::Div) => Rt::Idiv,
                (PrimTy::I32, PrimOp::Rem) => Rt::Irem,
                (PrimTy::I64, PrimOp::Div) => Rt::Ldiv,
                _ => Rt::Lrem,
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
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        dst: Option<VarId>,
        desc: GlobalValue<'ctx>,
        first: Option<Value<'ctx>>,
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
                Rt::AllocIn,
                vec![
                    Value::Local(cx.v(cell)),
                    Value::Local(desc_p),
                    Value::Local(n),
                ],
            ),
            None => self.ext_word(cx, Rt::Alloc, vec![Value::Local(desc_p), Value::Local(n)]),
        };
        cx.fb.assign(cx.v(d), Value::Local(obj));
        let mut slot = 0;
        if let Some(first) = first {
            cx.fb.store_with(
                Scalar::I64,
                Value::Local(obj),
                layout::slot_offset(0),
                first,
                StoreMeta::tagged(TbaaTag::HeapSlot),
            );
            slot = 1;
        }
        for a in args {
            let w = self.word(cx, a);
            cx.fb.store_with(
                Scalar::I64,
                Value::Local(obj),
                layout::slot_offset(slot as i64),
                Value::Local(w),
                StoreMeta::tagged(TbaaTag::HeapSlot),
            );
            slot += 1;
        }
    }

    pub(super) fn refs_of(f: &LirFunction, args: &[Operand]) -> Vec<bool> {
        args.iter()
            .map(|a| Self::operand_repr(f, a) == Repr::Ref)
            .collect()
    }

    pub(super) fn lir_repr(&self, ty: TypeId) -> Repr {
        emela_lir::repr_of(self.core(), ty)
    }

    fn lower_call(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        dst: Option<VarId>,
        callee: &LirCallee,
        args: &[Operand],
    ) {
        let f = cx.f;
        match callee {
            LirCallee::Direct(g) => {
                let fid = self.funcs[ix(*g)];
                let callee_f = &self.lir().functions[*g];
                let param_tys: Vec<TypeId> = callee_f
                    .params
                    .iter()
                    .map(|&p| callee_f.vars[p].ty)
                    .collect();
                let a: Vec<Value<'ctx>> = args
                    .iter()
                    .zip(&param_tys)
                    .map(|(o, &t)| self.operand_for(cx, o, t))
                    .collect();
                let sig = self.lir_sig(callee_f);
                let rets = sig.ret_count();
                let d: Vec<LocalId> = (0..rets).map(|_| cx.fb.local(sig.ret)).collect();
                self.call(cx, d.clone(), Callee::Direct(fid), sig, a);
                if let (Some(dst), Some(&l)) = (dst, d.first()) {
                    self.copy_to(cx, dst, Value::Local(l));
                }
            }
            LirCallee::Indirect(c) => {
                let Type::Fn(fty) = self.core().ty(f.vars[*c].ty) else {
                    self.internal(format!(
                        "calling a value that is not a function in {}",
                        f.name
                    ));
                    return;
                };
                // The lifted closure's LLVM signature follows its LIR parameter types, which are
                // the types of the call's operands (a Core `Unit` parameter can be a LIR word or
                // reference), so derive the signature from `args` as the direct call does.
                let sig = Sig::new(
                    std::iter::once(Ty::Ptr)
                        .chain(args.iter().map(|o| self.nir_ty(Self::operand_ty(f, o)))),
                    self.nir_ty(fty.ret),
                );
                let a: Vec<Value<'ctx>> = args.iter().map(|o| self.operand(cx, o)).collect();
                let fnptr = self.ext_word(cx, Rt::ClosureFn, vec![Value::Local(cx.v(*c))]);
                let rets = sig.ret_count();
                let d: Vec<LocalId> = (0..rets).map(|_| cx.fb.local(sig.ret)).collect();
                let mut call_args = vec![Value::Local(cx.v(*c))];
                call_args.extend(a);
                self.call(
                    cx,
                    d.clone(),
                    Callee::Indirect(Value::Local(fnptr)),
                    sig,
                    call_args,
                );
                if let (Some(dst), Some(&l)) = (dst, d.first()) {
                    self.copy_to(cx, dst, Value::Local(l));
                }
            }
            LirCallee::Op {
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
                let a: Vec<Value<'ctx>> = args.iter().map(|o| self.operand(cx, o)).collect();
                let closure = cx.fb.load_with(
                    Scalar::Ptr,
                    Value::Local(cx.v(*handler)),
                    layout::slot_offset(*op as i64 + 1),
                    LoadMeta::tagged(TbaaTag::HeapSlot),
                );
                let fnptr = self.ext_word(cx, Rt::ClosureFn, vec![Value::Local(closure)]);
                let rets = sig.ret_count();
                let d: Vec<LocalId> = (0..rets).map(|_| cx.fb.local(sig.ret)).collect();
                let mut call_args = vec![Value::Local(closure)];
                call_args.extend(a);
                self.call(
                    cx,
                    d.clone(),
                    Callee::Indirect(Value::Local(fnptr)),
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

    fn fiber(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        dst: Option<VarId>,
        op: FiberOp,
        args: &[Operand],
    ) {
        let f = cx.f;
        let a: Vec<Value<'ctx>> = args.iter().map(|o| self.operand(cx, o)).collect();
        let arg_ty = |i: usize| args.get(i).map(|o| Self::operand_ty(f, o));
        let name = match op {
            FiberOp::CauseKind { .. } => Rt::CauseKind,
            FiberOp::CauseToString => Rt::CauseToString,
            FiberOp::CauseRaise { .. } => Rt::CauseRaise,
            FiberOp::Kernel(k) => match k {
                KernelOp::Capture { .. } => {
                    let repr = arg_ty(0).map_or(Repr::Void, |t| self.inner_repr(t));
                    let code = cx.fb.i32(super::repr_code(repr));
                    let r = self.ext_word(cx, Rt::KernelCapture, vec![a[0], Value::Local(code)]);
                    if let Some(d) = dst {
                        cx.fb.assign(cx.v(d), Value::Local(r));
                    }
                    return;
                }
                KernelOp::Code => Rt::KernelCode,
                KernelOp::RunCode => Rt::KernelRunCode,
                KernelOp::Stop => Rt::KernelStop,
                KernelOp::Launch => Rt::KernelLaunch,
                KernelOp::Enter => Rt::KernelEnter,
                KernelOp::Interruption { .. } => Rt::KernelInterruption,
                KernelOp::IsInterruption => Rt::KernelIsInterruption,
                KernelOp::Recast { .. } => unreachable!("not in the Flow IR"),
                KernelOp::AddNote => Rt::KernelAddNote,
                KernelOp::Marks => Rt::KernelMarks,
                KernelOp::WhenDone => Rt::KernelWhenDone,
                KernelOp::Cancel => Rt::KernelCancel,
                KernelOp::Later => Rt::KernelLater,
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
        let r = if name.sig().ret == Ty::Void {
            self.ext_void(cx, name, a[..n].to_vec());
            None
        } else {
            Some(self.ext_word(cx, name, a[..n].to_vec()))
        };
        if let (Some(d), Some(r)) = (dst, r) {
            cx.fb.assign(cx.v(d), Value::Local(r));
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
