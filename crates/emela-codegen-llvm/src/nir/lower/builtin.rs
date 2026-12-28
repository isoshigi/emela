//! Lowering of LIR `Builtin` operations to NIR calls and arithmetic.

use crate::nir::{Callee, CmpOp, IntBinOp, Op, Scalar, Sig, Ty, UnOp, Value};
use emela_core::{Builtin, Type};
use emela_lir::{Const, Operand, Repr};

use super::*;
use emela_runtime_c::abi;

impl<'m> Lowerer<'m> {
    pub(super) fn builtin(
        &mut self,
        cx: &mut Cx<'_>,
        dst: Option<VarId>,
        op: Builtin,
        args: &[Operand],
    ) {
        let f = cx.f;
        let mut a: Vec<LocalId> = args.iter().map(|o| self.operand_value(cx, o)).collect();
        // Integer constants in the LIR can be either `i32` or `i64` after folding; coerce the
        // operands of bitwise and shift operations to the width the builtin operates on.
        if is_bitwise_or_shift(op) {
            let wide = is_wide(op);
            for (i, x) in a.iter_mut().enumerate() {
                let want = if is_shift(op) && i == 1 {
                    Scalar::I32
                } else if wide {
                    Scalar::I64
                } else {
                    Scalar::I32
                };
                *x = self.scalar_arg(cx, *x, want);
            }
        }
        let v = |x: LocalId| Value::Local(x);
        let named = |lower: &mut Self, cx: &mut Cx<'_>, name: &str| {
            lower.ext_word(cx, name, a.iter().copied().map(v).collect())
        };
        let out: LocalId = match op {
            Builtin::StringLength => named(self, cx, "em_string_length"),
            Builtin::StringByteSize | Builtin::BytesSize => named(self, cx, "em_string_byte_size"),
            Builtin::StringAppend => {
                let name = if cx.owned_append {
                    cx.owned_append = false;
                    "em_string_append_owned"
                } else {
                    "em_string_append"
                };
                named(self, cx, name)
            }
            Builtin::StringContains => named(self, cx, "em_string_contains"),
            Builtin::StringStartsWith => named(self, cx, "em_string_starts_with"),
            Builtin::StringEndsWith => named(self, cx, "em_string_ends_with"),
            Builtin::StringSplit => named(self, cx, "em_string_split"),
            Builtin::StringChars => named(self, cx, "em_string_chars"),
            Builtin::StringJoin => named(self, cx, "em_string_join"),
            Builtin::StringTrim => named(self, cx, "em_string_trim"),
            Builtin::StringCodePoints => named(self, cx, "em_string_code_points"),
            Builtin::StringFromCodePoint => named(self, cx, "em_string_from_code_point"),
            Builtin::StringAsciiLower => named(self, cx, "em_string_ascii_lower"),
            Builtin::StringAsciiUpper => named(self, cx, "em_string_ascii_upper"),
            Builtin::BytesFromList => named(self, cx, "em_bytes_from_list"),
            Builtin::BytesToList => named(self, cx, "em_bytes_to_list"),
            Builtin::BytesGet => named(self, cx, "em_bytes_get"),
            Builtin::BytesGetOr => named(self, cx, "em_nrt_bytes_get_or"),
            Builtin::BytesSlice => named(self, cx, "em_bytes_slice"),
            Builtin::BytesConcat => named(self, cx, "em_bytes_concat"),
            Builtin::BytesEncodeUtf8 | Builtin::BytesDecodeValidUtf8 => {
                named(self, cx, "em_bytes_same")
            }
            Builtin::ArrayFromList | Builtin::ArrayConcat => {
                let name = if op == Builtin::ArrayFromList {
                    "em_array_from_list"
                } else {
                    "em_array_concat"
                };
                let desc = self.array_desc_for(cx, dst.map(|d| f.vars[d].ty));
                self.ext_word(cx, name, vec![v(a[0]), desc])
            }
            Builtin::ArrayFill => {
                let desc = self.array_desc_for(cx, dst.map(|d| f.vars[d].ty));
                let w = match args {
                    [value, _] => self.word(cx, value),
                    _ => cx.fb.i64(0),
                };
                let count = if args.len() == 2 { a[1] } else { a[0] };
                self.ext_word(cx, "em_array_fill", vec![v(w), v(count), desc])
            }
            Builtin::ArrayToList => named(self, cx, "em_array_to_list"),
            Builtin::ArraySize => named(self, cx, "em_nrt_array_size"),
            Builtin::ArrayGet => named(self, cx, "em_array_get"),
            Builtin::ArrayGetOr => {
                let refs = self.elem_refs(cx, &args[0]);
                let d = self.word(cx, &args[2]);
                let r = self.ext_word(
                    cx,
                    "em_nrt_array_get_or",
                    vec![v(a[0]), v(a[1]), v(refs), v(d)],
                );
                let repr = dst.map(|d| f.vars[d].repr).unwrap_or(Repr::I64);
                self.bits_to_repr(cx, repr, r)
            }
            Builtin::ArrayLoadUnchecked => {
                let refs = self.elem_refs(cx, &args[0]);
                let r = self.ext_word(
                    cx,
                    "em_nrt_array_load_unchecked",
                    vec![v(a[0]), v(a[1]), v(refs)],
                );
                let repr = dst.map(|d| f.vars[d].repr).unwrap_or(Repr::I64);
                self.bits_to_repr(cx, repr, r)
            }
            Builtin::ArrayStoreUnchecked => {
                let w = self.word(cx, &args[2]);
                let idx = cx.fb.convert(Scalar::I64, v(a[1]));
                let p = self.array_elem_ptr(cx, v(a[0]), v(idx));
                cx.fb.store(Scalar::I64, v(p), 0, v(w));
                a[0]
            }
            Builtin::ArraySet => {
                let is_ref = self.elem_is_ref(f, &args[0]);
                let w = match args.get(2) {
                    Some(value) => self.word(cx, value),
                    None => cx.fb.i64(0),
                };
                match dst {
                    Some(d) if !is_ref => {
                        let owned =
                            self.ext_word(cx, "em_nrt_array_owned_at", vec![v(a[0]), v(a[1])]);
                        let zero = cx.fb.i32(0);
                        let cond = cx.fb.cmp(CmpOp::Ne, Scalar::I32, v(owned), v(zero));
                        let fast_b = cx.fb.block();
                        let slow_b = cx.fb.block();
                        let end_b = cx.fb.block();
                        cx.fb.br_if(v(cond), fast_b, slow_b);
                        cx.fb.at(fast_b);
                        let idx = cx.fb.convert(Scalar::I64, v(a[1]));
                        let p = self.array_elem_ptr(cx, v(a[0]), v(idx));
                        cx.fb.store(Scalar::I64, v(p), 0, v(w));
                        cx.fb.op(vec![cx.v(d)], Op::Copy(v(a[0])));
                        cx.fb.br(end_b);
                        // `em_array_set` consumes the array; calling it before the branch would
                        // free the array that the in-place fast path is about to write into.
                        cx.fb.at(slow_b);
                        let slow = self.ext_word(cx, "em_array_set", vec![v(a[0]), v(a[1]), v(w)]);
                        cx.fb.op(vec![cx.v(d)], Op::Copy(v(slow)));
                        cx.fb.br(end_b);
                        cx.fb.at(end_b);
                    }
                    Some(d) => {
                        let slow = self.ext_word(cx, "em_array_set", vec![v(a[0]), v(a[1]), v(w)]);
                        cx.fb.op(vec![cx.v(d)], Op::Copy(v(slow)));
                    }
                    None => {
                        self.ext_void(cx, "em_array_set", vec![v(a[0]), v(a[1]), v(w)]);
                    }
                }
                return;
            }
            Builtin::ArrayMapRange => {
                let Some(d) = dst else {
                    self.internal("`ArrayMapRange` without a destination");
                    return;
                };
                let Type::Array(elem_ty) = *self.core().ty(f.vars[d].ty) else {
                    self.internal("`ArrayMapRange` without an array destination");
                    return;
                };
                let elem_repr = self.lir_repr(elem_ty);
                let desc = self.array_desc_for(cx, Some(f.vars[d].ty));
                let count = self.ext_word(cx, "em_nrt_range_size", vec![v(a[0]), v(a[1])]);
                let arr = self.ext_word(cx, "em_array_new", vec![v(count), desc]);
                cx.fb.op(vec![cx.v(d)], Op::Copy(v(arr)));
                let lo = cx.fb.copy(Ty::I32, v(a[0]));
                let fun = cx.fb.copy(Ty::Ptr, v(a[2]));
                let i = cx.fb.i64(0);
                let head = cx.fb.block();
                let body = cx.fb.block();
                let end_b = cx.fb.block();
                cx.fb.br(head);
                cx.fb.at(head);
                let cond = cx.fb.cmp(CmpOp::Lt, Scalar::I64, v(i), v(count));
                cx.fb.br_if(v(cond), body, end_b);
                cx.fb.at(body);
                let idx32 = cx.fb.convert(Scalar::I32, v(i));
                let arg = cx.fb.int_bin(IntBinOp::Add, Scalar::I32, v(lo), v(idx32));
                let fnptr = self.ext_word(cx, "em_nrt_closure_fn", vec![v(fun)]);
                let call_sig = Sig::new([Ty::Ptr, Ty::I32], self.nir_ty(elem_ty));
                let r = cx.fb.local(call_sig.ret);
                cx.fb.call(
                    vec![r],
                    Callee::Indirect(v(fnptr)),
                    call_sig,
                    vec![v(fun), v(arg)],
                );
                if elem_repr != Repr::Void {
                    let w = self.repr_to_word(cx, elem_repr, r);
                    let p = self.array_elem_ptr(cx, v(arr), v(i));
                    cx.fb.store(Scalar::I64, v(p), 0, v(w));
                }
                let g = self.global(cx, "em_defect");
                let def = cx.fb.load(Scalar::Ptr, v(g), 0);
                let null = cx.fb.null();
                let is_def = cx.fb.cmp(CmpOp::Ne, Scalar::Ptr, v(def), v(null));
                let defect_b = cx.fb.block();
                let next_b = cx.fb.block();
                cx.fb.br_if(v(is_def), defect_b, next_b);
                cx.fb.at(defect_b);
                // `slots[0]` of the array holds its length; offset 0 is the object header's rc.
                cx.fb
                    .store(Scalar::I64, v(arr), layout::slot_offset(0), v(i));
                self.ext_void(cx, "em_nrt_drop", vec![v(arr)]);
                cx.fb.br(end_b);
                cx.fb.at(next_b);
                let one = cx.fb.i64(1);
                let next = cx.fb.int_bin(IntBinOp::Add, Scalar::I64, v(i), v(one));
                cx.fb.op(vec![i], Op::Copy(v(next)));
                cx.fb.br(head);
                cx.fb.at(end_b);
                return;
            }
            Builtin::ArraySlice => named(self, cx, "em_array_slice"),
            Builtin::IntToString => named(self, cx, "em_int_to_string"),
            Builtin::IntParse => named(self, cx, "em_int_parse"),
            Builtin::IntCheckedAdd => named(self, cx, "em_int_checked_add"),
            Builtin::IntCheckedSub => named(self, cx, "em_int_checked_sub"),
            Builtin::IntBitAnd
            | Builtin::Int64BitAnd
            | Builtin::UInt8BitAnd
            | Builtin::UIntBitAnd
            | Builtin::UInt64BitAnd => {
                let (ty, mask) = self.bit_ty(op);
                let r = cx.fb.int_bin(IntBinOp::BitAnd, ty, v(a[0]), v(a[1]));
                self.mask_u8(cx, r, mask)
            }
            Builtin::IntBitOr
            | Builtin::Int64BitOr
            | Builtin::UInt8BitOr
            | Builtin::UIntBitOr
            | Builtin::UInt64BitOr => {
                let (ty, mask) = self.bit_ty(op);
                let r = cx.fb.int_bin(IntBinOp::BitOr, ty, v(a[0]), v(a[1]));
                self.mask_u8(cx, r, mask)
            }
            Builtin::IntBitXor
            | Builtin::Int64BitXor
            | Builtin::UInt8BitXor
            | Builtin::UIntBitXor
            | Builtin::UInt64BitXor => {
                let (ty, mask) = self.bit_ty(op);
                let r = cx.fb.int_bin(IntBinOp::BitXor, ty, v(a[0]), v(a[1]));
                self.mask_u8(cx, r, mask)
            }
            Builtin::IntBitNot
            | Builtin::Int64BitNot
            | Builtin::UIntBitNot
            | Builtin::UInt64BitNot => {
                let (ty, _) = self.bit_ty(op);
                cx.fb.un(UnOp::BitNot, ty, v(a[0]))
            }
            Builtin::UInt8BitNot => {
                let r = cx.fb.un(UnOp::BitNot, Scalar::I32, v(a[0]));
                let mask = cx.fb.i32(0xFF);
                cx.fb.int_bin(IntBinOp::BitAnd, Scalar::I32, v(r), v(mask))
            }
            Builtin::IntShiftLeft if const_amount(args, 32) => {
                cx.fb.int_bin(IntBinOp::Shl, Scalar::I32, v(a[0]), v(a[1]))
            }
            Builtin::IntShiftRight if const_amount(args, 32) => {
                cx.fb.int_bin(IntBinOp::Shr, Scalar::I32, v(a[0]), v(a[1]))
            }
            Builtin::IntShiftRightUnsigned if const_amount(args, 32) => {
                cx.fb.int_bin(IntBinOp::UShr, Scalar::I32, v(a[0]), v(a[1]))
            }
            Builtin::Int64ShiftLeft if const_amount(args, 64) => {
                let by = cx.fb.convert(Scalar::I64, v(a[1]));
                cx.fb.int_bin(IntBinOp::Shl, Scalar::I64, v(a[0]), v(by))
            }
            Builtin::Int64ShiftRight if const_amount(args, 64) => {
                let by = cx.fb.convert(Scalar::I64, v(a[1]));
                cx.fb.int_bin(IntBinOp::Shr, Scalar::I64, v(a[0]), v(by))
            }
            Builtin::Int64ShiftRightUnsigned if const_amount(args, 64) => {
                let by = cx.fb.convert(Scalar::I64, v(a[1]));
                cx.fb.int_bin(IntBinOp::UShr, Scalar::I64, v(a[0]), v(by))
            }
            Builtin::UInt8ShiftLeft => {
                let r = named(self, cx, "em_ishl");
                self.mask_u8(cx, r, true)
            }
            Builtin::IntShiftLeft | Builtin::UIntShiftLeft => named(self, cx, "em_ishl"),
            Builtin::IntShiftRight => named(self, cx, "em_ishr"),
            Builtin::IntShiftRightUnsigned | Builtin::UIntShiftRight | Builtin::UInt8ShiftRight => {
                named(self, cx, "em_iushr")
            }
            Builtin::Int64ShiftLeft | Builtin::UInt64ShiftLeft => named(self, cx, "em_lshl"),
            Builtin::Int64ShiftRight => named(self, cx, "em_lshr"),
            Builtin::Int64ShiftRightUnsigned | Builtin::UInt64ShiftRight => {
                named(self, cx, "em_lushr")
            }
            // NIR `Convert` zero-extends, so sign extension goes through the fixed runtime shim.
            Builtin::Int64FromInt => self.ext_word(cx, "em_nrt_i32_to_i64", vec![v(a[0])]),
            Builtin::Int64ToString => named(self, cx, "em_int64_to_string"),
            Builtin::Int64ToInt => cx.fb.convert(Scalar::I32, v(a[0])),
            Builtin::Int64CheckedAdd => named(self, cx, "em_int64_checked_add"),
            Builtin::Int64CheckedSub => named(self, cx, "em_int64_checked_sub"),
            Builtin::UInt8ToInt
            | Builtin::UIntFromIntBits
            | Builtin::UIntToIntBits
            | Builtin::UInt64FromInt64Bits
            | Builtin::UInt64ToInt64Bits => a[0],
            Builtin::UInt8FromInt => {
                let z = cx.fb.i32(0);
                let max = cx.fb.i32(255);
                self.ext_word(cx, "em_int_in_range", vec![v(a[0]), v(z), v(max)])
            }
            Builtin::UInt8FromIntBits => {
                let mask = cx.fb.i32(0xFF);
                cx.fb
                    .int_bin(IntBinOp::BitAnd, Scalar::I32, v(a[0]), v(mask))
            }
            Builtin::UInt8ToString => named(self, cx, "em_int_to_string"),
            Builtin::UInt8Parse => {
                let max = cx.fb.i32(255);
                self.ext_word(cx, "em_uint_parse", vec![v(a[0]), v(max)])
            }
            Builtin::UInt8CheckedAdd => named(self, cx, "em_uint8_checked_add"),
            Builtin::UInt8CheckedSub | Builtin::UIntCheckedSub => {
                named(self, cx, "em_uint_checked_sub")
            }
            Builtin::UIntToInt64 | Builtin::UInt64FromUInt => cx.fb.convert(Scalar::I64, v(a[0])),
            Builtin::UIntFromInt64 => {
                let z = cx.fb.i64(0);
                let max = cx.fb.i64(4294967295);
                self.ext_word(cx, "em_int64_to_uint_in_range", vec![v(a[0]), v(z), v(max)])
            }
            Builtin::UIntToString => named(self, cx, "em_uint_to_string"),
            Builtin::UIntParse => {
                let max = cx.fb.i32(-1);
                self.ext_word(cx, "em_uint_parse", vec![v(a[0]), v(max)])
            }
            Builtin::UIntCheckedAdd => named(self, cx, "em_uint_checked_add"),
            Builtin::UInt64ToUInt => named(self, cx, "em_uint64_to_uint"),
            Builtin::UInt64FromInt64 | Builtin::UInt64ToInt64 => {
                named(self, cx, "em_int64_if_nonnegative")
            }
            Builtin::UInt64ToString => named(self, cx, "em_uint64_to_string"),
            Builtin::UInt64Parse => named(self, cx, "em_uint64_parse"),
            Builtin::UInt64CheckedAdd => named(self, cx, "em_uint64_checked_add"),
            Builtin::UInt64CheckedSub => named(self, cx, "em_uint64_checked_sub"),
            Builtin::FloatToString => named(self, cx, "em_float_to_string"),
            Builtin::FloatFromInt => cx.fb.convert(Scalar::F64, v(a[0])),
            Builtin::FloatParse => named(self, cx, "em_float_parse"),
            Builtin::FloatFloor => named(self, cx, "em_nrt_float_floor"),
            Builtin::FloatCeil => named(self, cx, "em_float_ceil"),
            Builtin::FloatRound => named(self, cx, "em_float_round"),
            Builtin::FloatTruncate => named(self, cx, "em_float_truncate"),
            Builtin::CellNew => {
                let Some(d) = dst else { return };
                let content = args
                    .first()
                    .map_or(Repr::Void, |o| Self::operand_repr(f, o));
                let w = match args.first() {
                    Some(o) => self.word(cx, o),
                    None => cx.fb.i64(0),
                };
                let desc_id = self.ext(if content == Repr::Ref {
                    "em_desc_cell_ref"
                } else {
                    "em_desc_cell_val"
                });
                let desc_v = Value::Local(cx.fb.ins(Ty::Ptr, Op::AddrOfExtern(desc_id)));
                let one = cx.fb.i64(1);
                let cell = self.ext_word(cx, "em_nrt_alloc", vec![desc_v, v(one)]);
                cx.fb
                    .store(Scalar::I64, v(cell), layout::slot_offset(0), v(w));
                cx.fb.op(vec![cx.v(d)], Op::Copy(v(cell)));
                return;
            }
            Builtin::CellGet => {
                let Some(d) = dst else { return };
                let repr = f.vars[d].repr;
                let l = self.load(cx, repr, v(a[0]), layout::slot_offset(0));
                if repr == Repr::Ref {
                    self.ext_void(cx, "em_nrt_dup", vec![v(l)]);
                }
                l
            }
            Builtin::CellSet => {
                let Some(value) = args.get(1) else { return };
                match Self::operand_repr(f, value) {
                    Repr::Ref => {
                        let old = cx.fb.load(Scalar::Ptr, v(a[0]), layout::slot_offset(0));
                        let w = self.word(cx, value);
                        cx.fb
                            .store(Scalar::I64, v(a[0]), layout::slot_offset(0), v(w));
                        self.ext_void(cx, "em_nrt_drop", vec![v(old)]);
                    }
                    Repr::Void => {}
                    _ => {
                        let w = self.word(cx, value);
                        cx.fb
                            .store(Scalar::I64, v(a[0]), layout::slot_offset(0), v(w));
                    }
                }
                return;
            }
            Builtin::Panic
            | Builtin::Todo
            | Builtin::AssertFail
            | Builtin::Dbg
            | Builtin::Inspect
            | Builtin::ShowNested
            | Builtin::ShowString
            | Builtin::DebugPrint => {
                self.internal(format!("builtin {op:?} left in {}", f.name));
                return;
            }
        };
        if let Some(d) = dst {
            cx.fb.op(vec![cx.v(d)], Op::Copy(v(out)));
        }
    }

    /// Address of 0-based element `index` of an `em_word` array: `arr + slots[1 + index]`
    /// (slot 0 holds the length).
    fn array_elem_ptr(&mut self, cx: &mut Cx<'_>, arr: Value, index: Value) -> LocalId {
        let one = cx.fb.i64(1);
        let pos = cx.fb.int_bin(IntBinOp::Add, Scalar::I64, index, one);
        let slot_size = cx.fb.i64(abi::SLOT_SIZE as i64);
        let off = cx.fb.int_bin(IntBinOp::Mul, Scalar::I64, pos, slot_size);
        let slots_base = cx.fb.i64(abi::SLOT_OFFSET as i64);
        let off = cx.fb.int_bin(IntBinOp::Add, Scalar::I64, off, slots_base);
        cx.fb.ptr_add(arr, off)
    }

    fn bit_ty(&self, op: Builtin) -> (Scalar, bool) {
        let is_u8 = matches!(
            op,
            Builtin::UInt8BitAnd | Builtin::UInt8BitOr | Builtin::UInt8BitXor
        );
        (
            if is_wide(op) {
                Scalar::I64
            } else {
                Scalar::I32
            },
            is_u8,
        )
    }

    fn mask_u8(&mut self, cx: &mut Cx<'_>, r: LocalId, mask: bool) -> LocalId {
        if mask {
            let m = cx.fb.i32(0xFF);
            cx.fb.int_bin(IntBinOp::BitAnd, Scalar::I32, r, m)
        } else {
            r
        }
    }

    /// Whether an array's elements are references, from the element type.
    fn elem_is_ref(&self, f: &emela_lir::Function, arr: &Operand) -> bool {
        match self.core().ty(Self::operand_ty(f, arr)) {
            Type::Array(elem) => self.lir_repr(*elem) == Repr::Ref,
            _ => false,
        }
    }

    /// The element-is-reference flag as an `i32` argument of the runtime helpers.
    fn elem_refs(&mut self, cx: &mut Cx<'_>, arr: &Operand) -> LocalId {
        let refs = self.elem_is_ref(cx.f, arr);
        cx.fb.i32(i32::from(refs))
    }

    fn repr_to_word(&mut self, cx: &mut Cx<'_>, repr: Repr, l: LocalId) -> LocalId {
        if let Some(Ty::Agg(id)) = cx.fb.func.local_ty(l) {
            let boxed = self.box_agg(cx, id, Value::Local(l));
            return cx.fb.bitcast(Scalar::I64, Value::Local(boxed));
        }
        match repr {
            Repr::F64 => cx.fb.bitcast(Scalar::I64, l),
            Repr::I32 => cx.fb.convert(Scalar::I64, l),
            Repr::Ref => cx.fb.bitcast(Scalar::I64, l),
            _ => cx.fb.copy(Ty::I64, l),
        }
    }

    fn bits_to_repr(&mut self, cx: &mut Cx<'_>, repr: Repr, l: LocalId) -> LocalId {
        super::entry::word_to_repr(&mut cx.fb, repr, Value::Local(l))
    }
}

fn const_amount(args: &[Operand], width: i32) -> bool {
    matches!(args.get(1), Some(Operand::Const(Const::Int(by))) if (0..width).contains(by))
}

fn is_shift(op: Builtin) -> bool {
    matches!(
        op,
        Builtin::IntShiftLeft
            | Builtin::IntShiftRight
            | Builtin::IntShiftRightUnsigned
            | Builtin::Int64ShiftLeft
            | Builtin::Int64ShiftRight
            | Builtin::Int64ShiftRightUnsigned
            | Builtin::UInt8ShiftLeft
            | Builtin::UInt8ShiftRight
            | Builtin::UIntShiftLeft
            | Builtin::UIntShiftRight
            | Builtin::UInt64ShiftLeft
            | Builtin::UInt64ShiftRight
    )
}

fn is_wide(op: Builtin) -> bool {
    matches!(
        op,
        Builtin::Int64BitAnd
            | Builtin::Int64BitOr
            | Builtin::Int64BitXor
            | Builtin::Int64BitNot
            | Builtin::UInt64BitAnd
            | Builtin::UInt64BitOr
            | Builtin::UInt64BitXor
            | Builtin::UInt64BitNot
            | Builtin::Int64ShiftLeft
            | Builtin::Int64ShiftRight
            | Builtin::Int64ShiftRightUnsigned
            | Builtin::UInt64ShiftLeft
            | Builtin::UInt64ShiftRight
    )
}

fn is_bitwise_or_shift(op: Builtin) -> bool {
    is_shift(op)
        || matches!(
            op,
            Builtin::IntBitAnd
                | Builtin::IntBitOr
                | Builtin::IntBitXor
                | Builtin::IntBitNot
                | Builtin::UInt8BitAnd
                | Builtin::UInt8BitOr
                | Builtin::UInt8BitXor
                | Builtin::UInt8BitNot
                | Builtin::UIntBitAnd
                | Builtin::UIntBitOr
                | Builtin::UIntBitXor
                | Builtin::UIntBitNot
                | Builtin::UInt64BitAnd
                | Builtin::UInt64BitOr
                | Builtin::UInt64BitXor
                | Builtin::UInt64BitNot
                | Builtin::Int64BitAnd
                | Builtin::Int64BitOr
                | Builtin::Int64BitXor
        )
}
