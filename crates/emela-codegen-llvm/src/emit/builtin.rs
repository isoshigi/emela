//! Lowering of LIR `Builtin` operations directly to LLVM calls and arithmetic.

use emela_core::{Builtin, Type};
use emela_lir::{ArrayElementForm, Const, Operand, Repr};

use super::*;
use crate::abi::{RuntimeFn as Rt, RuntimeGlobal as Rg};
use crate::layout;
use crate::types::{CmpOp, IntBinOp, Scalar, Sig, Ty, UnOp};

impl<'ctx, 'm, 'v> Lowerer<'ctx, 'm, 'v> {
    pub(super) fn builtin(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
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
        let named = |lower: &mut Self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, f: Rt| {
            lower.ext_word(cx, f, a.iter().copied().map(v).collect())
        };
        let out: LocalId = match op {
            Builtin::StringLength => named(self, cx, Rt::StringLength),
            Builtin::StringByteSize | Builtin::BytesSize => named(self, cx, Rt::StringByteSize),
            Builtin::StringAppend => {
                let f = if cx.owned_append {
                    cx.owned_append = false;
                    Rt::StringAppendOwned
                } else {
                    Rt::StringAppend
                };
                named(self, cx, f)
            }
            Builtin::StringContains => named(self, cx, Rt::StringContains),
            Builtin::StringStartsWith => named(self, cx, Rt::StringStartsWith),
            Builtin::StringEndsWith => named(self, cx, Rt::StringEndsWith),
            Builtin::StringSplit => named(self, cx, Rt::StringSplit),
            Builtin::StringChars => named(self, cx, Rt::StringChars),
            Builtin::StringJoin => named(self, cx, Rt::StringJoin),
            Builtin::StringTrim => named(self, cx, Rt::StringTrim),
            Builtin::StringCodePoints => named(self, cx, Rt::StringCodePoints),
            Builtin::StringFromCodePoint => named(self, cx, Rt::StringFromCodePoint),
            Builtin::StringAsciiLower => named(self, cx, Rt::StringAsciiLower),
            Builtin::StringAsciiUpper => named(self, cx, Rt::StringAsciiUpper),
            Builtin::BytesFromList => named(self, cx, Rt::BytesFromList),
            Builtin::BytesToList => named(self, cx, Rt::BytesToList),
            Builtin::BytesGet => named(self, cx, Rt::BytesGet),
            Builtin::BytesGetOr => named(self, cx, Rt::BytesGetOr),
            Builtin::BytesSlice => named(self, cx, Rt::BytesSlice),
            Builtin::BytesConcat => named(self, cx, Rt::BytesConcat),
            Builtin::BytesEncodeUtf8 | Builtin::BytesDecodeValidUtf8 => {
                named(self, cx, Rt::BytesSame)
            }
            Builtin::ArrayFromList | Builtin::ArrayConcat => {
                let rtfn = if op == Builtin::ArrayFromList {
                    Rt::ArrayFromList
                } else {
                    Rt::ArrayConcat
                };
                let desc = self.array_desc_for(cx, dst.map(|d| f.vars[d].ty));
                self.ext_word(cx, rtfn, vec![v(a[0]), desc])
            }
            Builtin::ArrayFill => {
                let array_ty = dst.map(|d| f.vars[d].ty);
                let desc = self.array_desc_for(cx, array_ty);
                let form = array_ty
                    .map(|ty| self.array_element_form(ty))
                    .unwrap_or(ArrayElementForm::Word { refs: false });
                match form {
                    ArrayElementForm::Inline(_) => {
                        let value_ptr = match args {
                            [value, _] => self.operand_bytes_pointer(cx, value),
                            _ => cx.fb.null(),
                        };
                        let count = if args.len() == 2 { a[1] } else { a[0] };
                        self.ext_word(cx, Rt::ArrayFillAgg, vec![v(value_ptr), v(count), desc])
                    }
                    ArrayElementForm::Word { .. } => {
                        let w = match args {
                            [value, _] => self.word(cx, value),
                            _ => cx.fb.i64(0),
                        };
                        let count = if args.len() == 2 { a[1] } else { a[0] };
                        self.ext_word(cx, Rt::ArrayFill, vec![v(w), v(count), desc])
                    }
                }
            }
            Builtin::ArrayToList => match self.array_element_form_of_operand(f, &args[0]) {
                ArrayElementForm::Inline(layout) => {
                    let elem = self.array_elem_desc_value(cx, &layout);
                    self.ext_word(cx, Rt::ArrayToListAgg, vec![v(a[0]), elem])
                }
                ArrayElementForm::Word { .. } => self.ext_word(cx, Rt::ArrayToList, vec![v(a[0])]),
            },
            Builtin::ArraySize => named(self, cx, Rt::ArraySize),
            Builtin::ArrayGet => match self.array_element_form_of_operand(f, &args[0]) {
                ArrayElementForm::Inline(layout) => {
                    let elem = self.array_elem_desc_value(cx, &layout);
                    self.ext_word(cx, Rt::ArrayGetAgg, vec![v(a[0]), v(a[1]), elem])
                }
                ArrayElementForm::Word { .. } => {
                    self.ext_word(cx, Rt::ArrayGet, vec![v(a[0]), v(a[1])])
                }
            },
            Builtin::ArrayGetOr => match self.array_element_form_of_operand(f, &args[0]) {
                ArrayElementForm::Inline(layout) => {
                    if let Some(d) = dst {
                        self.array_get_or_inline(cx, d, &layout, args);
                    }
                    return;
                }
                ArrayElementForm::Word { .. } => {
                    let refs = self.elem_refs(cx, &args[0]);
                    let d = self.word(cx, &args[2]);
                    let r =
                        self.ext_word(cx, Rt::ArrayGetOr, vec![v(a[0]), v(a[1]), v(refs), v(d)]);
                    let repr = dst.map(|d| f.vars[d].repr).unwrap_or(Repr::I64);
                    self.bits_to_repr(cx, repr, r)
                }
            },
            Builtin::ArrayLoadUnchecked => match self.array_element_form_of_operand(f, &args[0]) {
                ArrayElementForm::Inline(layout) => {
                    if let Some(d) = dst {
                        self.array_load_unchecked_inline(cx, d, &layout, args);
                    }
                    return;
                }
                ArrayElementForm::Word { .. } => {
                    let refs = self.elem_refs(cx, &args[0]);
                    let r =
                        self.ext_word(cx, Rt::ArrayLoadUnchecked, vec![v(a[0]), v(a[1]), v(refs)]);
                    let repr = dst.map(|d| f.vars[d].repr).unwrap_or(Repr::I64);
                    self.bits_to_repr(cx, repr, r)
                }
            },
            Builtin::ArrayStoreUnchecked => {
                let array_ty = Self::operand_ty(f, &args[0]);
                match self.array_element_form(array_ty) {
                    ArrayElementForm::Inline(layout) => {
                        let arr = self.operand_value(cx, &args[0]);
                        let idx64 = cx.fb.convert(Scalar::I64, v(a[1]));
                        let ptr = self.array_elem_ptr(cx, v(arr), idx64, layout.size as u32);
                        self.store_operand_bytes(cx, &layout, &args[2], ptr);
                        match dst {
                            Some(d) => self.copy_to(cx, d, v(arr)),
                            None => self.ext_void(cx, Rt::Drop, vec![v(arr)]),
                        }
                        return;
                    }
                    ArrayElementForm::Word { .. } => {
                        let w = self.word(cx, &args[2]);
                        let idx = cx.fb.convert(Scalar::I64, v(a[1]));
                        let p = self.array_elem_ptr(cx, v(a[0]), idx, 8);
                        cx.fb.store_with(
                            Scalar::I64,
                            v(p),
                            0,
                            v(w),
                            StoreMeta::tagged(TbaaTag::HeapSlot),
                        );
                        match dst {
                            Some(d) => self.copy_to(cx, d, v(a[0])),
                            None => self.ext_void(cx, Rt::Drop, vec![v(a[0])]),
                        }
                        return;
                    }
                }
            }
            Builtin::ArraySet => {
                let array_ty = Self::operand_ty(f, &args[0]);
                match self.array_element_form(array_ty) {
                    ArrayElementForm::Inline(layout) => {
                        let arr = self.operand_value(cx, &args[0]);
                        let idx = a[1];
                        let owned = self.ext_word(cx, Rt::ArrayOwnedAt, vec![v(arr), v(idx)]);
                        let zero = cx.fb.i32(0);
                        let cond = cx.fb.cmp(CmpOp::Ne, Scalar::I32, v(owned), v(zero));
                        let fast_b = cx.fb.block();
                        let slow_b = cx.fb.block();
                        let end_b = cx.fb.block();
                        cx.fb.br_if_weighted(v(cond), fast_b, slow_b, SLOW_ELSE);
                        cx.fb.at(fast_b);
                        let idx64 = cx.fb.convert(Scalar::I64, v(idx));
                        let ptr = self.array_elem_ptr(cx, v(arr), idx64, layout.size as u32);
                        self.store_operand_bytes(cx, &layout, &args[2], ptr);
                        match dst {
                            Some(d) => self.copy_to(cx, d, v(arr)),
                            None => self.ext_void(cx, Rt::Drop, vec![v(arr)]),
                        }
                        cx.fb.br(end_b);
                        cx.fb.at(slow_b);
                        let value_ptr = self.operand_bytes_pointer(cx, &args[2]);
                        let slow =
                            self.ext_word(cx, Rt::ArraySetAgg, vec![v(arr), v(idx), v(value_ptr)]);
                        match dst {
                            Some(d) => self.copy_to(cx, d, v(slow)),
                            None => self.ext_void(cx, Rt::Drop, vec![v(slow)]),
                        }
                        cx.fb.br(end_b);
                        cx.fb.at(end_b);
                        return;
                    }
                    ArrayElementForm::Word { refs } => {
                        let w = match args.get(2) {
                            Some(value) => self.word(cx, value),
                            None => cx.fb.i64(0),
                        };
                        match dst {
                            Some(d) if !refs => {
                                let owned =
                                    self.ext_word(cx, Rt::ArrayOwnedAt, vec![v(a[0]), v(a[1])]);
                                let zero = cx.fb.i32(0);
                                let cond = cx.fb.cmp(CmpOp::Ne, Scalar::I32, v(owned), v(zero));
                                let fast_b = cx.fb.block();
                                let slow_b = cx.fb.block();
                                let end_b = cx.fb.block();
                                cx.fb.br_if_weighted(v(cond), fast_b, slow_b, SLOW_ELSE);
                                cx.fb.at(fast_b);
                                let idx = cx.fb.convert(Scalar::I64, v(a[1]));
                                let p = self.array_elem_ptr(cx, v(a[0]), idx, 8);
                                cx.fb.store_with(
                                    Scalar::I64,
                                    v(p),
                                    0,
                                    v(w),
                                    StoreMeta::tagged(TbaaTag::HeapSlot),
                                );
                                cx.fb.assign(cx.v(d), v(a[0]));
                                cx.fb.br(end_b);
                                // `em_array_set` consumes the array; calling it before the branch
                                // would free the array that the in-place fast path is about to
                                // write into.
                                cx.fb.at(slow_b);
                                let slow =
                                    self.ext_word(cx, Rt::ArraySet, vec![v(a[0]), v(a[1]), v(w)]);
                                cx.fb.assign(cx.v(d), v(slow));
                                cx.fb.br(end_b);
                                cx.fb.at(end_b);
                            }
                            Some(d) => {
                                let slow =
                                    self.ext_word(cx, Rt::ArraySet, vec![v(a[0]), v(a[1]), v(w)]);
                                cx.fb.assign(cx.v(d), v(slow));
                            }
                            None => {
                                // `ArraySet` consumes the input array and returns a new owner;
                                // without a destination the result must be released here.
                                let slow =
                                    self.ext_word(cx, Rt::ArraySet, vec![v(a[0]), v(a[1]), v(w)]);
                                self.ext_void(cx, Rt::Drop, vec![v(slow)]);
                            }
                        }
                        return;
                    }
                }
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
                let form = self.array_element_form(f.vars[d].ty);
                let desc = self.array_desc_for(cx, Some(f.vars[d].ty));
                let count = self.ext_word(cx, Rt::RangeSize, vec![v(a[0]), v(a[1])]);
                let arr = self.ext_word(cx, Rt::ArrayNew, vec![v(count), desc]);
                cx.fb.assign(cx.v(d), v(arr));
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
                let fnptr = self.ext_word(cx, Rt::ClosureFn, vec![v(fun)]);
                let call_sig = Sig::new([Ty::Ptr, Ty::I32], self.nir_ty(elem_ty));
                let r = cx.fb.local(call_sig.ret);
                cx.fb.call(
                    vec![r],
                    Callee::Indirect(v(fnptr)),
                    call_sig,
                    vec![v(fun), v(arg)],
                );
                match form {
                    ArrayElementForm::Inline(layout) => {
                        if let Some(Ty::Agg(id)) = cx.fb.local_ty(r) {
                            let ptr = self.array_elem_ptr(cx, v(arr), i, layout.size as u32);
                            self.store_agg_bytes(cx, id, r, ptr, TbaaTag::HeapSlot);
                            self.array_map_range_after_store(cx, arr, i, head, end_b);
                        } else {
                            // A boxed element result: check the defect before touching it, copy
                            // its slots into the inline element, and release the box.
                            let g = self.global(cx, Rg::Defect);
                            let def = cx.fb.load_with(
                                Scalar::Ptr,
                                v(g),
                                0,
                                LoadMeta::tagged(TbaaTag::MutableGlobal),
                            );
                            let null = cx.fb.null();
                            let is_def = cx.fb.cmp(CmpOp::Ne, Scalar::Ptr, v(def), v(null));
                            let defect_b = cx.fb.block();
                            let next_b = cx.fb.block();
                            cx.fb.br_if_weighted(v(is_def), defect_b, next_b, COLD_THEN);
                            cx.fb.at(defect_b);
                            cx.fb.store_with(
                                Scalar::I64,
                                v(arr),
                                layout::slot_offset(0),
                                v(i),
                                StoreMeta::tagged(TbaaTag::HeapSlot),
                            );
                            self.ext_void(cx, Rt::Drop, vec![v(arr)]);
                            cx.fb.br(end_b);
                            cx.fb.at(next_b);
                            let ptr = self.array_elem_ptr(cx, v(arr), i, layout.size as u32);
                            let payload = self.box_payload(cx, r);
                            self.copy_words(cx, payload, 0, ptr, 0, layout.slots());
                            self.ext_void(cx, Rt::Drop, vec![v(r)]);
                            let one = cx.fb.i64(1);
                            let next = cx.fb.int_bin(IntBinOp::Add, Scalar::I64, v(i), v(one));
                            cx.fb.assign(i, v(next));
                            cx.fb.br(head);
                        }
                    }
                    ArrayElementForm::Word { .. } => {
                        if elem_repr != Repr::Void {
                            let w = self.repr_to_word(cx, elem_repr, r);
                            let p = self.array_elem_ptr(cx, v(arr), i, 8);
                            cx.fb.store_with(
                                Scalar::I64,
                                v(p),
                                0,
                                v(w),
                                StoreMeta::tagged(TbaaTag::HeapSlot),
                            );
                        }
                        self.array_map_range_after_store(cx, arr, i, head, end_b);
                    }
                }
                cx.fb.at(end_b);
                return;
            }
            Builtin::ArraySlice => named(self, cx, Rt::ArraySlice),
            Builtin::IntToString => named(self, cx, Rt::IntToString),
            Builtin::IntParse => named(self, cx, Rt::IntParse),
            Builtin::IntCheckedAdd => named(self, cx, Rt::IntCheckedAdd),
            Builtin::IntCheckedSub => named(self, cx, Rt::IntCheckedSub),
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
                let r = named(self, cx, Rt::Ishl);
                self.mask_u8(cx, r, true)
            }
            Builtin::IntShiftLeft | Builtin::UIntShiftLeft => named(self, cx, Rt::Ishl),
            Builtin::IntShiftRight => named(self, cx, Rt::Ishr),
            Builtin::IntShiftRightUnsigned | Builtin::UIntShiftRight | Builtin::UInt8ShiftRight => {
                named(self, cx, Rt::Iushr)
            }
            Builtin::Int64ShiftLeft | Builtin::UInt64ShiftLeft => named(self, cx, Rt::Lshl),
            Builtin::Int64ShiftRight => named(self, cx, Rt::Lshr),
            Builtin::Int64ShiftRightUnsigned | Builtin::UInt64ShiftRight => {
                named(self, cx, Rt::Lushr)
            }
            // The builder `convert` zero-extends, so sign extension goes through the fixed
            // runtime shim.
            Builtin::Int64FromInt => self.ext_word(cx, Rt::I32ToI64, vec![v(a[0])]),
            Builtin::Int64ToString => named(self, cx, Rt::Int64ToString),
            Builtin::Int64ToInt => cx.fb.convert(Scalar::I32, v(a[0])),
            Builtin::Int64CheckedAdd => named(self, cx, Rt::Int64CheckedAdd),
            Builtin::Int64CheckedSub => named(self, cx, Rt::Int64CheckedSub),
            Builtin::UInt8ToInt
            | Builtin::UIntFromIntBits
            | Builtin::UIntToIntBits
            | Builtin::UInt64FromInt64Bits
            | Builtin::UInt64ToInt64Bits => a[0],
            Builtin::UInt8FromInt => {
                let z = cx.fb.i32(0);
                let max = cx.fb.i32(255);
                self.ext_word(cx, Rt::IntInRange, vec![v(a[0]), v(z), v(max)])
            }
            Builtin::UInt8FromIntBits => {
                let mask = cx.fb.i32(0xFF);
                cx.fb
                    .int_bin(IntBinOp::BitAnd, Scalar::I32, v(a[0]), v(mask))
            }
            Builtin::UInt8ToString => named(self, cx, Rt::IntToString),
            Builtin::UInt8Parse => {
                let max = cx.fb.i32(255);
                self.ext_word(cx, Rt::UintParse, vec![v(a[0]), v(max)])
            }
            Builtin::UInt8CheckedAdd => named(self, cx, Rt::Uint8CheckedAdd),
            Builtin::UInt8CheckedSub | Builtin::UIntCheckedSub => {
                named(self, cx, Rt::UintCheckedSub)
            }
            Builtin::UIntToInt64 | Builtin::UInt64FromUInt => cx.fb.convert(Scalar::I64, v(a[0])),
            Builtin::UIntFromInt64 => {
                let z = cx.fb.i64(0);
                let max = cx.fb.i64(4294967295);
                self.ext_word(cx, Rt::Int64ToUintInRange, vec![v(a[0]), v(z), v(max)])
            }
            Builtin::UIntToString => named(self, cx, Rt::UintToString),
            Builtin::UIntParse => {
                let max = cx.fb.i32(-1);
                self.ext_word(cx, Rt::UintParse, vec![v(a[0]), v(max)])
            }
            Builtin::UIntCheckedAdd => named(self, cx, Rt::UintCheckedAdd),
            Builtin::UInt64ToUInt => named(self, cx, Rt::Uint64ToUint),
            Builtin::UInt64FromInt64 | Builtin::UInt64ToInt64 => {
                named(self, cx, Rt::Int64IfNonnegative)
            }
            Builtin::UInt64ToString => named(self, cx, Rt::Uint64ToString),
            Builtin::UInt64Parse => named(self, cx, Rt::Uint64Parse),
            Builtin::UInt64CheckedAdd => named(self, cx, Rt::Uint64CheckedAdd),
            Builtin::UInt64CheckedSub => named(self, cx, Rt::Uint64CheckedSub),
            Builtin::FloatToString => named(self, cx, Rt::FloatToString),
            Builtin::FloatFromInt => cx.fb.convert(Scalar::F64, v(a[0])),
            Builtin::FloatParse => named(self, cx, Rt::FloatParse),
            Builtin::FloatFloor => named(self, cx, Rt::FloatFloor),
            Builtin::FloatCeil => named(self, cx, Rt::FloatCeil),
            Builtin::FloatRound => named(self, cx, Rt::FloatRound),
            Builtin::FloatTruncate => named(self, cx, Rt::FloatTruncate),
            Builtin::CellNew => {
                let Some(d) = dst else { return };
                let content = args
                    .first()
                    .map_or(Repr::Void, |o| Self::operand_repr(f, o));
                let w = match args.first() {
                    Some(o) => self.word(cx, o),
                    None => cx.fb.i64(0),
                };
                let desc_g = self.runtime_global(if content == Repr::Ref {
                    Rg::DescCellRef
                } else {
                    Rg::DescCellVal
                });
                let desc_v = Value::Local(cx.fb.data(desc_g));
                let one = cx.fb.i64(1);
                let cell = self.ext_word(cx, Rt::Alloc, vec![desc_v, v(one)]);
                cx.fb.store_with(
                    Scalar::I64,
                    v(cell),
                    layout::slot_offset(0),
                    v(w),
                    StoreMeta::tagged(TbaaTag::HeapSlot),
                );
                cx.fb.assign(cx.v(d), v(cell));
                return;
            }
            Builtin::CellGet => {
                let Some(d) = dst else { return };
                let repr = f.vars[d].repr;
                let l = self.load(cx, repr, v(a[0]), layout::slot_offset(0));
                if repr == Repr::Ref {
                    self.ext_void(cx, Rt::Dup, vec![v(l)]);
                }
                l
            }
            Builtin::CellSet => {
                let Some(value) = args.get(1) else { return };
                match Self::operand_repr(f, value) {
                    Repr::Ref => {
                        let old = cx.fb.load_with(
                            Scalar::Ptr,
                            v(a[0]),
                            layout::slot_offset(0),
                            LoadMeta::tagged(TbaaTag::HeapSlot),
                        );
                        let w = self.word(cx, value);
                        cx.fb.store_with(
                            Scalar::I64,
                            v(a[0]),
                            layout::slot_offset(0),
                            v(w),
                            StoreMeta::tagged(TbaaTag::HeapSlot),
                        );
                        self.ext_void(cx, Rt::Drop, vec![v(old)]);
                    }
                    Repr::Void => {}
                    _ => {
                        let w = self.word(cx, value);
                        cx.fb.store_with(
                            Scalar::I64,
                            v(a[0]),
                            layout::slot_offset(0),
                            v(w),
                            StoreMeta::tagged(TbaaTag::HeapSlot),
                        );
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
            cx.fb.assign(cx.v(d), v(out));
        }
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

    fn mask_u8(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, r: LocalId, mask: bool) -> LocalId {
        if mask {
            let m = cx.fb.i32(0xFF);
            cx.fb.int_bin(IntBinOp::BitAnd, Scalar::I32, r, m)
        } else {
            r
        }
    }

    /// Whether an array's elements are references, from the shared element form.
    fn elem_is_ref(&self, f: &emela_lir::Function, arr: &Operand) -> bool {
        self.array_element_form_of_operand(f, arr).refs()
    }

    /// The element-is-reference flag as an `i32` argument of the runtime helpers.
    fn elem_refs(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, arr: &Operand) -> LocalId {
        let refs = self.elem_is_ref(cx.f, arr);
        cx.fb.i32(i32::from(refs))
    }

    fn repr_to_word(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, repr: Repr, l: LocalId) -> LocalId {
        if let Some(Ty::Agg(id)) = cx.fb.local_ty(l) {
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

    fn bits_to_repr(&mut self, cx: &mut Cx<'_, 'ctx, 'v, 'm>, repr: Repr, l: LocalId) -> LocalId {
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
