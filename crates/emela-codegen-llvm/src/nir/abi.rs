//! The ABI of the fixed C runtime (`emela_runtime.h`) and of host C functions.
//!
//! This is a typed catalogue of C-ABI signatures, not an IR: every runtime call names a
//! [`RuntimeFn`] or [`RuntimeGlobal`] variant, and the LLVM lowering resolves the hot-path
//! `em_nrt_*` entry points to the private LLVM IR shims of `rt_shims.ll` through
//! [`RuntimeFn::shim`] instead of matching their names as strings.
//!
//! `em_word` is represented as `I64` (the bit pattern of its 8-byte union), and `em_bytes` as
//! `Pair` (two integer registers on x86-64 SysV).

use crate::nir::{ExternId, Module, Sig, Ty};
use Ty::*;
use emela_core::{External, HostModule, HostRef, Type, TypeId};
use emela_lir::{Repr, repr_of};

macro_rules! runtime_fns {
    ($(
        $variant:ident => ($name:literal, $shim:expr, $sig:expr)
    ),* $(,)?) => {
        /// A runtime function of the fixed C runtime or a hot-path shimmed helper.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum RuntimeFn {
            $( $variant, )*
        }

        impl RuntimeFn {
            /// The C symbol name of this function.
            pub const fn name(self) -> &'static str {
                match self {
                    $( Self::$variant => $name, )*
                }
            }

            /// The private LLVM shim that implements a hot-path entry point, if any.
            pub const fn shim(self) -> Option<&'static str> {
                match self {
                    $( Self::$variant => $shim, )*
                }
            }

            /// The C-ABI signature of this function.
            pub fn sig(self) -> Sig {
                match self {
                    $( Self::$variant => $sig, )*
                }
            }
        }
    };
}

runtime_fns! {
    Dup => ("em_nrt_dup", Some("emela_rt_dup"), Sig::new([Ptr], Void)),
    Drop => ("em_nrt_drop", Some("emela_rt_drop"), Sig::new([Ptr], Void)),
    DropBlock => ("em_nrt_drop_block", Some("emela_rt_drop_block"), Sig::new([Ptr], Void)),
    DropShared => ("em_nrt_drop_shared", Some("emela_rt_drop_shared"), Sig::new([Ptr], Void)),
    Alloc => ("em_nrt_alloc", Some("emela_rt_alloc"), Sig::new([Ptr, I64], Ptr)),
    AllocIn => ("em_nrt_alloc_in", Some("emela_rt_alloc_in"), Sig::new([Ptr, Ptr, I64], Ptr)),
    Unique => ("em_nrt_unique", Some("emela_rt_unique"), Sig::new([Ptr], I32)),
    Tag => ("em_nrt_tag", Some("emela_rt_tag"), Sig::new([Ptr], I32)),
    CellFree => ("em_nrt_cell_free", Some("emela_rt_cell_free"), Sig::new([Ptr, I64], Void)),
    CellDrop => ("em_nrt_cell_drop", Some("emela_rt_cell_drop"), Sig::new([Ptr, I64], Void)),
    ConstEnterPair => ("em_nrt_const_enter_pair", Some("emela_rt_const_enter_pair"), Sig::new([Ptr], Pair)),
    IsError => ("em_nrt_is_error", Some("emela_rt_is_error"), Sig::new([Ptr, I32], I32)),
    ClosureFn => ("em_nrt_closure_fn", Some("emela_rt_closure_fn"), Sig::new([Ptr], Ptr)),
    ConsIn => ("em_nrt_cons_in", Some("emela_rt_cons_in"), Sig::new([Ptr, I64, I32, Ptr], Ptr)),
    Cons => ("em_nrt_cons", Some("emela_rt_cons"), Sig::new([I64, I32, Ptr], Ptr)),
    EvSet => ("em_nrt_ev_set", Some("emela_rt_ev_set"), Sig::new([Ptr, I64, I64, I32, Ptr], Void)),
    HostGet => ("em_nrt_host_get", Some("emela_rt_host_get"), Sig::new([Ptr], Ptr)),
    Suspending => ("em_nrt_suspending", Some("emela_rt_suspending"), Sig::new([], I32)),
    ConstRelease => ("em_const_release", None, Sig::new([Ptr], Void)),
    FrameFree => ("em_frame_free", None, Sig::new([Ptr], Void)),
    FramePush => ("em_frame_push", None, Sig::new([Ptr], Void)),
    Unreachable => ("em_unreachable", None, Sig::new([], Void)),
    Hold => ("em_hold", None, Sig::new([], Void)),
    Unhold => ("em_unhold", None, Sig::new([], Void)),
    Point => ("em_point", None, Sig::new([], Void)),
    Exit => ("em_exit", None, Sig::new([Ptr], I32)),
    ConstLeave => ("em_const_leave", None, Sig::new([Ptr, I64], Void)),
    FrameNew => ("em_frame_new", None, Sig::new([Ptr, Ptr, I32, I64], Ptr)),
    Raise => ("em_raise", None, Sig::new([Ptr], Void)),
    RaiseCstr => ("em_raise_cstr", None, Sig::new([Ptr], Void)),
    DefectResume => ("em_defect_resume", None, Sig::new([Ptr], Void)),
    ReleaseRaised => ("em_release_raised", None, Sig::new([Ptr], Void)),
    RaiseAt => ("em_raise_at", None, Sig::new([Ptr, Ptr], Void)),
    ReleaseFailed => ("em_release_failed", None, Sig::new([Ptr, Ptr], Void)),
    Released => ("em_released", None, Sig::new([Ptr, Ptr], Void)),
    DefectTake => ("em_defect_take", None, Sig::new([], Ptr)),
    KernelInterruption => ("em_kernel_interruption", None, Sig::new([], Ptr)),
    KernelCode => ("em_kernel_code", None, Sig::new([Ptr], Ptr)),
    TaskEnd => ("em_task_end", None, Sig::new([Ptr], I64)),
    EvNew => ("em_ev_new", None, Sig::new([Ptr, I64], Ptr)),
    EvLookup => ("em_ev_lookup", None, Sig::new([Ptr, I32], Ptr)),
    Box => ("em_box", None, Sig::new([I64], Ptr)),
    HostBox => ("em_host_box", None, Sig::new([Ptr], Ptr)),
    Idiv => ("em_nrt_idiv", Some("emela_rt_idiv"), Sig::new([I32, I32], I32)),
    Irem => ("em_nrt_irem", Some("emela_rt_irem"), Sig::new([I32, I32], I32)),
    I32ToI64 => ("em_nrt_i32_to_i64", Some("emela_rt_i32_to_i64"), Sig::new([I32], I64)),
    Ldiv => ("em_nrt_ldiv", Some("emela_rt_ldiv"), Sig::new([I64, I64], I64)),
    Lrem => ("em_nrt_lrem", Some("emela_rt_lrem"), Sig::new([I64, I64], I64)),
    Fmod => ("em_fmod", None, Sig::new([F64, F64], F64)),
    Ishl => ("em_ishl", None, Sig::new([I32, I32], I32)),
    Ishr => ("em_ishr", None, Sig::new([I32, I32], I32)),
    Iushr => ("em_iushr", None, Sig::new([I32, I32], I32)),
    Lshl => ("em_lshl", None, Sig::new([I64, I32], I64)),
    Lshr => ("em_lshr", None, Sig::new([I64, I32], I64)),
    Lushr => ("em_lushr", None, Sig::new([I64, I32], I64)),
    StrEq => ("em_str_eq", None, Sig::new([Ptr, Ptr], I32)),
    StrCmp => ("em_str_cmp", None, Sig::new([Ptr, Ptr], I32)),
    StringContains => ("em_string_contains", None, Sig::new([Ptr, Ptr], I32)),
    StringStartsWith => ("em_string_starts_with", None, Sig::new([Ptr, Ptr], I32)),
    StringEndsWith => ("em_string_ends_with", None, Sig::new([Ptr, Ptr], I32)),
    StringLength => ("em_string_length", None, Sig::new([Ptr], I32)),
    StringByteSize => ("em_string_byte_size", None, Sig::new([Ptr], I32)),
    BytesLen => ("em_bytes_len", None, Sig::new([Ptr], I64)),
    StringSplit => ("em_string_split", None, Sig::new([Ptr, Ptr], Ptr)),
    StringJoin => ("em_string_join", None, Sig::new([Ptr, Ptr], Ptr)),
    StringAppend => ("em_string_append", None, Sig::new([Ptr, Ptr], Ptr)),
    StringAppendOwned => ("em_string_append_owned", None, Sig::new([Ptr, Ptr], Ptr)),
    BytesGet => ("em_bytes_get", None, Sig::new([Ptr, I32], Ptr)),
    BytesSlice => ("em_bytes_slice", None, Sig::new([Ptr, I32, I32], Ptr)),
    StringChars => ("em_string_chars", None, Sig::new([Ptr], Ptr)),
    StringTrim => ("em_string_trim", None, Sig::new([Ptr], Ptr)),
    StringCodePoints => ("em_string_code_points", None, Sig::new([Ptr], Ptr)),
    StringAsciiLower => ("em_string_ascii_lower", None, Sig::new([Ptr], Ptr)),
    StringAsciiUpper => ("em_string_ascii_upper", None, Sig::new([Ptr], Ptr)),
    BytesFromList => ("em_bytes_from_list", None, Sig::new([Ptr], Ptr)),
    BytesToList => ("em_bytes_to_list", None, Sig::new([Ptr], Ptr)),
    BytesConcat => ("em_bytes_concat", None, Sig::new([Ptr], Ptr)),
    BytesSame => ("em_bytes_same", None, Sig::new([Ptr], Ptr)),
    IntParse => ("em_int_parse", None, Sig::new([Ptr], Ptr)),
    FloatParse => ("em_float_parse", None, Sig::new([Ptr], Ptr)),
    ShowString => ("em_show_string", None, Sig::new([Ptr], Ptr)),
    CauseToString => ("em_cause_to_string", None, Sig::new([Ptr], Ptr)),
    KernelLaunch => ("em_kernel_launch", None, Sig::new([Ptr], Ptr)),
    KernelLater => ("em_kernel_later", None, Sig::new([Ptr], Ptr)),
    StringFromCodePoint => ("em_string_from_code_point", None, Sig::new([I32], Ptr)),
    IntToString => ("em_int_to_string", None, Sig::new([I32], Ptr)),
    UintToString => ("em_uint_to_string", None, Sig::new([I32], Ptr)),
    Int64ToString => ("em_int64_to_string", None, Sig::new([I64], Ptr)),
    Uint64ToString => ("em_uint64_to_string", None, Sig::new([I64], Ptr)),
    Int64IfNonnegative => ("em_int64_if_nonnegative", None, Sig::new([I64], Ptr)),
    Uint64ToUint => ("em_uint64_to_uint", None, Sig::new([I64], Ptr)),
    Uint64Parse => ("em_uint64_parse", None, Sig::new([Ptr], Ptr)),
    IntCheckedAdd => ("em_int_checked_add", None, Sig::new([I32, I32], Ptr)),
    IntCheckedSub => ("em_int_checked_sub", None, Sig::new([I32, I32], Ptr)),
    Uint8CheckedAdd => ("em_uint8_checked_add", None, Sig::new([I32, I32], Ptr)),
    UintCheckedAdd => ("em_uint_checked_add", None, Sig::new([I32, I32], Ptr)),
    UintCheckedSub => ("em_uint_checked_sub", None, Sig::new([I32, I32], Ptr)),
    Int64CheckedAdd => ("em_int64_checked_add", None, Sig::new([I64, I64], Ptr)),
    Int64CheckedSub => ("em_int64_checked_sub", None, Sig::new([I64, I64], Ptr)),
    Uint64CheckedAdd => ("em_uint64_checked_add", None, Sig::new([I64, I64], Ptr)),
    Uint64CheckedSub => ("em_uint64_checked_sub", None, Sig::new([I64, I64], Ptr)),
    FloatToString => ("em_float_to_string", None, Sig::new([F64], Ptr)),
    DebugPrint => ("em_debug_print", None, Sig::new([Ptr], Void)),
    StringConcat => ("em_string_concat", None, Sig::new([Ptr, I64], Ptr)),
    UintParse => ("em_uint_parse", None, Sig::new([Ptr, I32], Ptr)),
    IntInRange => ("em_int_in_range", None, Sig::new([I32, I32, I32], Ptr)),
    Int64ToUintInRange => ("em_int64_to_uint_in_range", None, Sig::new([I64, I64, I64], Ptr)),
    BytesGetOr => ("em_nrt_bytes_get_or", Some("emela_rt_bytes_get_or"), Sig::new([Ptr, I32, I32], I32)),
    BytesData => ("em_bytes_data", None, Sig::new([Ptr], Ptr)),
    Cstr => ("em_cstr", None, Sig::new([Ptr], Ptr)),
    FromHostString => ("em_from_host_string", None, Sig::new([Ptr, Ptr], Ptr)),
    FromExportString => ("em_from_export_string", None, Sig::new([Ptr, Ptr], Ptr)),
    FromExportBytes => ("em_from_export_bytes", None, Sig::new([Ptr, I64, Ptr], Ptr)),
    ToExportString => ("em_to_export_string", None, Sig::new([Ptr], Ptr)),
    ToExportBytes => ("em_to_export_bytes", None, Sig::new([Ptr], Pair)),
    FromHostBytes => ("em_from_host_bytes", None, Sig::new([I64, I64, Ptr], Ptr)),
    ArrayFromList => ("em_array_from_list", None, Sig::new([Ptr, Ptr], Ptr)),
    ArrayConcat => ("em_array_concat", None, Sig::new([Ptr, Ptr], Ptr)),
    ArrayFill => ("em_array_fill", None, Sig::new([I64, I32, Ptr], Ptr)),
    ArrayFillAgg => ("em_array_fill_agg", None, Sig::new([Ptr, I32, Ptr], Ptr)),
    ArrayNew => ("em_array_new", None, Sig::new([I64, Ptr], Ptr)),
    ArrayToList => ("em_array_to_list", None, Sig::new([Ptr], Ptr)),
    ArrayToListAgg => ("em_array_to_list_agg", None, Sig::new([Ptr, Ptr], Ptr)),
    ArrayGet => ("em_array_get", None, Sig::new([Ptr, I32], Ptr)),
    ArrayGetAgg => ("em_array_get_agg", None, Sig::new([Ptr, I32, Ptr], Ptr)),
    ArraySlice => ("em_array_slice", None, Sig::new([Ptr, I32, I32], Ptr)),
    ArraySet => ("em_array_set", None, Sig::new([Ptr, I32, I64], Ptr)),
    ArraySetAgg => ("em_array_set_agg", None, Sig::new([Ptr, I32, Ptr], Ptr)),
    ArrayGetOrAgg => ("em_array_get_or_agg", None, Sig::new([Ptr, I32, Ptr, Ptr], Void)),
    ArrayLoadUncheckedAgg => ("em_array_load_unchecked_agg", None, Sig::new([Ptr, I32, Ptr], Void)),
    BoxValue => ("em_box_value", None, Sig::new([Ptr, Ptr], Ptr)),
    ArrayOwn => ("em_nrt_array_own", Some("emela_rt_array_own"), Sig::new([Ptr], Ptr)),
    ArraySize => ("em_nrt_array_size", Some("emela_rt_array_size"), Sig::new([Ptr], I32)),
    ArrayGetOr => ("em_nrt_array_get_or", Some("emela_rt_array_get_or"), Sig::new([Ptr, I32, I32, I64], I64)),
    ArrayLoadUnchecked => ("em_nrt_array_load_unchecked", Some("emela_rt_array_load_unchecked"), Sig::new([Ptr, I32, I32], I64)),
    ArrayOwnedAt => ("em_nrt_array_owned_at", Some("emela_rt_array_owned_at"), Sig::new([Ptr, I32], I32)),
    RangeSize => ("em_nrt_range_size", Some("emela_rt_range_size"), Sig::new([I32, I32], I64)),
    FloatFloor => ("em_nrt_float_floor", Some("emela_rt_float_floor"), Sig::new([F64], I32)),
    FloatCeil => ("em_float_ceil", None, Sig::new([F64], I32)),
    FloatRound => ("em_float_round", None, Sig::new([F64], I32)),
    FloatTruncate => ("em_float_truncate", None, Sig::new([F64], I32)),
    CauseKind => ("em_cause_kind", None, Sig::new([Ptr], I32)),
    KernelIsInterruption => ("em_kernel_is_interruption", None, Sig::new([Ptr], I32)),
    CauseRaise => ("em_cause_raise", None, Sig::new([Ptr], Void)),
    KernelRunCode => ("em_kernel_run_code", None, Sig::new([Ptr], Void)),
    KernelEnter => ("em_kernel_enter", None, Sig::new([Ptr], Void)),
    KernelCancel => ("em_kernel_cancel", None, Sig::new([Ptr], Void)),
    KernelStop => ("em_kernel_stop", None, Sig::new([], Void)),
    TestStart => ("em_test_start", None, Sig::new([], Void)),
    TestDone => ("em_test_done", None, Sig::new([], Void)),
    ExportLeave => ("em_export_leave", None, Sig::new([], Void)),
    ExportEnter => ("em_export_enter", None, Sig::new([Ptr], Void)),
    KernelAddNote => ("em_kernel_add_note", None, Sig::new([Ptr, Ptr], Void)),
    KernelWhenDone => ("em_kernel_when_done", None, Sig::new([Ptr, Ptr], Void)),
    KernelMarks => ("em_kernel_marks", None, Sig::new([Ptr, Ptr], Ptr)),
    Start => ("em_start", None, Sig::new([I32, Ptr], Void)),
    Run => ("em_run", None, Sig::new([Ptr, I32, I32], Void)),
    TestResult => ("em_test_result", None, Sig::new([Ptr], Void)),
    TaskNew => ("em_task_new", None, Sig::new([I32, Ptr], Ptr)),
    KernelCapture => ("em_kernel_capture", None, Sig::new([Ptr, I32], Ptr)),
    TaskKeep => ("em_task_keep", None, Sig::new([Ptr, Ptr], Void)),
}

macro_rules! runtime_globals {
    ($( $variant:ident => $name:literal ),* $(,)?) => {
        /// A global runtime symbol whose address the generated code may take.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum RuntimeGlobal {
            $( $variant, )*
        }

        impl RuntimeGlobal {
            /// The C symbol name of this global.
            pub const fn name(self) -> &'static str {
                match self {
                    $( Self::$variant => $name, )*
                }
            }
        }
    };
}

runtime_globals! {
    Defect => "em_defect",
    Failure => "em_failure",
    DescArrayRef => "em_desc_array_ref",
    DescArrayVal => "em_desc_array_val",
    DescCellRef => "em_desc_cell_ref",
    DescCellVal => "em_desc_cell_val",
}

/// Declares a runtime function in `m` (deduplicated by symbol name).
pub fn declare(m: &mut Module, f: RuntimeFn) -> ExternId {
    m.declare_runtime(f.name(), f.sig(), f.shim())
}

/// Declares a global runtime symbol whose address the module takes.
pub fn declare_global(m: &mut Module, g: RuntimeGlobal) -> ExternId {
    m.declare_runtime(g.name(), Sig::new([], Ty::Void), None)
}

#[derive(Debug, Clone, Copy)]
pub struct CHostTy {
    pub params: &'static [Ty],
    pub ret: Ty,
    /// How the NIR value's bits map to the host C parameter (and back for the result).
    pub bits: Bits,
    /// The `EM_HOST_*` kind for `suspend fn` tasks.
    pub task_kind: i32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Bits {
    Direct,
    Bool,
    String,
    Bytes,
    Handle,
}

pub fn c_ty(core: &emela_core::Module, ty: TypeId) -> Option<CHostTy> {
    use Ty::*;
    Some(match core.ty(ty) {
        Type::Int => CHostTy {
            params: &[I32],
            ret: I32,
            bits: Bits::Direct,
            task_kind: emela_runtime_c::abi::EM_HOST_INT,
        },
        Type::Int64 => CHostTy {
            params: &[I64],
            ret: I64,
            bits: Bits::Direct,
            task_kind: emela_runtime_c::abi::EM_HOST_INT64,
        },
        // `task_kind` is an `EM_HOST_*` constant (`emela_runtime.h`), not an `EM_REPR_*` code.
        Type::UInt8 => CHostTy {
            params: &[I32],
            ret: I32,
            bits: Bits::Direct,
            task_kind: emela_runtime_c::abi::EM_HOST_UINT8,
        },
        Type::UInt => CHostTy {
            params: &[I32],
            ret: I32,
            bits: Bits::Direct,
            task_kind: emela_runtime_c::abi::EM_HOST_UINT,
        },
        Type::UInt64 => CHostTy {
            params: &[I64],
            ret: I64,
            bits: Bits::Direct,
            task_kind: emela_runtime_c::abi::EM_HOST_UINT64,
        },
        Type::Float => CHostTy {
            params: &[F64],
            ret: F64,
            bits: Bits::Direct,
            task_kind: emela_runtime_c::abi::EM_HOST_FLOAT,
        },
        Type::Bool => CHostTy {
            params: &[I32],
            ret: I32,
            bits: Bits::Bool,
            task_kind: emela_runtime_c::abi::EM_HOST_BOOL,
        },
        Type::String => CHostTy {
            params: &[Ptr],
            ret: Ptr,
            bits: Bits::String,
            task_kind: emela_runtime_c::abi::EM_HOST_STRING,
        },
        Type::Bytes => CHostTy {
            params: &[Ptr, I64],
            ret: Ty::Pair,
            bits: Bits::Bytes,
            task_kind: emela_runtime_c::abi::EM_HOST_BYTES,
        },
        Type::Unit | Type::Never => CHostTy {
            params: &[],
            ret: Void,
            bits: Bits::Direct,
            task_kind: emela_runtime_c::abi::EM_HOST_UNIT,
        },
        Type::Enum(id, _) if core.enums[*id].external => CHostTy {
            params: &[Ptr],
            ret: Ptr,
            bits: Bits::Handle,
            task_kind: emela_runtime_c::abi::EM_HOST_HANDLE,
        },
        _ => return None,
    })
}

/// The NIR type of a LIR variable of Core type `ty`. With NIR's layout all non-scalar values are
/// heap references (`Ptr`); there is no by-value aggregate representation.
pub fn nir_ty(core: &emela_core::Module, ty: TypeId) -> Ty {
    match repr_of(core, ty) {
        Repr::I32 => Ty::I32,
        Repr::I64 => Ty::I64,
        Repr::F64 => Ty::F64,
        Repr::Ref => Ty::Ptr,
        Repr::Void => Ty::Void,
    }
}

/// The list of bundled / host C files referenced by an external binding.
pub fn host_files(_core: &emela_core::Module, ext: &External) -> (Vec<String>, Vec<String>) {
    let mut bundled = Vec::new();
    let mut files = Vec::new();
    if let Some(b) = ext.binding("c") {
        if let HostRef::Import { module, .. } = &b.host {
            match module {
                HostModule::Bundled(p) => bundled.push(p.clone()),
                HostModule::File(p) => files.push(p.clone()),
                HostModule::Named(_) => {}
            }
        }
    }
    (bundled, files)
}
