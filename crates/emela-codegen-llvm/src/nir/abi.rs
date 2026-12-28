//! The ABI of the fixed C runtime (`emela_runtime.h`) and of host C functions.
//!
//! This is a catalogue of C-ABI signatures, not an IR: the internal SSA IR calls these symbols
//! directly and the LLVM lowering resolves the `em_nrt_*` entry points to the private LLVM IR
//! shims of `rt_shims.ll` for the `static inline` helpers of the runtime header.
//!
//! `em_word` is represented as `I64` (the bit pattern of its 8-byte union), and `em_bytes` as
//! `Pair` (two integer registers on x86-64 SysV).

use crate::nir::{ExternId, Sig, Ty};
use emela_core::{External, HostModule, HostRef, Type, TypeId};
use emela_lir::{Repr, repr_of};

pub fn ext(m: &mut crate::nir::Module, name: &str) -> ExternId {
    use Ty::*;
    let sig = match name {
        // Reference counting and allocation.
        "em_nrt_dup" | "em_nrt_drop" | "em_nrt_drop_block" | "em_nrt_drop_shared" => {
            Sig::new([Ptr], Void)
        }
        "em_nrt_alloc" => Sig::new([Ptr, I64], Ptr),
        "em_nrt_alloc_in" => Sig::new([Ptr, Ptr, I64], Ptr),
        "em_nrt_unique" | "em_nrt_tag" => Sig::new([Ptr], I32),
        "em_nrt_cell_free" => Sig::new([Ptr, I64], Void),
        "em_nrt_cell_drop" => Sig::new([Ptr, I64], Void),
        "em_nrt_const_enter_pair" => Sig::new([Ptr], Pair),
        "em_nrt_is_error" => Sig::new([Ptr, I32], I32),
        "em_nrt_closure_fn" => Sig::new([Ptr], Ptr),
        "em_nrt_cons_in" => Sig::new([Ptr, I64, I32, Ptr], Ptr),
        "em_nrt_cons" => Sig::new([I64, I32, Ptr], Ptr),
        "em_nrt_ev_set" => Sig::new([Ptr, I64, I64, I32, Ptr], Void),
        "em_nrt_host_get" => Sig::new([Ptr], Ptr),
        "em_nrt_suspending" => Sig::new([], I32),
        "em_free" | "em_free_block" | "em_const_release" | "em_frame_free" | "em_frame_push" => {
            Sig::new([Ptr], Void)
        }
        "em_unreachable" | "em_hold" | "em_unhold" | "em_point" => Sig::new([], Void),
        "em_exit" => Sig::new([Ptr], I32),
        "em_alloc_slow" => Sig::new([Ptr, I64], Ptr),
        "em_const_enter_slow" => Sig::new([Ptr, Ptr], I32),
        "em_const_leave" => Sig::new([Ptr, I64], Void),
        "em_frame_new" => Sig::new([Ptr, Ptr, I32, I64], Ptr),
        "em_raise" | "em_raise_cstr" | "em_defect_resume" | "em_release_raised" => {
            Sig::new([Ptr], Void)
        }
        "em_raise_at" | "em_release_failed" => Sig::new([Ptr, Ptr], Void),
        "em_released" => Sig::new([Ptr, Ptr], Void),
        "em_defect_take" | "em_kernel_interruption" => Sig::new([], Ptr),
        "em_kernel_code" => Sig::new([Ptr], Ptr),
        "em_task_end" => Sig::new([Ptr], I64),
        // Evidence and boxing.
        "em_ev_new" => Sig::new([Ptr, I64], Ptr),
        "em_ev_lookup" => Sig::new([Ptr, I32], Ptr),
        "em_box" => Sig::new([I64], Ptr),
        "em_host_box" => Sig::new([Ptr], Ptr),
        // Wrapping integer arithmetic shims.
        "em_nrt_idiv" | "em_nrt_irem" => Sig::new([I32, I32], I32),
        "em_nrt_i32_to_i64" => Sig::new([I32], I64),
        "em_nrt_ldiv" | "em_nrt_lrem" => Sig::new([I64, I64], I64),
        "em_fmod" => Sig::new([F64, F64], F64),
        "em_ishl" | "em_ishr" | "em_iushr" => Sig::new([I32, I32], I32),
        "em_lshl" | "em_lshr" | "em_lushr" => Sig::new([I64, I32], I64),
        // Strings and bytes.
        "em_str_eq"
        | "em_str_cmp"
        | "em_string_contains"
        | "em_string_starts_with"
        | "em_string_ends_with" => Sig::new([Ptr, Ptr], I32),
        "em_string_length" | "em_string_byte_size" => Sig::new([Ptr], I32),
        "em_bytes_len" => Sig::new([Ptr], I64),
        "em_string_split" | "em_string_join" | "em_string_append" | "em_string_append_owned" => {
            Sig::new([Ptr, Ptr], Ptr)
        }
        "em_bytes_get" => Sig::new([Ptr, I32], Ptr),
        "em_bytes_slice" => Sig::new([Ptr, I32, I32], Ptr),
        "em_string_chars"
        | "em_string_trim"
        | "em_string_code_points"
        | "em_string_ascii_lower"
        | "em_string_ascii_upper"
        | "em_bytes_from_list"
        | "em_bytes_to_list"
        | "em_bytes_concat"
        | "em_bytes_same"
        | "em_int_parse"
        | "em_float_parse"
        | "em_show_string"
        | "em_cause_to_string"
        | "em_kernel_launch"
        | "em_kernel_later" => Sig::new([Ptr], Ptr),
        "em_string_from_code_point" | "em_int_to_string" | "em_uint_to_string" => {
            Sig::new([I32], Ptr)
        }
        "em_int64_to_string"
        | "em_uint64_to_string"
        | "em_int64_if_nonnegative"
        | "em_uint64_to_uint" => Sig::new([I64], Ptr),
        "em_uint64_parse" => Sig::new([Ptr], Ptr),
        "em_int_checked_add"
        | "em_int_checked_sub"
        | "em_uint8_checked_add"
        | "em_uint_checked_add"
        | "em_uint_checked_sub" => Sig::new([I32, I32], Ptr),
        "em_int64_checked_add"
        | "em_int64_checked_sub"
        | "em_uint64_checked_add"
        | "em_uint64_checked_sub" => Sig::new([I64, I64], Ptr),
        "em_float_to_string" => Sig::new([F64], Ptr),
        "em_debug_print" => Sig::new([Ptr], Void),
        "em_string_concat" => Sig::new([Ptr, I64], Ptr),
        "em_uint_parse" => Sig::new([Ptr, I32], Ptr),
        "em_int_in_range" => Sig::new([I32, I32, I32], Ptr),
        "em_int64_to_uint_in_range" => Sig::new([I64, I64, I64], Ptr),
        "em_nrt_bytes_get_or" => Sig::new([Ptr, I32, I32], I32),
        "em_bytes_data" | "em_cstr" => Sig::new([Ptr], Ptr),
        "em_from_host_string" | "em_from_export_string" => Sig::new([Ptr, Ptr], Ptr),
        "em_from_export_bytes" => Sig::new([Ptr, I64, Ptr], Ptr),
        "em_to_export_string" => Sig::new([Ptr], Ptr),
        // `em_bytes` is returned in two integer registers on x86-64 SysV.
        "em_to_export_bytes" => Sig::new([Ptr], Pair),
        // `em_bytes` by value is two 8-byte integer registers, followed by `name`.
        "em_from_host_bytes" => Sig::new([I64, I64, Ptr], Ptr),
        "em_write_stdout" | "em_write_stderr" => Sig::new([Ptr, I64, I32], Void),
        // Arrays (the runtime's word/element API; elements are one word each).
        "em_array_from_list" | "em_array_concat" => Sig::new([Ptr, Ptr], Ptr),
        "em_array_fill" => Sig::new([I64, I32, Ptr], Ptr),
        "em_array_new" => Sig::new([I64, Ptr], Ptr),
        "em_array_to_list" | "em_array_own_copy" => Sig::new([Ptr], Ptr),
        "em_array_get" => Sig::new([Ptr, I32], Ptr),
        "em_array_slice" => Sig::new([Ptr, I32, I32], Ptr),
        "em_array_set" => Sig::new([Ptr, I32, I64], Ptr),
        "em_nrt_array_own" => Sig::new([Ptr], Ptr),
        "em_nrt_array_size" => Sig::new([Ptr], I32),
        "em_nrt_array_get_or" => Sig::new([Ptr, I32, I32, I64], I64),
        "em_nrt_array_load_unchecked" => Sig::new([Ptr, I32, I32], I64),
        "em_nrt_array_owned_at" => Sig::new([Ptr, I32], I32),
        "em_nrt_range_size" => Sig::new([I32, I32], I64),
        // Float rounding.
        "em_nrt_float_floor" | "em_float_ceil" | "em_float_round" | "em_float_truncate" => {
            Sig::new([F64], I32)
        }
        // Fibers, causes, kernel, scheduler, event loop, test runner, exports.
        "em_cause_kind" | "em_kernel_is_interruption" => Sig::new([Ptr], I32),
        "em_cause_raise" | "em_kernel_run_code" | "em_kernel_enter" | "em_kernel_cancel" => {
            Sig::new([Ptr], Void)
        }
        "em_kernel_stop" | "em_test_start" | "em_test_done" | "em_export_leave" => {
            Sig::new([], Void)
        }
        "em_export_enter" => Sig::new([Ptr], Void),
        "em_kernel_add_note" | "em_kernel_when_done" => Sig::new([Ptr, Ptr], Void),
        "em_kernel_marks" => Sig::new([Ptr, Ptr], Ptr),
        "em_start" => Sig::new([I32, Ptr], Void),
        "em_run" => Sig::new([Ptr, I32, I32], Void),
        "em_test_result" => Sig::new([Ptr], Void),
        "em_task_new" => Sig::new([I32, Ptr], Ptr),
        "em_kernel_capture" => Sig::new([Ptr, I32], Ptr),
        "em_task_keep" => Sig::new([Ptr, Ptr], Void),
        "em_after" => Sig::new([I64, Ptr, Ptr, Ptr], Void),
        "em_on_readable" | "em_on_writable" | "em_on_cancel" => {
            Sig::new([I32, Ptr, Ptr, Ptr], Void)
        }
        // `em_sched_*` adapters are NIR functions, not externs.
        // Global variables: only their addresses are taken by NIR (never called).
        "em_defect" | "em_failure" | "em_suspending" | "em_sched" | "em_desc_array_val"
        | "em_desc_array_ref" | "em_desc_cell_val" | "em_desc_cell_ref" | "em_desc_string"
        | "em_desc_cons_val" | "em_desc_cons_ref" | "em_desc_box_val" | "em_bins" | "em_live" => {
            Sig::new([], Void)
        }
        _ => panic!("unknown runtime symbol `{name}`"),
    };
    m.declare_extern(name, sig)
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
