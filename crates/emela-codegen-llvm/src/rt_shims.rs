//! Links the LLVM IR hot paths of the fixed runtime into the emitted module.
//!
//! [`SHIMS_IR`] defines the hot paths of the `static inline` functions of `emela_runtime.h` as
//! private functions in the same LLVM module as the program. Calls to `em_nrt_*` are resolved to
//! those private definitions by `lower::declare_all`, so the emitted object has no `em_nrt_*`
//! external calls; only slow paths stay in `emela_runtime.c`.

use inkwell::context::Context;
use inkwell::memory_buffer::MemoryBuffer;
use inkwell::module::{Linkage, Module};

use crate::EmitError;

const SHIMS_IR: &[u8] = include_bytes!("rt_shims.ll");

pub(super) fn link_shims<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
) -> Result<(), EmitError> {
    let buffer = MemoryBuffer::create_from_memory_range_copy(SHIMS_IR, "emela-rt-shims");
    let shim = context
        .create_module_from_ir(buffer)
        .map_err(|e| EmitError::Internal(format!("parsing runtime shims: {e}")))?;
    shim.set_triple(&module.get_triple());
    shim.set_data_layout(&module.get_data_layout());
    module
        .link_in_module(shim)
        .map_err(|e| EmitError::Internal(format!("linking runtime shims: {e}")))?;
    // The shims are defined with external linkage only so `LLVMLinkModules2` imports them into
    // the destination module; once linked they are private to the emitted object.
    for func in module.get_functions() {
        if func.get_name().to_string_lossy().starts_with("emela_rt_") {
            func.set_linkage(Linkage::Private);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::SHIMS_IR;
    use emela_runtime_c::abi;

    /// The hand-written LLVM IR layout constants must not drift from `emela_runtime_c::abi`
    /// (the runtime header declarations).
    #[test]
    fn shims_ir_matches_the_runtime_abi() {
        let text = std::str::from_utf8(SHIMS_IR).unwrap();
        for (what, fragment) in [
            (
                "bin count",
                format!("@em_bins = external global [{} x ptr]", abi::EM_BIN_COUNT),
            ),
            (
                "bin max",
                format!("icmp ule i64 %nslots, {}", abi::EM_BIN_MAX),
            ),
            (
                "const ready",
                format!("icmp eq i32 %state, {}", abi::CONST_READY),
            ),
            (
                "rc offset",
                format!("load i32, ptr %o, align {}", abi::RC_OFFSET + 8),
            ),
            (
                "const state",
                format!("load i32, ptr %c, align {}", abi::CONST_STATE_OFFSET + 8),
            ),
            (
                "aux offset",
                format!("getelementptr inbounds i8, ptr %o, i64 {}", abi::AUX_OFFSET),
            ),
            (
                "desc offset",
                format!(
                    "getelementptr inbounds i8, ptr %o, i64 {}",
                    abi::DESC_OFFSET
                ),
            ),
            (
                "desc nfields",
                format!(
                    "getelementptr inbounds i8, ptr %desc, i64 {}",
                    abi::DESC_NFIELDS_OFFSET
                ),
            ),
            (
                "desc tag",
                format!(
                    "getelementptr inbounds i8, ptr %desc, i64 {}",
                    abi::DESC_TAG_OFFSET
                ),
            ),
            (
                "desc enum_id",
                format!(
                    "getelementptr inbounds i8, ptr %desc, i64 {}",
                    abi::DESC_ENUM_ID_OFFSET
                ),
            ),
            (
                "const value",
                format!(
                    "getelementptr inbounds i8, ptr %c, i64 {}",
                    abi::CONST_VALUE_OFFSET
                ),
            ),
            (
                "const ref",
                format!(
                    "getelementptr inbounds i8, ptr %c, i64 {}",
                    abi::CONST_REF_OFFSET
                ),
            ),
            (
                "slot 0",
                format!(
                    "getelementptr inbounds i8, ptr %c, i64 {}",
                    abi::SLOT_OFFSET
                ),
            ),
            (
                "slot 1",
                format!(
                    "getelementptr inbounds i8, ptr %c, i64 {}",
                    abi::SLOT_OFFSET + abi::SLOT_SIZE
                ),
            ),
            (
                "alloc guard",
                "@emela_rt_alloc_guarded = external constant i8".to_owned(),
            ),
            (
                "cell guard",
                "@emela_rt_cell_guarded = external constant i8".to_owned(),
            ),
        ] {
            assert!(
                text.contains(&fragment),
                "rt_shims.ll is missing the {what} fragment `{fragment}`"
            );
        }
    }
}
