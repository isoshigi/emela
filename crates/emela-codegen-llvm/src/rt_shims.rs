//! Links the LLVM IR hot paths of the fixed runtime into the emitted module.
//!
//! [`SHIMS_IR`] defines the `static inline` functions of `emela_runtime.h` and the entry points of
//! `emela_native_rt.c` as private functions in the same LLVM module as the program. Calls to
//! `em_nrt_*` are resolved to those private definitions by `lower::declare_all`, so the emitted
//! object has no `em_nrt_*` external calls; only slow paths stay in `emela_runtime.c`.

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
