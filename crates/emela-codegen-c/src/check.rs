//! Compatibility shim for the native boundary check in [`emela_runtime_c::check`].
//!
//! The check itself lives in `emela-runtime-c` so that the C and LLVM backends share one set of
//! rules. Here its errors are mapped onto [`CError`] / [`CErrorKind`] with identical kinds and
//! messages, preserving `emela-codegen-c`'s public API.

use crate::{CError, CErrorKind};

pub use emela_runtime_c::check::display_name;

/// Every construct reachable from the entry (the module holds only reachable functions after
/// monomorphisation) that the native target cannot compile yet.
pub fn unsupported(m: &emela_lir::Module) -> Vec<CError> {
    emela_runtime_c::check::unsupported(m)
        .into_iter()
        .map(Into::into)
        .collect()
}

impl From<emela_runtime_c::check::ErrorKind> for CErrorKind {
    fn from(kind: emela_runtime_c::check::ErrorKind) -> Self {
        match kind {
            emela_runtime_c::check::ErrorKind::Unsupported => CErrorKind::Unsupported,
            emela_runtime_c::check::ErrorKind::Callback => CErrorKind::Callback,
            emela_runtime_c::check::ErrorKind::BoundaryType => CErrorKind::BoundaryType,
        }
    }
}

impl From<emela_runtime_c::check::Error> for CError {
    fn from(error: emela_runtime_c::check::Error) -> Self {
        CError {
            kind: error.kind.into(),
            message: error.message,
        }
    }
}
