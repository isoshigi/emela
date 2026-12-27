//! The single lowering from `RefCounted` LIR to [`emela_nir::Module`].
//!
//! This crate is the shared semantic core of the native backends: how ANF, reference counting,
//! descriptors, static data, defect and failure landings, state machines, closures, handlers,
//! host boundaries, exports and entry points are represented on the fixed Emela runtime. LLVM and
//! Cranelift consume the resulting NIR and do not repeat any of this lowering.
//!
//! It deliberately contains no linking, no C runtime compilation, no test runner and no CLI:
//! those belong to `emela-codegen-native`, and the backends only need this crate and `emela-nir`.

mod abi;
mod layout;
mod lower;

pub use lower::{Output, Run, lower};

/// Why a program cannot be lowered to NIR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowerError {
    pub kind: LowerErrorKind,
    pub message: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LowerErrorKind {
    Unsupported,
    Callback,
    BoundaryType,
    Internal,
}

impl LowerError {
    pub fn new(kind: LowerErrorKind, message: impl Into<String>) -> Self {
        LowerError {
            kind,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for LowerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}
