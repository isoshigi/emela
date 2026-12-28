//! Private SSA intermediate representation (formerly the shared `emela-nir` crate) and its
//! lowering from `emela_lir::Module` (`Stage::RefCounted`).
//!
//! This is the direct lowering of the verified Heap IR into a typed, CFG-based IR with explicit
//! C-ABI calls and ELF data objects, plus the static runtime layout (descriptors, static objects,
//! string literals, const cells, entry points and state machines). It replaces the former shared
//! `emela-nir` crate: LLVM now owns its own lowering and uses
//! [`emela_lir::analysis::values::Values`] for the Layer 6 by-value representation.

// The private low-level IR retains the general instruction and builder surface used by the
// lowering modules; some variants are only emitted by particular lowering paths.
#![allow(dead_code)]

pub mod abi;
mod ir;
mod layout;
pub(crate) mod lower;
mod names;
pub(crate) mod ssa;
mod values;

pub use ir::*;
pub(crate) use lower::{Output, lower};

/// Why a program cannot be lowered to the low-level native IR.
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
