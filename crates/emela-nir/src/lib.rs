//! NIR: the native runtime-level intermediate representation of Emela, and its lowering.
//!
//! `emela-lir` is the lowest *language* IR: ANF, reference counting, explicit defect and failure
//! edges, state machines. NIR sits after it and is the contract shared by the native backends
//! (LLVM, Cranelift), in the same way that `emela-lir::from_core` and `emela_lir::to_heap` own the
//! lowering from Core IR.
//!
//! - **Types** are ABI scalar types (`I32`, `I64`, `F64`, `Ptr`), plus `Void` (no value),
//!   `Pair` (the 16-byte `em_bytes` C struct, returned in two integer registers on x86-64 SysV),
//!   and `Agg(AggId)` (a by-value record or tuple held as one scalar SSA value per leaf; see
//!   [`values`]). Excluded aggregates are `Ptr` to a heap object laid out according to the fixed
//!   runtime ABI (`emela_runtime.h`). Both native backends lower the same `Agg` layouts.
//! - **Functions** are in SSA form: typed values with a single definition dominated by all uses,
//!   `Op::Phi` at block starts to merge control flow, and a CFG of basic blocks. Lowering resolves
//!   LIR's structured statements, RC, defect/failure landings and state-machine resume points into
//!   explicit edges and SSA once, in [`lower`].
//! - **Data objects** are byte arrays with symbol relocations, so descriptors, static objects,
//!   string literals, constant cells and the scheduler table are emitted as ELF data by each
//!   backend. No program-specific C glue is needed.
//! - **Calls** use the C ABI, either to another NIR function, to a declared extern (the fixed
//!   runtime or a host C function), or indirectly through a closure's function pointer.
//!
//! A [`Module`] is valid only if [`verify`] succeeds.

pub mod abi;
mod dump;
mod ir;
mod layout;
mod lower;
mod names;
mod opt;
mod ssa;
mod values;
mod verify;

pub use dump::dump;
pub use ir::*;
pub use lower::{Output, Run, lower};
pub use ssa::dom_preorder;
pub use verify::{VerifyError, verify};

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
