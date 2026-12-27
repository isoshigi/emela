//! NIR: the native runtime-level intermediate representation of Emela.
//!
//! `emela-lir` is the lowest *language* IR: ANF, reference counting, explicit defect and failure
//! edges, state machines. NIR sits after it and is the contract shared by the native backends
//! (LLVM, Cranelift). It states the operations a native backend must lower to machine code and
//! the data objects it must put in the ELF object, without any C syntax or C-specific layout
//! optimisation.
//!
//! # Design
//!
//! - **Types** are ABI scalar types (`I32`, `I64`, `F64`, `Ptr`), plus `Void` (no value) and
//!   `Pair` (the 16-byte `em_bytes` C struct, returned in two integer registers on x86-64 SysV).
//!   Every aggregate Emela value is a `Ptr` to a heap object laid out according to the fixed
//!   runtime ABI (`emela_runtime.h`). The C backend's by-value struct representation is a local
//!   optimisation and is deliberately absent here.
//! - **Functions** have function-wide typed mutable locals and a CFG of basic blocks. This is
//!   deliberately lower than LIR's structured statements: lowering resolves `yield`, `break`,
//!   `recur`, defect/failure landings and state-machine resume points into explicit edges once.
//! - **DataId objects** are byte arrays with symbol relocations, so descriptors, static objects,
//!   string literals, constant cells and the scheduler table are emitted as ELF data by each
//!   backend. No program-specific C glue is needed.
//! - **Calls** use the C ABI, either to another NIR function, to a declared extern (the fixed
//!   runtime or a host C function), or indirectly through a closure's function pointer.
//!
//! A [`Module`] is valid only if [`verify`] succeeds.

mod dump;
mod ir;
mod verify;

pub use dump::dump;
pub use ir::*;
pub use verify::{VerifyError, verify};
