//! Fact-preserving SSA IR foundation.
//!
//! This crate is the foundation of the intermediate representation described in
//! `docs/ir-fact-preserving-design.md`. It defines the fact vocabulary, a small explicit
//! control-flow SSA function, the keep / kill / derive rewrite contract, and a verifier that
//! reports every violation instead of stopping at the first one.
//!
//! The representation is deliberately a fragment: total scalar instructions, explicit guards
//! and defects, observation events with order tokens, explicit representation conversions,
//! and facts attached to SSA values. It is not connected to the existing Core or LIR pipelines
//! yet and changes no observable behaviour.
//!
//! # Reading the crate
//!
//! - [`facts`]: the ten kinds of fact, their domains, and rewrite contracts.
//! - [`contracts`]: the data-driven primitive contract registry.
//! - [`ir`]: functions, blocks, instructions, terminators, events and regions.
//! - [`verify`]: well-formedness, fact integrity, guard proof, contract, ownership-use
//!   and rewrite-contract checks.
//! - [`rewrite`]: value replacement with an explicit fact transition record.
//! - [`eval`]: the deterministic reference evaluator, traced evaluation and operation counts
//!   for hot-loop models.
//! - [`plan`]: the Plan IR and memory-strategy planner foundation: combined ownership, region,
//!   representation, calling-convention and release decisions, keep/kill/derive transitions,
//!   guards/fallbacks, proof analysis from lowered functions and Core shapes, a plan verifier,
//!   verified Low SSA materialisation with explicit region resets and direct call operations, and
//!   an explicit reference translation layer. It is not connected to the compiler pipeline yet.

pub mod contracts;
pub mod eval;
pub mod facts;
pub mod from_core;
pub mod ir;
pub mod plan;
pub mod rewrite;
pub mod verify;

pub use contracts::{
    CONTRACTS, ContractId, ContractSpec, GuardKind, OwnershipContract, contract, contract_for_op,
};
pub use eval::{
    EvalResult, EvalValue, OpCounts, Outcome, TraceEvent, TracedEvalResult, eval,
    eval_materialized_module, eval_materialized_module_traced_with_limit,
    eval_materialized_module_with_limit, eval_module, eval_module_traced_with_limit,
    eval_module_with_limit, eval_traced, eval_traced_with_limit, eval_with_limit,
};
pub use facts::*;
pub use from_core::{LowerError, LowerErrorKind, lower_function, lower_monomorphic};
pub use ir::*;
pub use rewrite::replace_value;
pub use verify::{ErrorKind, VerifyError, verify, verify_function};
