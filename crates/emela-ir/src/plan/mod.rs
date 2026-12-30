//! Plan IR and the memory-strategy planner.
//!
//! This module sits on top of the fact-preserving SSA vocabulary in [`crate::facts`] and
//! [`crate::ir`]. It records ownership, region, representation, calling convention and memory
//! strategy decisions together with a keep / kill / derive fact-transition log, guards with
//! explicit fallbacks, release points and a deterministic cost model. The default compiler
//! pipeline does not call this module; the explicit opt-in driver boundary
//! (`emela_driver::fact_pipeline`) does. See `docs/ir-fact-preserving-plan.md` and
//! `docs/ir-fact-preserving-plan-pipeline.md`.

mod analysis;
mod cfg;
mod execute;
mod ir;
mod materialize;
mod ownership;
mod planner;
mod proofs;
mod verify;

pub use analysis::{
    CoreObligationReport, FunctionProofs, analyze_core_function_obligations, analyze_function,
    analyze_function_with_metadata, analyze_plan_input, core_type_obligations,
    derive_core_function_metadata, derive_function_metadata, derive_plan_input,
    derive_plan_input_from_functions, derive_type_obligations,
};
pub use execute::{
    PlanExecution, PlanOpCounts, interpret_plan, interpret_plan_with_limit, loop_body_blocks,
    materialize_for_eval, plan_op_counts, plan_op_counts_in_blocks,
};
pub use ir::*;
pub use materialize::{
    MaterializationStats, MaterializeError, MaterializeErrorKind, MaterializeVerifyError,
    MaterializedCall, MaterializedConversion, MaterializedFunction, MaterializedModule,
    materialize_function, materialize_module, verify_materialized_function,
    verify_materialized_module,
};
pub use planner::{plan_function, plan_module, plan_summary};
pub use verify::{verify_plan, verify_plan_function};
