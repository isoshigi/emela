//! Plan IR and the memory-strategy planner.
//!
//! This module sits on top of the fact-preserving SSA vocabulary in [`crate::facts`] and
//! [`crate::ir`]. It records ownership, region, representation, calling convention and memory
//! strategy decisions together with a keep / kill / derive fact-transition log, guards with
//! explicit fallbacks, release points and a deterministic cost model. The existing compiler
//! pipeline does not call this module; see `docs/ir-fact-preserving-plan.md`.

mod cfg;
mod execute;
mod ir;
mod planner;
mod verify;

pub use execute::{
    PlanExecution, PlanOpCounts, interpret_plan, interpret_plan_with_limit, loop_body_blocks,
    materialize_for_eval, plan_op_counts, plan_op_counts_in_blocks,
};
pub use ir::*;
pub use planner::{plan_function, plan_module, plan_summary};
pub use verify::{verify_plan, verify_plan_function};
