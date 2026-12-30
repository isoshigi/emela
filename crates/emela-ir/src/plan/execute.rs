//! Explicit plan interpretation and translation layer for tests and reference execution.

use rustc_hash::FxHashMap;

use crate::eval::{EvalValue, OpCounts, TracedEvalResult};
use crate::ir::{BlockId, Function, ValueId};

use super::ir::*;
use super::materialize::{MaterializeError, materialize_function};

/// Counts of planned operations by category.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct PlanOpCounts {
    pub source_ops: u32,
    pub aliases: u32,
    pub rc_dups: u32,
    pub release_ops: u32,
    pub observe_ops: u32,
    pub elided_drops: u32,
    pub region_resets: u32,
    pub static_entry_copies: u32,
    pub static_share_moves: u32,
    pub static_share_copies: u32,
    pub elided_ownership_probes: u32,
    pub static_sets: u32,
}

impl PlanOpCounts {
    pub fn merge(&mut self, other: PlanOpCounts) {
        self.source_ops += other.source_ops;
        self.aliases += other.aliases;
        self.rc_dups += other.rc_dups;
        self.release_ops += other.release_ops;
        self.observe_ops += other.observe_ops;
        self.elided_drops += other.elided_drops;
        self.region_resets += other.region_resets;
        self.static_entry_copies += other.static_entry_copies;
        self.static_share_moves += other.static_share_moves;
        self.static_share_copies += other.static_share_copies;
        self.elided_ownership_probes += other.elided_ownership_probes;
        self.static_sets += other.static_sets;
    }

    pub fn rc_or_drop_ops(&self) -> u32 {
        self.rc_dups + self.release_ops
    }
}

/// Result of interpreting a plan.
#[derive(Debug, Clone, PartialEq)]
pub struct PlanExecution {
    pub result: TracedEvalResult,
    pub plan_counts: PlanOpCounts,
    pub eval_counts: OpCounts,
}

/// Counts all planned operations in a function.
pub fn plan_op_counts(plan: &PlanFunction) -> PlanOpCounts {
    let mut counts = PlanOpCounts::default();
    for block in &plan.blocks {
        for op in &block.ops {
            match op {
                PlanOp::Source { .. } => counts.source_ops += 1,
                PlanOp::Alias { .. } => counts.aliases += 1,
                PlanOp::RcShare { .. } => counts.rc_dups += 1,
                PlanOp::Release { .. } => counts.release_ops += 1,
                PlanOp::Observe { .. } => counts.observe_ops += 1,
                PlanOp::ElideDrop { .. } => counts.elided_drops += 1,
                PlanOp::RegionReset { .. } => counts.region_resets += 1,
                PlanOp::StaticEntryCopy { .. } => counts.static_entry_copies += 1,
                PlanOp::StaticShareMove { .. } => counts.static_share_moves += 1,
                PlanOp::StaticShareCopy { .. } => counts.static_share_copies += 1,
                PlanOp::ElideOwnershipProbe { .. } => counts.elided_ownership_probes += 1,
                PlanOp::StaticSetUnique { .. } => counts.static_sets += 1,
            }
        }
    }
    counts
}

/// Counts planned operations in the listed blocks only.
pub fn plan_op_counts_in_blocks(plan: &PlanFunction, blocks: &[BlockId]) -> PlanOpCounts {
    let mut counts = PlanOpCounts::default();
    for block in &plan.blocks {
        if !blocks.contains(&block.block) {
            continue;
        }
        for op in &block.ops {
            match op {
                PlanOp::Source { .. } => counts.source_ops += 1,
                PlanOp::Alias { .. } => counts.aliases += 1,
                PlanOp::RcShare { .. } => counts.rc_dups += 1,
                PlanOp::Release { .. } => counts.release_ops += 1,
                PlanOp::Observe { .. } => counts.observe_ops += 1,
                PlanOp::ElideDrop { .. } => counts.elided_drops += 1,
                PlanOp::RegionReset { .. } => counts.region_resets += 1,
                PlanOp::StaticEntryCopy { .. } => counts.static_entry_copies += 1,
                PlanOp::StaticShareMove { .. } => counts.static_share_moves += 1,
                PlanOp::StaticShareCopy { .. } => counts.static_share_copies += 1,
                PlanOp::ElideOwnershipProbe { .. } => counts.elided_ownership_probes += 1,
                PlanOp::StaticSetUnique { .. } => counts.static_sets += 1,
            }
        }
    }
    counts
}

/// Natural loop body blocks for `header`, when `header` is a loop header.
pub fn loop_body_blocks(function: &Function, header: BlockId) -> Option<Vec<BlockId>> {
    let cfg = super::cfg::Cfg::new(function);
    cfg.loops
        .iter()
        .find(|loop_info| loop_info.header == header)
        .map(|loop_info| {
            let mut blocks: Vec<BlockId> = loop_info.body.iter().copied().collect();
            blocks.sort_by_key(|block| u32::from(block.into_raw()));
            blocks
        })
}

fn resolve_alias(value: ValueId, aliases: &FxHashMap<ValueId, ValueId>) -> ValueId {
    let mut current = value;
    let mut seen = 0usize;
    while let Some(&next) = aliases.get(&current) {
        if next == current || seen > aliases.len() + 1 {
            break;
        }
        current = next;
        seen += 1;
    }
    current
}

fn substitute_branch(branch: &mut crate::ir::Branch, aliases: &FxHashMap<ValueId, ValueId>) {
    for arg in &mut branch.args {
        *arg = resolve_alias(*arg, aliases);
    }
}

fn substitute_terminator(term: &mut crate::ir::Terminator, aliases: &FxHashMap<ValueId, ValueId>) {
    use crate::ir::Terminator;
    match term {
        Terminator::Br(branch) => substitute_branch(branch, aliases),
        Terminator::CondBr {
            cond,
            then_branch,
            else_branch,
        } => {
            *cond = resolve_alias(*cond, aliases);
            substitute_branch(then_branch, aliases);
            substitute_branch(else_branch, aliases);
        }
        Terminator::Guard { cond, pass, fail } => {
            *cond = resolve_alias(*cond, aliases);
            if let Some(branch) = pass {
                substitute_branch(branch, aliases);
            }
            if let Some(branch) = fail {
                substitute_branch(branch, aliases);
            }
        }
        Terminator::Defect(defect) => match &mut defect.message {
            crate::ir::DefectMessage::None | crate::ir::DefectMessage::Static(_) => {}
            crate::ir::DefectMessage::Value(value) => {
                *value = resolve_alias(*value, aliases);
            }
            crate::ir::DefectMessage::ArraySetOutOfRange { index, size } => {
                *index = resolve_alias(*index, aliases);
                *size = resolve_alias(*size, aliases);
            }
        },
        Terminator::Fail { error, .. } => *error = resolve_alias(*error, aliases),
        Terminator::Return { value } => *value = resolve_alias(*value, aliases),
        Terminator::Unreachable => {}
    }
}

fn substitute_op(op: &mut crate::ir::InstOp, aliases: &FxHashMap<ValueId, ValueId>) {
    use crate::ir::InstOp;
    let rw = |value: &mut ValueId| *value = resolve_alias(*value, aliases);
    match op {
        InstOp::Const(_) | InstOp::Observe(_) => {}
        InstOp::Binary { lhs, rhs, .. } | InstOp::FloatBinary { lhs, rhs, .. } => {
            rw(lhs);
            rw(rhs);
        }
        InstOp::Unary { operand, .. } => rw(operand),
        InstOp::FloatNeg { value }
        | InstOp::Sqrt { value }
        | InstOp::Share { value }
        | InstOp::Drop { value }
        | InstOp::Alias { value }
        | InstOp::Move { value }
        | InstOp::CopyValue { value }
        | InstOp::ReprConvert { value, .. } => rw(value),
        InstOp::RegionReset { .. } => {}
        InstOp::DirectCall { args, .. } => {
            for arg in args {
                rw(arg);
            }
        }
        InstOp::ArrayLen { array } => rw(array),
        InstOp::ArrayGet {
            array,
            index,
            guard,
        } => {
            rw(array);
            rw(index);
            rw(guard);
        }
        InstOp::ArrayGetProven { array, index } => {
            rw(array);
            rw(index);
        }
        InstOp::ArraySetUnique {
            array,
            index,
            value,
            bounds_guard,
            unique_guard,
        } => {
            rw(array);
            rw(index);
            rw(value);
            rw(bounds_guard);
            if let Some(guard) = unique_guard {
                rw(guard);
            }
        }
        InstOp::ArraySetCopy {
            array,
            index,
            value,
            bounds_guard,
        } => {
            rw(array);
            rw(index);
            rw(value);
            rw(bounds_guard);
        }
        InstOp::ArrayRepeat { value, len } => {
            rw(value);
            rw(len);
        }
        InstOp::ArrayFromList { elems } => {
            for elem in elems {
                rw(elem);
            }
        }
        InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => {
            for field in fields {
                rw(field);
            }
        }
        InstOp::RecordGet { base, .. }
        | InstOp::EnumTag { value: base }
        | InstOp::EnumField { value: base, .. }
        | InstOp::OwnershipUnique { value: base } => rw(base),
        InstOp::StringAppend { lhs, rhs } => {
            rw(lhs);
            rw(rhs);
        }
    }
}

/// Translates a plan into an executable fact-preserving `Function` for the reference evaluator.
///
/// A static pure-data plan is materialised through the verified Low SSA boundary, and a
/// materialisation refusal is returned as a structured error instead of dropping static
/// operations. For non-static plans, a non-RC alias is removed and its uses are substituted by
/// the aliased value; an elided pure drop is removed; preserved releases and observation events
/// stay at their source positions. Region reset markers have no runtime effect in this reference
/// translation because the evaluator does not model region arenas. This translation is for
/// semantic comparison with the reference evaluator; it is not the target-backend lowering and
/// the plan verifier is the authority for plan well-formedness.
pub fn materialize_for_eval(plan: &PlanFunction) -> Result<Function, MaterializeError> {
    if plan.static_ownership.is_some() {
        return materialize_function(plan).map(|materialized| materialized.function);
    }
    let mut aliases: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for block in &plan.blocks {
        for op in &block.ops {
            if let PlanOp::Alias { result, value, .. } = op
                && let Some(result) = result
            {
                aliases.insert(*result, *value);
            }
        }
    }
    let mut function = plan.source.clone();
    function.rewrites.clear();
    for plan_block in &plan.blocks {
        let mut insts = Vec::new();
        for op in &plan_block.ops {
            match op {
                PlanOp::Source { result, op, .. } => {
                    let mut op = op.clone();
                    substitute_op(&mut op, &aliases);
                    insts.push(crate::ir::Instruction::new(*result, op));
                }
                PlanOp::Alias { .. } => {}
                PlanOp::RcShare { result, value, .. } => {
                    insts.push(crate::ir::Instruction::new(
                        *result,
                        crate::ir::InstOp::Share {
                            value: resolve_alias(*value, &aliases),
                        },
                    ));
                }
                PlanOp::Release { value, .. } => {
                    insts.push(crate::ir::Instruction::new(
                        None,
                        crate::ir::InstOp::Drop {
                            value: resolve_alias(*value, &aliases),
                        },
                    ));
                }
                PlanOp::Observe { event, .. } => {
                    insts.push(crate::ir::Instruction::new(
                        None,
                        crate::ir::InstOp::Observe(event.clone()),
                    ));
                }
                PlanOp::ElideDrop { .. }
                | PlanOp::RegionReset { .. }
                | PlanOp::StaticEntryCopy { .. }
                | PlanOp::StaticShareMove { .. }
                | PlanOp::StaticShareCopy { .. }
                | PlanOp::ElideOwnershipProbe { .. }
                | PlanOp::StaticSetUnique { .. } => {}
            }
        }
        if u32::from(plan_block.block.into_raw()) as usize >= function.blocks.len() {
            continue;
        }
        let block = &mut function.blocks[plan_block.block];
        block.insts = insts;
        if let Some(term) = &plan_block.terminator {
            let mut term = term.clone();
            substitute_terminator(&mut term, &aliases);
            block.term = Some(term);
        } else if let Some(term) = &mut block.term {
            substitute_terminator(term, &aliases);
        }
    }
    Ok(function)
}

/// Interprets a plan through the explicit translation layer with the default step limit.
pub fn interpret_plan(
    plan: &PlanFunction,
    args: &[EvalValue],
) -> Result<PlanExecution, MaterializeError> {
    interpret_plan_with_limit(plan, args, 10_000_000)
}

/// Interprets a plan through the explicit translation layer with a step limit.
pub fn interpret_plan_with_limit(
    plan: &PlanFunction,
    args: &[EvalValue],
    limit: u64,
) -> Result<PlanExecution, MaterializeError> {
    let function = materialize_for_eval(plan)?;
    let result = crate::eval::eval_traced_with_limit(&function, args, limit);
    let eval_counts = result.result.counts.clone();
    Ok(PlanExecution {
        result,
        plan_counts: plan_op_counts(plan),
        eval_counts,
    })
}
