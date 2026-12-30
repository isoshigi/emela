//! Plan verification: structural well-formedness, fact-transition completeness, decision
//! justification, region lifetimes, release preservation, ownership and calling-convention
//! agreement across direct calls, and fallback presence.
//!
//! The verifier is structural, like the fact-preserving verifier: proof rules and constraints
//! are recorded on decisions and intermediate facts, and the checks below reject missing,
//! contradictory or strengthening claims without proving general arithmetic or semantic rules.

use super::cfg::Cfg;
use super::ir::*;
use super::planner::{analyze_input, value_constraints_for};
use crate::facts::{Fact, FactKind, Ownership, Type};
use crate::ir::{BlockId, DefectMessage, EventKind, InstOp, RegionKind, Terminator, ValueId};

struct Verifier<'a> {
    plan: &'a PlanFunction,
    errors: Vec<PlanVerifyError>,
}

fn value_index(value: ValueId) -> usize {
    u32::from(value.into_raw()) as usize
}

fn block_index(block: BlockId) -> usize {
    u32::from(block.into_raw()) as usize
}

fn region_index(region: crate::ir::RegionId) -> usize {
    u32::from(region.into_raw()) as usize
}

impl<'a> Verifier<'a> {
    fn new(plan: &'a PlanFunction) -> Self {
        Verifier {
            plan,
            errors: Vec::new(),
        }
    }

    fn error(
        &mut self,
        subject: impl Into<String>,
        kind: PlanErrorKind,
        message: impl Into<String>,
    ) {
        self.errors.push(PlanVerifyError {
            function: Some(self.plan.name.clone()),
            subject: subject.into(),
            kind,
            message: message.into(),
        });
    }

    fn value_exists(&self, value: ValueId) -> bool {
        value_index(value) < self.plan.source.values.len()
    }

    fn block_exists(&self, block: BlockId) -> bool {
        block_index(block) < self.plan.source.blocks.len()
    }

    fn region_exists(&self, region: crate::ir::RegionId) -> bool {
        region_index(region) < self.plan.regions.len()
            && region_index(region) < self.plan.source.regions.len()
    }

    fn plan_value(&self, value: ValueId) -> Option<&PlanValue> {
        self.plan.value(value)
    }

    fn value_subject(&self, value: ValueId) -> String {
        format!("%{}", value_index(value))
    }

    fn run(mut self) -> Vec<PlanVerifyError> {
        self.check_structure();
        self.check_constraints_provenance();
        self.check_static_ownership();
        self.check_regions();
        self.check_region_resets();
        self.check_values();
        self.check_guards();
        self.check_guard_records_complete();
        self.check_release_points();
        self.check_release_records_complete();
        self.check_ops_and_blocks();
        self.check_decisions();
        self.check_conventions();
        self.errors
    }

    fn check_constraints_provenance(&mut self) {
        let input = PlanInput {
            functions: vec![FunctionInput::with_metadata(
                self.plan.source.clone(),
                self.plan.function_metadata.clone(),
            )],
            calls: Vec::new(),
        };
        let local_analysis = match analyze_input(&input) {
            Ok(analysis) => analysis,
            Err(error) => {
                self.error(
                    "source analysis",
                    PlanErrorKind::ConstraintMismatch,
                    format!("source use analysis failed: {error}"),
                );
                return;
            }
        };
        let expected = &local_analysis.analyses[0];
        let expected_constraints = expected.constraints;
        let recorded = self.plan.function_constraints;
        if recorded.local_may_fail != expected_constraints.local_may_fail
            || recorded.local_may_suspend != expected_constraints.local_may_suspend
            || recorded.local_host_interaction != expected_constraints.local_host_interaction
            || recorded.local_has_with_release != expected_constraints.local_has_with_release
        {
            self.error(
                "function constraints",
                PlanErrorKind::ConstraintMismatch,
                "recorded local constraints disagree with the source body",
            );
        }
        if recorded.metadata_may_fail != expected_constraints.metadata_may_fail
            || recorded.metadata_may_suspend != expected_constraints.metadata_may_suspend
            || recorded.metadata_has_with_release != expected_constraints.metadata_has_with_release
        {
            self.error(
                "function constraints",
                PlanErrorKind::ConstraintMismatch,
                "recorded metadata overrides disagree with the stored metadata",
            );
        }
        let expected_effective_fail = combine_verify_state(
            combine_verify_state(recorded.local_may_fail, recorded.call_may_fail),
            recorded
                .metadata_may_fail
                .unwrap_or(ConstraintState::Known(false)),
        );
        let expected_effective_suspend = combine_verify_state(
            combine_verify_state(recorded.local_may_suspend, recorded.call_may_suspend),
            recorded
                .metadata_may_suspend
                .unwrap_or(ConstraintState::Known(false)),
        );
        let expected_host = recorded.local_host_interaction || recorded.call_host_interaction;
        let expected_with = recorded.local_has_with_release
            || recorded.call_has_with_release
            || recorded.metadata_has_with_release;
        if recorded.may_fail != expected_effective_fail
            || recorded.may_suspend != expected_effective_suspend
            || recorded.host_interaction != expected_host
            || recorded.has_with_release != expected_with
        {
            self.error(
                "function constraints",
                PlanErrorKind::ConstraintMismatch,
                "effective function constraints do not match the local/call/metadata join",
            );
        }
        for plan_value in &self.plan.values {
            let Some(input_value) = self
                .plan
                .source
                .values
                .iter()
                .find(|(v, _)| *v == plan_value.value)
            else {
                continue;
            };
            let _ = input_value;
            let expected_vc =
                value_constraints_for(&input.functions[0], expected, plan_value.value);
            let recorded_vc = &plan_value.constraints;
            if recorded_vc.obligations != expected_vc.obligations {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded obligations disagree with metadata and source types",
                );
            }
            if recorded_vc.reads != expected_vc.reads
                || recorded_vc.field_reads != expected_vc.field_reads
                || recorded_vc.mutations != expected_vc.mutations
                || recorded_vc.drops != expected_vc.drops
                || recorded_vc.shares != expected_vc.shares
                || recorded_vc.stores != expected_vc.stores
                || recorded_vc.returns != expected_vc.returns
            {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded source use counts are lower or different than the source analysis",
                );
            }
            if recorded_vc.fresh_allocation != expected_vc.fresh_allocation
                || recorded_vc.static_unique != expected_vc.static_unique
                || recorded_vc.proven_unique != expected_vc.proven_unique
                || recorded_vc.stored_into_container != expected_vc.stored_into_container
                || recorded_vc.returned != expected_vc.returned
                || recorded_vc.range != expected_vc.range
                || recorded_vc.sizes != expected_vc.sizes
            {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded value classification, range or size proof disagrees with the source analysis",
                );
            }
            if expected_vc.ownership_observable && !recorded_vc.ownership_observable {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded ownership-observation constraint is weaker than the source analysis",
                );
            }
            if expected_vc.share_rc_required && !recorded_vc.share_rc_required {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded reference-counted Share constraint is weaker than the source analysis",
                );
            }
            if !escape_at_least(recorded_vc.escape, expected_vc.escape) {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded escape state is weaker than the source analysis",
                );
            }
            if recorded_vc.may_fail != expected_vc.may_fail
                && combine_verify_state(recorded_vc.may_fail, expected_vc.may_fail)
                    != recorded_vc.may_fail
            {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded value failure constraint is weaker than the source analysis",
                );
            }
            if recorded_vc.may_suspend != expected_vc.may_suspend
                && combine_verify_state(recorded_vc.may_suspend, expected_vc.may_suspend)
                    != recorded_vc.may_suspend
            {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded value suspension constraint is weaker than the source analysis",
                );
            }
            if expected_vc.host_interaction && !recorded_vc.host_interaction {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded value host constraint is weaker than the source analysis",
                );
            }
            if recorded_vc.read_only {
                let call_flags_clear = !recorded_vc.call_mutates
                    && !recorded_vc.call_escaping
                    && !recorded_vc.call_escape_unknown;
                if !expected_vc.read_only || !call_flags_clear {
                    self.error(
                        self.value_subject(plan_value.value),
                        PlanErrorKind::ConstraintMismatch,
                        "recorded read_only claim contradicts source uses or call contributions",
                    );
                }
            }
            if recorded_vc.calls < expected_vc.calls {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded call use count is lower than the source analysis",
                );
            }
            if expected_vc.call_mutates && !recorded_vc.call_mutates
                || expected_vc.call_escaping && !recorded_vc.call_escaping
                || expected_vc.call_escape_unknown && !recorded_vc.call_escape_unknown
            {
                self.error(
                    self.value_subject(plan_value.value),
                    PlanErrorKind::ConstraintMismatch,
                    "recorded call contributions are weaker than the source analysis",
                );
            }
        }
    }

    fn check_structure(&mut self) {
        let source = &self.plan.source;
        if source.name != self.plan.name {
            self.error(
                "function",
                PlanErrorKind::InvalidOperation,
                format!(
                    "plan name {} does not match source function name {}",
                    self.plan.name, source.name
                ),
            );
        }
        let mut seen_values = vec![false; source.values.len()];
        for planned in &self.plan.values {
            if !self.value_exists(planned.value) {
                self.error(
                    self.value_subject(planned.value),
                    PlanErrorKind::UnknownValue,
                    "plan value does not exist in the source function",
                );
                continue;
            }
            let index = value_index(planned.value);
            if seen_values[index] {
                self.error(
                    self.value_subject(planned.value),
                    PlanErrorKind::DuplicateValue,
                    "duplicate plan value entry",
                );
            }
            seen_values[index] = true;
            let source_facts = &source.values[planned.value].facts;
            if source_facts != &planned.input_facts {
                self.error(
                    self.value_subject(planned.value),
                    PlanErrorKind::FactTransitionInvalid,
                    "recorded input facts do not match the source value snapshot",
                );
            }
            if planned.ty != planned.input_facts.ty {
                self.error(
                    self.value_subject(planned.value),
                    PlanErrorKind::FactTransitionInvalid,
                    "plan value type does not match its input fact type",
                );
            }
        }
        for (value, _) in source.values.iter() {
            if !seen_values[value_index(value)] {
                self.error(
                    self.value_subject(value),
                    PlanErrorKind::MissingValue,
                    "source value has no plan value entry",
                );
            }
        }
        let mut seen_blocks = vec![false; source.blocks.len()];
        for block in &self.plan.blocks {
            if !self.block_exists(block.block) {
                self.error(
                    format!("block#{}", block_index(block.block)),
                    PlanErrorKind::UnknownBlock,
                    "plan block does not exist in the source function",
                );
                continue;
            }
            let index = block_index(block.block);
            if seen_blocks[index] {
                self.error(
                    format!("block#{}", block_index(block.block)),
                    PlanErrorKind::DuplicateValue,
                    "duplicate plan block",
                );
            }
            seen_blocks[index] = true;
        }
        for (block, _) in source.blocks.iter() {
            if !seen_blocks[block_index(block)] {
                self.error(
                    format!("block#{}", block_index(block)),
                    PlanErrorKind::UnknownBlock,
                    "source block has no plan block entry",
                );
            }
        }
        for (index, region) in self.plan.regions.iter().enumerate() {
            if region_index(region.id) != index {
                self.error(
                    format!("region#{}", index),
                    PlanErrorKind::UnknownRegion,
                    "plan region ids are not contiguous with the region table",
                );
            }
            if !self.region_exists(region.id) {
                self.error(
                    format!("region#{}", index),
                    PlanErrorKind::UnknownRegion,
                    "plan region does not exist in the source snapshot region table",
                );
                continue;
            }
            let source_region = &source.regions[region.id];
            if source_region.name != region.name || source_region.kind != region.kind {
                self.error(
                    format!("region#{}", index),
                    PlanErrorKind::UnknownRegion,
                    "plan region name or kind disagrees with the source region table",
                );
            }
            if let Some(scope) = region.scope_block
                && !self.block_exists(scope)
            {
                self.error(
                    format!("region#{}", index),
                    PlanErrorKind::UnknownBlock,
                    "plan region scope block does not exist",
                );
            }
            if region.kind == RegionKind::LoopIteration && region.scope_block.is_none() {
                self.error(
                    format!("region#{}", index),
                    PlanErrorKind::RegionLifetime,
                    "loop-iteration region has no scope header block",
                );
            }
            if region.kind == RegionKind::Function && region.scope_block != Some(source.entry) {
                self.error(
                    format!("region#{}", index),
                    PlanErrorKind::RegionLifetime,
                    "function region scope must be the entry block",
                );
            }
            if let Some(parent) = region.parent
                && !self.region_exists(parent)
            {
                self.error(
                    format!("region#{}", index),
                    PlanErrorKind::UnknownRegion,
                    "plan region parent does not exist",
                );
            }
        }
        if self.plan.params.len() != source.params.len() {
            self.error(
                "calling convention",
                PlanErrorKind::CallConventionMismatch,
                format!(
                    "plan has {} parameter conventions, source function has {} parameters",
                    self.plan.params.len(),
                    source.params.len()
                ),
            );
        }
        for (index, param) in source.params.iter().enumerate() {
            if self.plan.value(*param).is_none() {
                self.error(
                    format!("param{index}"),
                    PlanErrorKind::MissingValue,
                    "source parameter has no plan value",
                );
            }
        }
        let mut referenced_regions: Vec<crate::ir::RegionId> = Vec::new();
        for planned in &self.plan.values {
            if let StrategyPlan::Selected {
                strategy: MemoryStrategy::Region(region),
                ..
            } = &planned.strategy
                && !referenced_regions.contains(region)
            {
                referenced_regions.push(*region);
            }
        }
        for decision in &self.plan.params {
            if let Convention::Region(region) = decision.convention
                && !referenced_regions.contains(&region)
            {
                referenced_regions.push(region);
            }
        }
        for region in &self.plan.regions {
            if region.created_by_plan && !referenced_regions.contains(&region.id) {
                self.error(
                    format!("region#{}", region_index(region.id)),
                    PlanErrorKind::OrphanRegion,
                    "plan-created region is not referenced by any value strategy or Region convention",
                );
            }
        }
    }

    fn check_guard_records_complete(&mut self) {
        for (bid, block) in self.plan.source.blocks.iter() {
            if let Some(Terminator::Guard { cond, pass, fail }) = &block.term {
                let pass_target = pass.as_ref().map(|branch| branch.target);
                let fail_target = fail.as_ref().map(|branch| branch.target);
                if pass_target.is_none() || fail_target.is_none() {
                    self.error(
                        format!("block#{}", block_index(bid)),
                        PlanErrorKind::InvalidGuardFallback,
                        "source guard is missing a pass or fail branch",
                    );
                    continue;
                }
                let matches = self
                    .plan
                    .guards
                    .iter()
                    .filter(|guard| {
                        guard.block == bid
                            && guard.cond == *cond
                            && Some(guard.pass) == pass_target
                            && Some(guard.fail) == fail_target
                    })
                    .count();
                if matches == 0 {
                    self.error(
                        format!("block#{}", block_index(bid)),
                        PlanErrorKind::InvalidGuardFallback,
                        "source Guard terminator has no matching PlanGuard record",
                    );
                } else if matches > 1 {
                    self.error(
                        format!("block#{}", block_index(bid)),
                        PlanErrorKind::InvalidGuardFallback,
                        "source Guard terminator has more than one PlanGuard record",
                    );
                }
            }
        }
        for (index, guard) in self.plan.guards.iter().enumerate() {
            if guard.id as usize != index {
                self.error(
                    format!("guard#{}", guard.id),
                    PlanErrorKind::InvalidGuardFallback,
                    "guard ids must be contiguous in plan order",
                );
            }
        }
    }

    fn check_release_records_complete(&mut self) {
        for (bid, block) in self.plan.source.blocks.iter() {
            for (inst_index, inst) in block.insts.iter().enumerate() {
                match &inst.op {
                    InstOp::Drop { value } => {
                        let matching: Vec<&ReleasePoint> = self
                            .plan
                            .release_points
                            .iter()
                            .filter(|point| {
                                point.block == bid
                                    && point.inst_index == inst_index
                                    && matches!(point.kind, ReleaseKind::Drop { value: v } if v == *value)
                            })
                            .collect();
                        if matching.is_empty() {
                            self.error(
                                format!("release at block#{} inst {inst_index}", block_index(bid)),
                                PlanErrorKind::MissingReleasePoint,
                                "source Drop has no matching release point record",
                            );
                        } else if matching.len() > 1 {
                            self.error(
                                format!("release at block#{} inst {inst_index}", block_index(bid)),
                                PlanErrorKind::ReleaseOrder,
                                "source Drop has duplicate release point records",
                            );
                        }
                    }
                    InstOp::Observe(event) if event.kind == EventKind::WithRelease => {
                        let matching: Vec<&ReleasePoint> = self
                            .plan
                            .release_points
                            .iter()
                            .filter(|point| {
                                point.block == bid
                                    && point.inst_index == inst_index
                                    && matches!(
                                        &point.kind,
                                        ReleaseKind::WithRelease { order, detail }
                                            if *order == event.order && *detail == event.detail
                                    )
                            })
                            .collect();
                        if matching.is_empty() {
                            self.error(
                                format!("release at block#{} inst {inst_index}", block_index(bid)),
                                PlanErrorKind::MissingReleasePoint,
                                "source Observe(WithRelease) has no matching release point record",
                            );
                        } else if matching.len() > 1 {
                            self.error(
                                format!("release at block#{} inst {inst_index}", block_index(bid)),
                                PlanErrorKind::ReleaseOrder,
                                "source Observe(WithRelease) has duplicate release point records",
                            );
                        }
                    }
                    _ => {}
                }
                let at_location = self
                    .plan
                    .release_points
                    .iter()
                    .filter(|point| point.block == bid && point.inst_index == inst_index)
                    .count();
                if at_location > 1 {
                    self.error(
                        format!("release at block#{} inst {inst_index}", block_index(bid)),
                        PlanErrorKind::ReleaseOrder,
                        "multiple release points share one source instruction position",
                    );
                }
            }
        }
        for (index, point) in self.plan.release_points.iter().enumerate() {
            if point.id as usize != index {
                self.error(
                    format!("release#{}", point.id),
                    PlanErrorKind::ReleaseOrder,
                    "release point ids must be contiguous in plan order",
                );
            }
        }
    }

    fn check_region_resets(&mut self) {
        let cfg = Cfg::new(&self.plan.source);
        let mut used_by_values: Vec<crate::ir::RegionId> = Vec::new();
        for value in &self.plan.values {
            if let StrategyPlan::Selected {
                strategy: MemoryStrategy::Region(region),
                ..
            } = &value.strategy
                && !used_by_values.contains(region)
            {
                used_by_values.push(*region);
            }
        }
        used_by_values.sort_by_key(|region| region_index(*region));
        let exit_blocks: Vec<BlockId> = self
            .plan
            .source
            .blocks
            .iter()
            .filter_map(|(bid, block)| {
                matches!(
                    block.term,
                    Some(
                        Terminator::Return { .. }
                            | Terminator::Fail { .. }
                            | Terminator::Defect(_)
                            | Terminator::Unreachable
                    )
                )
                .then_some(bid)
            })
            .collect();
        for region in &used_by_values {
            if !self.region_exists(*region) {
                continue;
            }
            let plan_region = &self.plan.regions[region_index(*region)];
            match plan_region.kind {
                RegionKind::LoopIteration => {
                    let Some(header) = plan_region.scope_block else {
                        self.error(
                            format!("region#{}", region_index(*region)),
                            PlanErrorKind::RegionLifetime,
                            "loop-iteration region has no header scope",
                        );
                        continue;
                    };
                    if !cfg.loops.iter().any(|loop_info| loop_info.header == header) {
                        self.error(
                            format!("region#{}", region_index(*region)),
                            PlanErrorKind::RegionLifetime,
                            "loop-iteration region scope is not a natural loop header",
                        );
                        continue;
                    }
                    let mut total_resets = 0usize;
                    for plan_block in &self.plan.blocks {
                        for (op_pos, op) in plan_block.ops.iter().enumerate() {
                            let PlanOp::RegionReset { region: r, .. } = op else {
                                continue;
                            };
                            if *r != *region {
                                continue;
                            }
                            total_resets += 1;
                            if plan_block.block != header {
                                self.error(
                                    format!("region#{}", region_index(*region)),
                                    PlanErrorKind::RegionLifetime,
                                    "loop-iteration region reset is outside its header scope",
                                );
                            } else {
                                let source_before_reset =
                                    plan_block.ops.iter().enumerate().any(|(other_pos, other)| {
                                        other_pos < op_pos && other.source_index().is_some()
                                    });
                                if source_before_reset {
                                    self.error(
                                        format!("region#{}", region_index(*region)),
                                        PlanErrorKind::RegionLifetime,
                                        "loop-iteration region reset must precede source operations at its header",
                                    );
                                }
                            }
                        }
                    }
                    if total_resets != 1 {
                        self.error(
                            format!("region#{}", region_index(*region)),
                            PlanErrorKind::RegionLifetime,
                            format!(
                                "loop-iteration region requires exactly one header reset, found {total_resets}"
                            ),
                        );
                    }
                }
                RegionKind::Function => {
                    if exit_blocks.is_empty() {
                        self.error(
                            format!("region#{}", region_index(*region)),
                            PlanErrorKind::RegionLifetime,
                            "function region is used but the function has no exit block to reset it",
                        );
                    }
                    for exit in &exit_blocks {
                        if cfg
                            .loops
                            .iter()
                            .any(|loop_info| loop_info.body.contains(exit))
                        {
                            self.error(
                                format!("region#{}", region_index(*region)),
                                PlanErrorKind::RegionLifetime,
                                "function region reset cannot execute inside a loop",
                            );
                        }
                        let Some(plan_block) =
                            self.plan.blocks.iter().find(|block| block.block == *exit)
                        else {
                            self.error(
                                format!("region#{}", region_index(*region)),
                                PlanErrorKind::RegionLifetime,
                                "function exit block has no plan block for the region reset",
                            );
                            continue;
                        };
                        let reset_positions: Vec<usize> = plan_block
                            .ops
                            .iter()
                            .enumerate()
                            .filter_map(|(position, op)| {
                                matches!(
                                    op,
                                    PlanOp::RegionReset { region: r, .. } if *r == *region
                                )
                                .then_some(position)
                            })
                            .collect();
                        if reset_positions.is_empty() {
                            self.error(
                                format!("region#{}", region_index(*region)),
                                PlanErrorKind::RegionLifetime,
                                "function region reset is missing on a function exit path",
                            );
                        } else if reset_positions.len() > 1 {
                            self.error(
                                format!("region#{}", region_index(*region)),
                                PlanErrorKind::RegionLifetime,
                                "function region has duplicate resets in one exit block",
                            );
                        } else {
                            let reset_pos = reset_positions[0];
                            let source_after_reset =
                                plan_block.ops.iter().enumerate().any(|(other_pos, other)| {
                                    other_pos > reset_pos && other.source_index().is_some()
                                });
                            if source_after_reset {
                                self.error(
                                    format!("region#{}", region_index(*region)),
                                    PlanErrorKind::RegionLifetime,
                                    "function region reset must follow all source operations in an exit block",
                                );
                            }
                        }
                    }
                    for plan_block in &self.plan.blocks {
                        if exit_blocks.contains(&plan_block.block) {
                            continue;
                        }
                        if plan_block.ops.iter().any(|op| {
                            matches!(
                                op,
                                PlanOp::RegionReset { region: r, .. } if *r == *region
                            )
                        }) {
                            self.error(
                                format!("region#{}", region_index(*region)),
                                PlanErrorKind::RegionLifetime,
                                "function region reset is only allowed in function exit blocks",
                            );
                        }
                    }
                }
                RegionKind::Static | RegionKind::Heap | RegionKind::Host => {
                    for plan_block in &self.plan.blocks {
                        if plan_block.ops.iter().any(|op| {
                            matches!(
                                op,
                                PlanOp::RegionReset { region: r, .. } if *r == *region
                            )
                        }) {
                            self.error(
                                format!("region#{}", region_index(*region)),
                                PlanErrorKind::RegionLifetime,
                                "region kind does not use a scope reset",
                            );
                        }
                    }
                }
            }
        }
        for plan_block in &self.plan.blocks {
            for op in &plan_block.ops {
                if let PlanOp::RegionReset { region, .. } = op {
                    if !self.region_exists(*region) {
                        continue;
                    }
                    if !used_by_values.contains(region) {
                        self.error(
                            format!("region#{}", region_index(*region)),
                            PlanErrorKind::RegionLifetime,
                            "region reset targets a region that no value strategy uses",
                        );
                    }
                }
            }
        }
    }

    fn check_regions(&mut self) {
        let cfg = Cfg::new(&self.plan.source);
        for planned in self.plan.values.clone() {
            if let Some(region) = planned.planned_facts.region
                && !self.region_exists(region)
            {
                self.error(
                    self.value_subject(planned.value),
                    PlanErrorKind::UnknownRegion,
                    "planned region fact refers to an unknown region",
                );
            }
            if let StrategyPlan::Selected {
                strategy: MemoryStrategy::Region(region),
                ..
            } = &planned.strategy
            {
                if planned.planned_facts.region != Some(*region) {
                    self.error(
                        self.value_subject(planned.value),
                        PlanErrorKind::RegionLifetime,
                        "region strategy disagrees with the planned region fact",
                    );
                }
                if !self.region_exists(*region) {
                    self.error(
                        self.value_subject(planned.value),
                        PlanErrorKind::UnknownRegion,
                        "region strategy refers to an unknown region",
                    );
                    continue;
                }
                let plan_region = &self.plan.regions[region_index(*region)];
                match plan_region.kind {
                    RegionKind::Function => {
                        if plan_region.scope_block != Some(self.plan.source.entry) {
                            self.error(
                                self.value_subject(planned.value),
                                PlanErrorKind::RegionLifetime,
                                "function region strategy uses a non-entry scope",
                            );
                        }
                        self.check_function_region_uses(&planned, *region);
                    }
                    RegionKind::LoopIteration => {
                        let Some(header) = plan_region.scope_block else {
                            self.error(
                                self.value_subject(planned.value),
                                PlanErrorKind::RegionLifetime,
                                "loop-iteration region has no scope header",
                            );
                            continue;
                        };
                        self.check_loop_region_uses(&planned, *region, header, &cfg);
                    }
                    RegionKind::Static | RegionKind::Heap | RegionKind::Host => {
                        // Outer-lifetime regions do not impose a function-return restriction.
                    }
                }
            }
        }
    }

    fn return_or_fail_uses_value(&self, value: ValueId) -> bool {
        for (_, block) in self.plan.source.blocks.iter() {
            if let Some(term) = &block.term {
                match term {
                    Terminator::Return { value: v } if *v == value => return true,
                    Terminator::Fail { error, .. } if *error == value => return true,
                    Terminator::Defect(defect) => match &defect.message {
                        DefectMessage::Value(v) if *v == value => return true,
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
        false
    }

    fn check_function_region_uses(&mut self, planned: &PlanValue, region: crate::ir::RegionId) {
        if self.return_or_fail_uses_value(planned.value) {
            self.error(
                self.value_subject(planned.value),
                PlanErrorKind::RegionLifetime,
                "value in a function region is returned or used by a failing path",
            );
        }
        if planned.constraints.escape == EscapeState::Escaping || planned.constraints.returned {
            self.error(
                self.value_subject(planned.value),
                PlanErrorKind::RegionLifetime,
                "escaping value cannot use a function-region strategy",
            );
        }
        let _ = region;
    }

    fn loop_region_aliases(&self, root: ValueId) -> Vec<ValueId> {
        let source = &self.plan.source;
        let mut alias_pairs: Vec<(ValueId, ValueId)> = Vec::new();
        for (_, block) in source.blocks.iter() {
            for inst in &block.insts {
                let Some(result) = inst.result else {
                    continue;
                };
                let alias_operand = match &inst.op {
                    InstOp::Share { value } | InstOp::ReprConvert { value, .. } => Some(*value),
                    InstOp::ArraySetUnique { array, .. } => Some(*array),
                    InstOp::ArrayGet { array, .. } | InstOp::ArrayGetProven { array, .. }
                        if source.values[result].facts.ty.holds_heap_reference() =>
                    {
                        Some(*array)
                    }
                    InstOp::RecordGet { base, .. }
                        if source.values[result].facts.ty.holds_heap_reference() =>
                    {
                        Some(*base)
                    }
                    InstOp::EnumField { value, .. }
                        if source.values[result].facts.ty.holds_heap_reference() =>
                    {
                        Some(*value)
                    }
                    _ => None,
                };
                if let Some(operand) = alias_operand {
                    alias_pairs.push((result, operand));
                }
            }
        }
        let mut aliases = vec![root];
        loop {
            let mut changed = false;
            for (result, operand) in &alias_pairs {
                if aliases.contains(result) && !aliases.contains(operand) {
                    aliases.push(*operand);
                    changed = true;
                }
                if aliases.contains(operand) && !aliases.contains(result) {
                    aliases.push(*result);
                    changed = true;
                }
            }
            for (_, block) in source.blocks.iter() {
                let Some(term) = &block.term else {
                    continue;
                };
                for branch in term.branches() {
                    if u32::from(branch.target.into_raw()) as usize >= source.blocks.len() {
                        continue;
                    }
                    let target = &source.blocks[branch.target];
                    for (index, arg) in branch.args.iter().enumerate() {
                        if !aliases.contains(arg) {
                            continue;
                        }
                        if let Some(param) = target.params.get(index)
                            && !aliases.contains(param)
                        {
                            aliases.push(*param);
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        aliases
    }

    fn note_loop_use(
        &mut self,
        root: ValueId,
        aliases: &[ValueId],
        block: BlockId,
        loop_info: &super::cfg::LoopInfo,
        value: ValueId,
        what: &str,
    ) {
        if aliases.contains(&value)
            && (block == loop_info.header || !loop_info.body.contains(&block))
        {
            self.error(
                self.value_subject(root),
                PlanErrorKind::RegionLifetime,
                format!("loop-region value is used outside the loop iteration {what}"),
            );
        }
    }

    fn check_loop_region_uses(
        &mut self,
        planned: &PlanValue,
        region: crate::ir::RegionId,
        header: BlockId,
        cfg: &Cfg,
    ) {
        let Some(loop_info) = cfg.loops.iter().find(|l| l.header == header) else {
            self.error(
                self.value_subject(planned.value),
                PlanErrorKind::RegionLifetime,
                "loop region scope is not a loop header",
            );
            return;
        };
        let source = &self.plan.source;
        let mut def_block: Option<BlockId> = None;
        for (bid, block) in source.blocks.iter() {
            for inst in &block.insts {
                if inst.result == Some(planned.value) {
                    def_block = Some(bid);
                }
            }
        }
        let Some(def_block) = def_block else {
            self.error(
                self.value_subject(planned.value),
                PlanErrorKind::RegionLifetime,
                "loop-region value has no instruction definition inside the loop",
            );
            return;
        };
        if def_block == header || !loop_info.body.contains(&def_block) {
            self.error(
                self.value_subject(planned.value),
                PlanErrorKind::RegionLifetime,
                "loop-region value is not defined inside the loop body",
            );
        }
        let aliases = self.loop_region_aliases(planned.value);
        for (bid, block) in source.blocks.iter() {
            for inst in &block.insts {
                for (value, what) in inst_operand_values(&inst.op) {
                    self.note_loop_use(planned.value, &aliases, bid, loop_info, value, what);
                }
                if aliases
                    .iter()
                    .any(|alias| is_store_operand(&inst.op, *alias))
                {
                    self.error(
                        self.value_subject(planned.value),
                        PlanErrorKind::RegionLifetime,
                        "loop-region value or an alias is stored into a container and may outlive its iteration",
                    );
                }
            }
            if let Some(term) = &block.term {
                match term {
                    Terminator::Br(branch) => {
                        self.check_loop_branch_use(
                            planned.value,
                            &aliases,
                            bid,
                            branch,
                            loop_info,
                            header,
                        );
                    }
                    Terminator::CondBr {
                        cond,
                        then_branch,
                        else_branch,
                    } => {
                        self.note_loop_use(
                            planned.value,
                            &aliases,
                            bid,
                            loop_info,
                            *cond,
                            "condition",
                        );
                        self.check_loop_branch_use(
                            planned.value,
                            &aliases,
                            bid,
                            then_branch,
                            loop_info,
                            header,
                        );
                        self.check_loop_branch_use(
                            planned.value,
                            &aliases,
                            bid,
                            else_branch,
                            loop_info,
                            header,
                        );
                    }
                    Terminator::Guard { cond, pass, fail } => {
                        self.note_loop_use(planned.value, &aliases, bid, loop_info, *cond, "guard");
                        if let Some(branch) = pass {
                            self.check_loop_branch_use(
                                planned.value,
                                &aliases,
                                bid,
                                branch,
                                loop_info,
                                header,
                            );
                        }
                        if let Some(branch) = fail {
                            self.check_loop_branch_use(
                                planned.value,
                                &aliases,
                                bid,
                                branch,
                                loop_info,
                                header,
                            );
                        }
                    }
                    Terminator::Defect(defect) => match &defect.message {
                        DefectMessage::Value(value) => {
                            if aliases.contains(value) {
                                self.error(
                                    self.value_subject(planned.value),
                                    PlanErrorKind::RegionLifetime,
                                    "loop-region value is used as a defect message",
                                );
                            }
                        }
                        DefectMessage::ArraySetOutOfRange { index, size } => {
                            self.note_loop_use(
                                planned.value,
                                &aliases,
                                bid,
                                loop_info,
                                *index,
                                "defect message",
                            );
                            self.note_loop_use(
                                planned.value,
                                &aliases,
                                bid,
                                loop_info,
                                *size,
                                "defect message",
                            );
                        }
                        _ => {}
                    },
                    Terminator::Fail { error, .. } => {
                        self.note_loop_use(
                            planned.value,
                            &aliases,
                            bid,
                            loop_info,
                            *error,
                            "failure edge",
                        );
                    }
                    Terminator::Return { value } => {
                        self.note_loop_use(
                            planned.value,
                            &aliases,
                            bid,
                            loop_info,
                            *value,
                            "return",
                        );
                    }
                    Terminator::Unreachable => {}
                }
            }
        }
        // A loop-iteration region must be reset at its header scope.
        let header_block = self.plan.blocks.iter().find(|block| block.block == header);
        let has_reset = header_block
            .map(|block| {
                block.ops.iter().any(|op| {
                    matches!(
                        op,
                        PlanOp::RegionReset { region: r, .. } if *r == region
                    )
                })
            })
            .unwrap_or(false);
        if !has_reset {
            self.error(
                self.value_subject(planned.value),
                PlanErrorKind::RegionLifetime,
                "loop-iteration region has no reset at its header scope",
            );
        }
    }

    fn check_loop_branch_use(
        &mut self,
        root: ValueId,
        aliases: &[ValueId],
        source_block: BlockId,
        branch: &crate::ir::Branch,
        loop_info: &super::cfg::LoopInfo,
        header: BlockId,
    ) {
        let crosses_boundary = branch.args.iter().any(|arg| aliases.contains(arg))
            && (!loop_info.body.contains(&source_block)
                || branch.target == header
                || !loop_info.body.contains(&branch.target));
        if crosses_boundary {
            self.error(
                self.value_subject(root),
                PlanErrorKind::RegionLifetime,
                "loop-region value or an alias crosses an iteration boundary through a branch argument",
            );
        }
    }

    fn check_static_ownership(&mut self) {
        if self.plan.static_ownership.is_some() {
            let constraints = self.plan.function_constraints;
            if constraints.call_may_fail != ConstraintState::Known(false)
                || constraints.call_may_suspend != ConstraintState::Known(false)
                || constraints.call_host_interaction
                || constraints.call_has_with_release
            {
                self.error(
                    "static ownership",
                    PlanErrorKind::UnjustifiedDecision,
                    "static ownership is not eligible for a function with direct call constraints",
                );
            }
        }
        let input = PlanInput {
            functions: vec![FunctionInput::with_metadata(
                self.plan.source.clone(),
                self.plan.function_metadata.clone(),
            )],
            calls: Vec::new(),
        };
        let analysis = match analyze_input(&input) {
            Ok(analysis) => analysis,
            Err(error) => {
                self.error(
                    "source analysis",
                    PlanErrorKind::ConstraintMismatch,
                    format!("static ownership source analysis failed: {error}"),
                );
                return;
            }
        };
        let expected = super::ownership::plan_static_ownership(
            &self.plan.source,
            &self.plan.function_metadata,
            &analysis.analyses[0],
        )
        .map(|analysis| analysis.plan);
        match (&self.plan.static_ownership, expected) {
            (None, _) => {
                for guard in &self.plan.guards {
                    if guard.resolution != GuardResolution::Runtime {
                        self.error(
                            format!("guard#{}", guard.id),
                            PlanErrorKind::InvalidOperation,
                            "guard resolution requires a recorded static ownership plan",
                        );
                    }
                }
                for planned in &self.plan.values {
                    if matches!(
                        planned.strategy,
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::StaticOwned,
                            ..
                        }
                    ) {
                        self.error(
                            format!("%{}", value_index(planned.value)),
                            PlanErrorKind::UnjustifiedDecision,
                            "static-owned strategy requires a recorded static ownership plan",
                        );
                    }
                }
            }
            (Some(_), None) => {
                self.error(
                    "static ownership",
                    PlanErrorKind::UnjustifiedDecision,
                    "recorded static ownership plan is not justified by the source function",
                );
            }
            (Some(recorded), Some(expected)) => {
                if recorded != &expected {
                    self.error(
                        "static ownership",
                        PlanErrorKind::UnjustifiedDecision,
                        "recorded static ownership plan disagrees with the re-derived analysis",
                    );
                }
                for guard in &self.plan.guards {
                    let expected_resolution = expected
                        .probe_decisions
                        .iter()
                        .find(|decision| {
                            decision.block == guard.block && decision.probe == guard.cond
                        })
                        .map(|decision| match decision.resolution {
                            StaticProbeResolution::AlwaysPass => GuardResolution::AlwaysPass,
                            StaticProbeResolution::AlwaysFail => GuardResolution::AlwaysFail,
                        })
                        .unwrap_or(GuardResolution::Runtime);
                    if guard.resolution != expected_resolution {
                        self.error(
                            format!("guard#{}", guard.id),
                            PlanErrorKind::InvalidOperation,
                            "guard resolution disagrees with the static ownership plan",
                        );
                    }
                }
                for entry in &self.plan.blocks {
                    for op in &entry.ops {
                        match op {
                            PlanOp::RcShare { .. } => self.error(
                                format!("block#{}", block_index(entry.block)),
                                PlanErrorKind::UnsoundDropDecision,
                                "static ownership plan may not keep a reference-counted Share",
                            ),
                            PlanOp::Release { .. } => self.error(
                                format!("block#{}", block_index(entry.block)),
                                PlanErrorKind::UnsoundDropDecision,
                                "static ownership plan may not keep a reference-counted release",
                            ),
                            PlanOp::Alias { .. } => self.error(
                                format!("block#{}", block_index(entry.block)),
                                PlanErrorKind::InvalidOperation,
                                "static ownership plan resolves Shares explicitly, not through an unsupported Alias",
                            ),
                            PlanOp::RegionReset { .. } => self.error(
                                format!("block#{}", block_index(entry.block)),
                                PlanErrorKind::InvalidOperation,
                                "static ownership plan may not keep a region reset",
                            ),
                            PlanOp::Observe { .. } => self.error(
                                format!("block#{}", block_index(entry.block)),
                                PlanErrorKind::InvalidOperation,
                                "static ownership plan may not keep an observation event",
                            ),
                            _ => {}
                        }
                    }
                }
                let mut entry_ops: Vec<ValueId> = Vec::new();
                for block in &self.plan.blocks {
                    for op in &block.ops {
                        if let PlanOp::StaticEntryCopy { param } = op {
                            if block.block != self.plan.source.entry {
                                self.error(
                                    format!("block#{}", block_index(block.block)),
                                    PlanErrorKind::InvalidOperation,
                                    "static entry copies must be emitted in the entry block",
                                );
                            }
                            entry_ops.push(*param);
                        }
                    }
                }
                if entry_ops != expected.entry_copies {
                    self.error(
                        "static ownership",
                        PlanErrorKind::InvalidOperation,
                        "static entry copy operations disagree with the static ownership plan",
                    );
                }
                for planned in &self.plan.values {
                    let managed = type_has_managed_heap_verify(&planned.ty);
                    match &planned.strategy {
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::StaticOwned,
                            ..
                        } => {
                            if !managed {
                                self.error(
                                    format!("%{}", value_index(planned.value)),
                                    PlanErrorKind::UnjustifiedDecision,
                                    "static-owned strategy is only valid for heap-bearing values",
                                );
                            }
                            let expected_ownership =
                                if expected.statically_owned.contains(&planned.value) {
                                    Some(Ownership::Unique)
                                } else {
                                    planned.input_facts.ownership
                                };
                            if planned.planned_facts.ownership != expected_ownership {
                                self.error(
                                    format!("%{}", value_index(planned.value)),
                                    PlanErrorKind::OwnershipAgreement,
                                    "static-owned planned ownership disagrees with the static ownership plan",
                                );
                            }
                            let mut expected_facts = planned.input_facts.clone();
                            expected_facts.ownership = expected_ownership;
                            if planned.planned_facts != expected_facts {
                                self.error(
                                    format!("%{}", value_index(planned.value)),
                                    PlanErrorKind::FactStrengthening,
                                    "static-owned planned facts must preserve every input fact except proved unique ownership",
                                );
                            }
                        }
                        StrategyPlan::RcFallback { .. }
                        | StrategyPlan::Deopt { .. }
                        | StrategyPlan::Selected {
                            strategy: MemoryStrategy::ReferenceCounted,
                            ..
                        } => {
                            self.error(
                                format!("%{}", value_index(planned.value)),
                                PlanErrorKind::UnjustifiedDecision,
                                "static pure-data plan may not keep an RC/deopt value strategy",
                            );
                        }
                        _ => {
                            if managed {
                                self.error(
                                    format!("%{}", value_index(planned.value)),
                                    PlanErrorKind::UnjustifiedDecision,
                                    "heap-bearing value in a static pure-data plan must use the static-owned strategy",
                                );
                            }
                        }
                    }
                }
                for (bid, block) in self.plan.source.blocks.iter() {
                    let mut ownership_probes = Vec::new();
                    for inst in &block.insts {
                        if let InstOp::OwnershipUnique { .. } = inst.op
                            && let Some(result) = inst.result
                        {
                            ownership_probes.push(result);
                        }
                    }
                    let plan_block = self.plan.blocks.iter().find(|b| b.block == bid);
                    if let Some(plan_block) = plan_block {
                        for probe in ownership_probes {
                            let count = plan_block
                                .ops
                                .iter()
                                .filter(|op| {
                                    matches!(
                                        op,
                                        PlanOp::ElideOwnershipProbe { result: Some(r), .. }
                                            if *r == probe
                                    )
                                })
                                .count();
                            if count != 1 {
                                self.error(
                                    format!("block#{}", block_index(bid)),
                                    PlanErrorKind::InvalidOperation,
                                    "every ownership probe in a static plan must be elided exactly once",
                                );
                            }
                        }
                        for op in &plan_block.ops {
                            if let Some(index) = op.source_index() {
                                let Some(inst) = block.insts.get(index) else {
                                    continue;
                                };
                                match &inst.op {
                                    InstOp::Share { .. }
                                        if !matches!(
                                            op,
                                            PlanOp::StaticShareMove { .. }
                                                | PlanOp::StaticShareCopy { .. }
                                        ) =>
                                    {
                                        self.error(
                                            format!("block#{}", block_index(bid)),
                                            PlanErrorKind::InvalidOperation,
                                            "a source Share in a static plan must be resolved as an explicit move or copy",
                                        );
                                    }
                                    InstOp::ArraySetUnique {
                                        unique_guard: Some(guard),
                                        ..
                                    } if expected.probe_decisions.iter().any(|decision| {
                                        decision.probe == *guard
                                            && decision.resolution
                                                == StaticProbeResolution::AlwaysPass
                                    }) && !matches!(op, PlanOp::StaticSetUnique { .. }) =>
                                    {
                                        self.error(
                                            format!("block#{}", block_index(bid)),
                                            PlanErrorKind::InvalidOperation,
                                            "a statically unique store must remove its runtime uniqueness guard",
                                        );
                                    }
                                    InstOp::Drop { .. }
                                        if !matches!(op, PlanOp::ElideDrop { .. }) =>
                                    {
                                        self.error(
                                            format!("block#{}", block_index(bid)),
                                            PlanErrorKind::UnsoundDropDecision,
                                            "a pure-data drop in a static plan must be elided",
                                        );
                                    }
                                    _ if matches!(op, PlanOp::StaticSetUnique { .. }) => {
                                        let valid = matches!(
                                            &inst.op,
                                            InstOp::ArraySetUnique {
                                                unique_guard: Some(guard),
                                                ..
                                            } if expected.probe_decisions.iter().any(|decision| {
                                                decision.probe == *guard
                                                    && decision.resolution
                                                        == StaticProbeResolution::AlwaysPass
                                            })
                                        );
                                        if !valid {
                                            self.error(
                                                format!("block#{}", block_index(bid)),
                                                PlanErrorKind::InvalidOperation,
                                                "StaticSetUnique requires a pass-resolved guarded ArraySetUnique",
                                            );
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn check_values(&mut self) {
        for planned in self.plan.values.clone() {
            self.check_value(&planned);
        }
        for (value, _) in self.plan.source.values.iter() {
            if self.plan.value(value).is_none() {
                // Already reported by structure; still keep the value-based checks local.
                continue;
            }
        }
    }

    fn check_value(&mut self, planned: &PlanValue) {
        let subject = self.value_subject(planned.value);
        let decision = self.plan.decision(planned.decision);
        let Some(decision) = decision else {
            self.error(
                subject.clone(),
                PlanErrorKind::MissingDecision,
                "plan value has no decision log record",
            );
            return;
        };
        if decision.subject != DecisionSubject::Value(planned.value)
            || decision.kind != DecisionKind::ValuePlan
        {
            self.error(
                subject.clone(),
                PlanErrorKind::UnjustifiedDecision,
                "value decision record has a different subject or kind",
            );
        }
        if decision.fact_transitions != planned.fact_transitions {
            self.error(
                subject.clone(),
                PlanErrorKind::FactTransitionInvalid,
                "value fact transitions disagree with the decision log record",
            );
        }
        self.check_fact_transitions(&subject, planned, decision);
        self.check_planned_facts(&subject, planned);
        self.check_shape(&subject, planned);
        self.check_strategy(&subject, planned, decision);
        self.check_aggregate(&subject, planned);
        self.check_release_plan(&subject, planned);
    }

    fn check_fact_transitions(
        &mut self,
        subject: &str,
        planned: &PlanValue,
        decision: &DecisionRecord,
    ) {
        let mut seen: Vec<Option<&PlanFactTransition>> = vec![None; FactKind::ALL.len()];
        for transition in &decision.fact_transitions {
            let Some(index) = FactKind::ALL
                .iter()
                .position(|kind| *kind == transition.kind)
            else {
                self.error(
                    subject,
                    PlanErrorKind::FactTransitionInvalid,
                    "fact transition names an unknown fact kind",
                );
                continue;
            };
            if seen[index].is_some() {
                self.error(
                    subject,
                    PlanErrorKind::FactTransitionInvalid,
                    format!("duplicate transition for fact {}", transition.kind),
                );
            }
            seen[index] = Some(transition);
        }
        for (index, kind) in FactKind::ALL.into_iter().enumerate() {
            let old_fact = planned.input_facts.fact(kind);
            let new_fact = planned.planned_facts.fact(kind);
            match (&old_fact, &new_fact) {
                (Some(_), _) | (_, Some(_)) if seen[index].is_none() => {
                    self.error(
                        subject,
                        PlanErrorKind::FactTransitionIncomplete,
                        format!(
                            "fact {} is present but has no keep/kill/derive transition",
                            kind
                        ),
                    );
                    continue;
                }
                _ => {}
            }
            let Some(transition) = seen[index] else {
                continue;
            };
            match &transition.action {
                PlanFactAction::Keep => {
                    if old_fact.is_none() || new_fact.is_none() || old_fact != new_fact {
                        self.error(
                            subject,
                            PlanErrorKind::FactTransitionInvalid,
                            format!("Keep for fact {kind} does not match the old and new facts"),
                        );
                    }
                }
                PlanFactAction::Kill { reason } => {
                    if old_fact.is_none() {
                        self.error(
                            subject,
                            PlanErrorKind::FactTransitionInvalid,
                            format!("Kill for fact {kind} targets an absent fact"),
                        );
                    }
                    if new_fact.is_some() {
                        self.error(
                            subject,
                            PlanErrorKind::FactTransitionInvalid,
                            format!("Kill for fact {kind} leaves a new fact present"),
                        );
                    }
                    if reason.trim().is_empty() {
                        self.error(
                            subject,
                            PlanErrorKind::FactTransitionInvalid,
                            format!("Kill for fact {kind} has an empty reason"),
                        );
                    }
                }
                PlanFactAction::Derive {
                    fact,
                    proof,
                    sources,
                } => {
                    if proof.trim().is_empty() {
                        self.error(
                            subject,
                            PlanErrorKind::FactTransitionInvalid,
                            format!("Derive for fact {kind} has an empty proof"),
                        );
                    }
                    if sources.is_empty()
                        || sources.iter().any(|source| !self.value_exists(*source))
                    {
                        self.error(
                            subject,
                            PlanErrorKind::FactTransitionInvalid,
                            format!("Derive for fact {kind} must name existing source values"),
                        );
                    }
                    if fact.kind() != kind || new_fact.as_ref() != Some(fact) {
                        self.error(
                            subject,
                            PlanErrorKind::FactTransitionInvalid,
                            format!("Derive for fact {kind} does not match the planned fact"),
                        );
                    }
                }
            }
        }
        // Facts that were present on the old value may never silently disappear.
        for kind in FactKind::ALL {
            if planned.input_facts.fact(kind).is_some()
                && planned.planned_facts.fact(kind).is_none()
            {
                let killed = planned.fact_transitions.iter().any(|transition| {
                    transition.kind == kind
                        && matches!(transition.action, PlanFactAction::Kill { .. })
                });
                if !killed {
                    self.error(
                        subject,
                        PlanErrorKind::FactTransitionIncomplete,
                        format!("source fact {kind} is lost without a kill transition"),
                    );
                }
            }
        }
        if planned.planned_facts.ty != planned.input_facts.ty {
            self.error(
                subject,
                PlanErrorKind::FactStrengthening,
                "plan value may not change its type",
            );
        }
    }

    fn check_planned_facts(&mut self, subject: &str, planned: &PlanValue) {
        let new = &planned.planned_facts;
        let old = &planned.input_facts;
        if new.repr != planned.shape.repr() {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                "planned representation disagrees with the shape plan representation",
            );
        }
        if !repr_matches_type(&new.ty, new.repr) {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                format!(
                    "planned representation {} is incompatible with type {}",
                    new.repr, new.ty
                ),
            );
        }
        if let Some(layout) = &new.element_layout {
            match &new.ty {
                Type::Array(elem) => {
                    if !array_layout_valid(elem, layout) {
                        self.error(
                            subject,
                            PlanErrorKind::UnsupportedRepresentation,
                            "planned array element layout is invalid for the element type",
                        );
                    }
                }
                _ => {
                    self.error(
                        subject,
                        PlanErrorKind::UnsupportedRepresentation,
                        "element layout fact is present on a non-array value",
                    );
                }
            }
        }
        if !matches!(planned.strategy, StrategyPlan::Deopt { .. })
            && let Some(layout) = planned.shape.array_layout()
            && matches!(new.ty, Type::Array(_))
            && new.element_layout.as_ref() != Some(&layout)
        {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                "planned array element layout disagrees with the shape plan",
            );
        }
        self.check_planned_fact_preservation(subject, planned);
        // Effects and defects rows must remain separate and may not lose possibility.
        if let Some(effects) = &new.effects
            && effects
                .atoms()
                .iter()
                .any(|atom| matches!(atom, crate::facts::RowAtom::Defect(_)))
        {
            self.error(
                subject,
                PlanErrorKind::FactTransitionInvalid,
                "planned effects row contains a defect atom",
            );
        }
        if let Some(defects) = &new.defects
            && defects
                .atoms()
                .iter()
                .any(|atom| matches!(atom, crate::facts::RowAtom::Effect(_)))
        {
            self.error(
                subject,
                PlanErrorKind::FactTransitionInvalid,
                "planned defects row contains an effect atom",
            );
        }
        match (&old.effects, &new.effects) {
            (Some(old_row), Some(new_row)) => {
                if !row_contains(new_row, old_row) {
                    self.error(
                        subject,
                        PlanErrorKind::FactStrengthening,
                        "planned effects row removes a possible effect",
                    );
                }
            }
            (Some(_), None) => self.error(
                subject,
                PlanErrorKind::FactStrengthening,
                "planned effects row disappears",
            ),
            (None, Some(_)) => self.error(
                subject,
                PlanErrorKind::FactStrengthening,
                "planned effects row is created from an unknown row",
            ),
            (None, None) => {}
        }
        match (&old.defects, &new.defects) {
            (Some(old_row), Some(new_row)) => {
                if !row_contains(new_row, old_row) {
                    self.error(
                        subject,
                        PlanErrorKind::FactStrengthening,
                        "planned defects row removes a possible defect",
                    );
                }
            }
            (Some(_), None) => self.error(
                subject,
                PlanErrorKind::FactStrengthening,
                "planned defects row disappears",
            ),
            (None, Some(_)) => self.error(
                subject,
                PlanErrorKind::FactStrengthening,
                "planned defects row is created from an unknown row",
            ),
            (None, None) => {}
        }
        if let (Some(old_range), Some(new_range)) = (old.range, new.range)
            && new_range != old_range
            && (new_range.lo > old_range.lo || new_range.hi < old_range.hi)
        {
            let derived = planned.fact_transitions.iter().any(|transition| {
                transition.kind == FactKind::Range
                    && matches!(
                        &transition.action,
                        PlanFactAction::Derive { proof, .. } if !proof.trim().is_empty()
                    )
            });
            if !derived {
                self.error(
                    subject,
                    PlanErrorKind::FactStrengthening,
                    "planned range is narrower without a derivation proof",
                );
            }
        }
        if let StrategyPlan::Deopt { .. } = &planned.strategy
            && old != new
        {
            self.error(
                subject,
                PlanErrorKind::FactStrengthening,
                "deopt value must keep its input facts unchanged",
            );
        }
        if old.ownership == Some(Ownership::Unique) && new.ownership == Some(Ownership::Unique) {
            // keep is checked by transitions; no new uniqueness is claimed here
        }
    }

    /// Mirrors the planner's preservation rules for non-deopt value plans. A same-representation
    /// plan emits no conversion, so the materialised value keeps the source facts and the planned
    /// facts may differ only by an ownership proof. A representation-changing plan becomes a
    /// `ReprConvert`, which preserves the facts and region eligibility checked here (also checked
    /// on the materialised Low SSA instruction).
    fn check_planned_fact_preservation(&mut self, subject: &str, planned: &PlanValue) {
        if matches!(planned.strategy, StrategyPlan::Deopt { .. }) {
            return;
        }
        let old = &planned.input_facts;
        let new = &planned.planned_facts;
        if new.repr == old.repr {
            if new.element_layout != old.element_layout {
                self.error(
                    subject,
                    PlanErrorKind::UnsupportedRepresentation,
                    "same-representation plan must preserve the input array element layout because materialisation emits no conversion",
                );
            }
            if new.region != old.region
                || new.range != old.range
                || new.sizes != old.sizes
                || new.effects != old.effects
                || new.defects != old.defects
                || new.provenance != old.provenance
            {
                self.error(
                    subject,
                    PlanErrorKind::UnsupportedRepresentation,
                    "same-representation plan must preserve all input facts except an ownership proof because materialisation emits no conversion",
                );
            }
            if new.ownership != old.ownership
                && !matches!(
                    (&planned.strategy, new.ownership),
                    (
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::Borrowed,
                            ..
                        },
                        Some(Ownership::Borrowed)
                    ) | (
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::Unique,
                            ..
                        },
                        Some(Ownership::Unique)
                    ) | (
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::StaticOwned,
                            ..
                        },
                        Some(Ownership::Unique)
                    )
                )
            {
                self.error(
                    subject,
                    PlanErrorKind::OwnershipAgreement,
                    "same-representation plan may change ownership only to a Borrowed or Unique ownership proof",
                );
            }
            return;
        }
        if conversion_kind(old.repr, new.repr).is_none() {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                format!(
                    "planned representation change from {} to {} has no explicit conversion",
                    old.repr, new.repr
                ),
            );
        }
        if new.ownership != old.ownership {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                "representation-changing plan must preserve the input ownership fact",
            );
        }
        if new.range != old.range {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                "representation-changing plan must preserve the input range fact",
            );
        }
        if new.sizes != old.sizes {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                "representation-changing plan must preserve the input size facts",
            );
        }
        if new.element_layout != old.element_layout {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                "representation-changing plan must preserve the input array element layout",
            );
        }
        if new.effects != old.effects {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                "representation-changing plan must preserve the input effects row",
            );
        }
        if new.defects != old.defects {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                "representation-changing plan must preserve the input defects row",
            );
        }
        if let (Some(old_region), Some(new_region)) = (old.region, new.region)
            && old_region != new_region
        {
            self.error(
                subject,
                PlanErrorKind::RegionLifetime,
                "representation-changing plan may not change the value's region fact",
            );
        }
        let introduces_region = old.region.is_none() && new.region.is_some();
        if (introduces_region || old.region.is_some()) && new.ownership != Some(Ownership::Unique) {
            self.error(
                subject,
                PlanErrorKind::RegionLifetime,
                "representation conversion touching a region fact requires Unique ownership",
            );
        }
        if introduces_region
            && (old.region.is_some()
                || old.ownership != Some(Ownership::Unique)
                || !planned.constraints.fresh_allocation)
        {
            self.error(
                subject,
                PlanErrorKind::RegionLifetime,
                "representation conversion may introduce a region fact only on a uniquely owned fresh allocation",
            );
        }
    }

    fn check_shape(&mut self, subject: &str, planned: &PlanValue) {
        let repr = planned.planned_facts.repr;
        if planned.shape.repr() != repr {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                "shape representation disagrees with planned facts",
            );
        }
        if !self.shape_matches_type(&planned.shape, &planned.ty) {
            self.error(
                subject,
                PlanErrorKind::UnsupportedRepresentation,
                format!(
                    "shape plan does not match type {} with representation {}",
                    planned.ty, repr
                ),
            );
        }
        let obligations = planned.constraints.obligations;
        let release = planned.shape.release();
        if obligations.requires_rc() {
            let ok = match &planned.strategy {
                StrategyPlan::RcFallback { .. } => release == ShapeRelease::ReferenceCounted,
                StrategyPlan::Deopt { .. } => release == ShapeRelease::Deopt,
                _ => false,
            };
            if !ok {
                self.error(
                    subject,
                    PlanErrorKind::UnsoundDropDecision,
                    "release-obligated value must keep reference-counted or deopt shape release",
                );
            }
        } else if obligations.has_boundary() {
            if release == ShapeRelease::NoDrop {
                self.error(
                    subject,
                    PlanErrorKind::UnsoundDropDecision,
                    "boundary or unknown obligation may not use a no-drop shape",
                );
            }
        } else {
            match &planned.strategy {
                StrategyPlan::Selected { strategy, .. } => match strategy {
                    MemoryStrategy::Borrowed => {
                        if release != ShapeRelease::NoDrop
                            && release != ShapeRelease::ContainsRelease
                        {
                            self.error(
                                subject,
                                PlanErrorKind::UnsoundDropDecision,
                                "borrowed value must have no per-value release",
                            );
                        }
                    }
                    MemoryStrategy::Region(_) => {
                        if release != ShapeRelease::RegionBulk {
                            self.error(
                                subject,
                                PlanErrorKind::UnsoundDropDecision,
                                "region strategy must have region-bulk release",
                            );
                        }
                    }
                    MemoryStrategy::Unique => {
                        if release != ShapeRelease::UniqueRelease {
                            self.error(
                                subject,
                                PlanErrorKind::UnsoundDropDecision,
                                "unique strategy must have unique-release shape",
                            );
                        }
                    }
                    MemoryStrategy::Stack | MemoryStrategy::Inline => {
                        if !matches!(
                            release,
                            ShapeRelease::NoDrop | ShapeRelease::ContainsRelease
                        ) {
                            self.error(
                                subject,
                                PlanErrorKind::UnsoundDropDecision,
                                "inline/stack value has a non-inline release shape",
                            );
                        }
                    }
                    MemoryStrategy::StaticOwned => {
                        if release != ShapeRelease::NoDrop {
                            self.error(
                                subject,
                                PlanErrorKind::UnsoundDropDecision,
                                "static pure-data strategy requires a no-drop shape",
                            );
                        }
                    }
                    MemoryStrategy::ReferenceCounted => {
                        if release != ShapeRelease::ReferenceCounted {
                            self.error(
                                subject,
                                PlanErrorKind::UnsoundDropDecision,
                                "reference-counted strategy needs reference-counted release",
                            );
                        }
                    }
                },
                StrategyPlan::RcFallback { .. } => {
                    if release != ShapeRelease::ReferenceCounted {
                        self.error(
                            subject,
                            PlanErrorKind::UnsoundDropDecision,
                            "RC fallback must have reference-counted shape release",
                        );
                    }
                }
                StrategyPlan::Deopt { .. } => {
                    if release != ShapeRelease::Deopt {
                        self.error(
                            subject,
                            PlanErrorKind::UnsoundDropDecision,
                            "deopt value must keep deopt release shape",
                        );
                    }
                }
            }
        }
    }

    fn shape_matches_type(&self, shape: &ShapePlan, ty: &Type) -> bool {
        match (shape, ty) {
            (ShapePlan::Scalar { repr, .. }, Type::Int | Type::Bool | Type::Float) => {
                repr_matches_type(ty, *repr)
            }
            (ShapePlan::String { repr, .. }, Type::String) => repr_matches_type(ty, *repr),
            (ShapePlan::Opaque { repr, .. }, Type::Error) => repr_matches_type(ty, *repr),
            (ShapePlan::Record { repr, fields, .. }, Type::Record(tys)) => {
                repr_matches_type(ty, *repr)
                    && fields.len() == tys.len()
                    && fields
                        .iter()
                        .zip(tys)
                        .all(|(field, field_ty)| self.shape_matches_type(field, field_ty))
            }
            (ShapePlan::Sum { repr, variants, .. }, Type::Sum(var_tys)) => {
                repr_matches_type(ty, *repr)
                    && variants.len() == var_tys.len()
                    && variants.iter().zip(var_tys).all(|(fields, tys)| {
                        fields.len() == tys.len()
                            && fields
                                .iter()
                                .zip(tys)
                                .all(|(field, field_ty)| self.shape_matches_type(field, field_ty))
                    })
            }
            (
                ShapePlan::Array {
                    repr,
                    element,
                    layout,
                    ..
                },
                Type::Array(elem_ty),
            ) => {
                repr_matches_type(ty, *repr)
                    && self.shape_matches_type(element, elem_ty)
                    && array_layout_valid(elem_ty, layout)
            }
            _ => false,
        }
    }

    fn check_strategy(&mut self, subject: &str, planned: &PlanValue, decision: &DecisionRecord) {
        let obligations = planned.constraints.obligations;
        if decision.fallback.is_none() {
            self.error(
                subject,
                PlanErrorKind::MissingFallback,
                "value decision has no fallback",
            );
        }
        if let Some(fallback) = &decision.fallback {
            self.check_fallback(subject, fallback);
        }
        if decision.rule.trim().is_empty() {
            self.error(
                subject,
                PlanErrorKind::UnjustifiedDecision,
                "value decision has an empty rule",
            );
        }
        if obligations.requires_rc() && matches!(planned.strategy, StrategyPlan::Selected { .. }) {
            self.error(
                subject,
                PlanErrorKind::UnsoundDropDecision,
                "value with a finalizer or with-release obligation may not select a non-RC strategy",
            );
        }
        if (obligations.host_boundary || obligations.untracked)
            && !matches!(planned.strategy, StrategyPlan::Deopt { .. })
        {
            self.error(
                subject,
                PlanErrorKind::UnjustifiedDecision,
                "host-boundary or untracked value must deopt",
            );
        }
        match &planned.strategy {
            StrategyPlan::Deopt { reason } => {
                if reason.detail.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::MissingFallback,
                        "deopt reason is empty",
                    );
                }
                if planned.input_facts != planned.planned_facts {
                    self.error(
                        subject,
                        PlanErrorKind::FactStrengthening,
                        "deopt must preserve input facts",
                    );
                }
                if let Some(fallback) = &decision.fallback
                    && !fallback_is_deopt(fallback)
                {
                    self.error(
                        subject,
                        PlanErrorKind::UnjustifiedDecision,
                        "deopt decision must carry a deopt fallback path",
                    );
                }
            }
            StrategyPlan::RcFallback { reason, .. } => {
                if reason.detail.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::MissingFallback,
                        "reference-counted fallback reason is empty",
                    );
                }
                if let Some(fallback) = &decision.fallback
                    && !fallback_has_rc(fallback)
                {
                    self.error(
                        subject,
                        PlanErrorKind::UnjustifiedDecision,
                        "RC fallback decision must carry a reference-counted fallback path",
                    );
                }
            }
            StrategyPlan::Selected { strategy, rule, .. } => {
                if rule.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::UnjustifiedDecision,
                        "selected strategy has an empty rule",
                    );
                }
                if !obligations.is_pure_data() {
                    self.error(
                        subject,
                        PlanErrorKind::UnsoundDropDecision,
                        "selected non-RC strategy is not allowed on a value with an obligation",
                    );
                }
                let function_safe = function_constraints_safe(self.plan.function_constraints);
                let inline_shell = type_is_pure_inline_shell_verify(&planned.ty);
                match strategy {
                    MemoryStrategy::Stack | MemoryStrategy::Inline => {
                        if !inline_shell && !function_safe {
                            self.error(
                                subject,
                                PlanErrorKind::UnjustifiedDecision,
                                "heap fast strategy requires function constraints with no fail, suspend or host interaction",
                            );
                        }
                        if planned.constraints.escape == EscapeState::Unknown {
                            self.error(
                                subject,
                                PlanErrorKind::UnjustifiedDecision,
                                "inline or stack strategy cannot be justified with unknown escape",
                            );
                        }
                    }
                    MemoryStrategy::Borrowed => {
                        if !function_safe {
                            self.error(
                                subject,
                                PlanErrorKind::UnjustifiedDecision,
                                "borrowed strategy requires function constraints with no fail, suspend or host interaction",
                            );
                        }
                        if planned.planned_facts.ownership != Some(Ownership::Borrowed) {
                            self.error(
                                subject,
                                PlanErrorKind::OwnershipAgreement,
                                "borrowed strategy requires planned ownership Borrowed",
                            );
                        }
                        if !planned.constraints.read_only
                            || planned.constraints.escape != EscapeState::NonEscaping
                            || planned.constraints.call_escaping
                            || planned.constraints.call_escape_unknown
                        {
                            self.error(
                                subject,
                                PlanErrorKind::UnjustifiedDecision,
                                "borrowed strategy requires a non-escaping read-only use proof",
                            );
                        }
                    }
                    MemoryStrategy::Unique => {
                        if !function_safe {
                            self.error(
                                subject,
                                PlanErrorKind::UnjustifiedDecision,
                                "unique strategy requires function constraints with no fail, suspend or host interaction",
                            );
                        }
                        if !planned.constraints.proven_unique
                            || planned.planned_facts.ownership != Some(Ownership::Unique)
                        {
                            self.error(
                                subject,
                                PlanErrorKind::OwnershipAgreement,
                                "unique strategy requires a static or derived shared-free uniqueness proof and planned Unique ownership",
                            );
                        }
                        if planned.constraints.shares > 0
                            || planned.constraints.stored_into_container
                            || planned.constraints.escape == EscapeState::Unknown
                        {
                            self.error(
                                subject,
                                PlanErrorKind::UnjustifiedDecision,
                                "unique strategy is not justified for shared, stored or unknown-escape value",
                            );
                        }
                        let ownership_kept = planned.input_facts.ownership
                            == Some(Ownership::Unique)
                            && planned.fact_transitions.iter().any(|transition| {
                                transition.kind == FactKind::Ownership
                                    && transition.action == PlanFactAction::Keep
                            });
                        let ownership_derived = planned.fact_transitions.iter().any(|transition| {
                            transition.kind == FactKind::Ownership
                                && matches!(
                                    &transition.action,
                                    PlanFactAction::Derive {
                                        fact: Fact::Ownership(Ownership::Unique),
                                        proof,
                                        sources,
                                    } if !proof.trim().is_empty() && !sources.is_empty()
                                )
                        });
                        if planned.input_facts.ownership == Some(Ownership::Unique) {
                            if !ownership_kept {
                                self.error(
                                    subject,
                                    PlanErrorKind::OwnershipAgreement,
                                    "unique strategy must keep the static Unique ownership fact",
                                );
                            }
                        } else if !ownership_derived {
                            self.error(
                                subject,
                                PlanErrorKind::OwnershipAgreement,
                                "derived unique strategy must record a Derived Unique ownership transition",
                            );
                        }
                    }
                    MemoryStrategy::StaticOwned => {
                        if self.plan.static_ownership.is_none() {
                            self.error(
                                subject,
                                PlanErrorKind::UnjustifiedDecision,
                                "static-owned strategy requires a recorded static ownership plan",
                            );
                        }
                        if !obligations.is_pure_data() {
                            self.error(
                                subject,
                                PlanErrorKind::UnsoundDropDecision,
                                "static-owned strategy requires pure-data obligations",
                            );
                        }
                    }
                    MemoryStrategy::Region(region) => {
                        if !function_safe {
                            self.error(
                                subject,
                                PlanErrorKind::UnjustifiedDecision,
                                "region strategy requires function constraints with no fail, suspend or host interaction",
                            );
                        }
                        if planned.planned_facts.region != Some(*region) {
                            self.error(
                                subject,
                                PlanErrorKind::RegionLifetime,
                                "region strategy requires the planned region fact",
                            );
                        }
                        if !self.region_exists(*region) {
                            self.error(
                                subject,
                                PlanErrorKind::UnknownRegion,
                                "region strategy names an unknown region",
                            );
                        }
                        if !planned.constraints.fresh_allocation
                            || planned.constraints.escape != EscapeState::NonEscaping
                            || planned.constraints.returned
                            || planned.constraints.call_escaping
                            || planned.constraints.call_escape_unknown
                            || planned.constraints.ownership_observable
                            || planned.constraints.share_rc_required
                            || planned.constraints.stored_into_container
                        {
                            self.error(
                                subject,
                                PlanErrorKind::RegionLifetime,
                                "region strategy requires a fresh non-escaping, non-stored allocation with no ownership-count observation or reference-counted Share use",
                            );
                        }
                    }
                    MemoryStrategy::ReferenceCounted => {}
                }
                if matches!(
                    planned.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Unique,
                        ..
                    }
                ) {
                    let range_ok = plan_transitions_derive_or_keep(planned, FactKind::Ownership);
                    if !range_ok {
                        self.error(
                            subject,
                            PlanErrorKind::OwnershipAgreement,
                            "unique strategy ownership fact is not kept or derived",
                        );
                    }
                }
            }
        }
    }

    fn check_aggregate(&mut self, subject: &str, planned: &PlanValue) {
        self.check_fallback(subject, &planned.aggregate.fallback);
        match &planned.aggregate.usage {
            AggregateUsage::ReuseInPlace { .. } => {
                if planned.input_facts.ownership != Some(Ownership::Unique)
                    || planned.constraints.mutations == 0
                    || planned.constraints.shares > 0
                    || planned.constraints.escape != EscapeState::NonEscaping
                {
                    self.error(
                        subject,
                        PlanErrorKind::UnjustifiedDecision,
                        "aggregate reuse requires proven unique, non-escaping mutation",
                    );
                }
            }
            AggregateUsage::Destructure { .. } => {
                if planned.constraints.escape != EscapeState::NonEscaping {
                    self.error(
                        subject,
                        PlanErrorKind::UnjustifiedDecision,
                        "aggregate destructuring requires non-escaping uses",
                    );
                }
            }
            AggregateUsage::Deopt { reason } => {
                if reason.detail.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::MissingFallback,
                        "aggregate deopt reason is empty",
                    );
                }
            }
            AggregateUsage::KeepValue => {}
        }
    }

    fn check_release_plan(&mut self, subject: &str, planned: &PlanValue) {
        let obligations = planned.constraints.obligations;
        let drop_points: Vec<&ReleasePoint> = self
            .plan
            .release_points
            .iter()
            .filter(
                |point| matches!(point.kind, ReleaseKind::Drop { value } if value == planned.value),
            )
            .collect();
        if matches!(
            planned.strategy,
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Borrowed,
                ..
            }
        ) && !drop_points.is_empty()
        {
            self.error(
                subject,
                PlanErrorKind::UnsoundDropDecision,
                "borrowed value cannot elide a source Drop release",
            );
        }
        let with_points: Vec<&ReleasePoint> = self
            .plan
            .release_points
            .iter()
            .filter(|point| matches!(point.kind, ReleaseKind::WithRelease { .. }))
            .collect();
        match &planned.release {
            ReleasePlan::Deopt { reason } => {
                if reason.detail.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::MissingFallback,
                        "release deopt reason is empty",
                    );
                }
                if !matches!(planned.strategy, StrategyPlan::Deopt { .. }) {
                    self.error(
                        subject,
                        PlanErrorKind::UnsoundDropDecision,
                        "release deopt requires a deopt strategy",
                    );
                }
            }
            ReleasePlan::Explicit { sites, reason } => {
                if reason.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::MissingReleasePoint,
                        "explicit release plan has an empty reason",
                    );
                }
                for site in sites {
                    if self.plan.release_point(*site).is_none() {
                        self.error(
                            subject,
                            PlanErrorKind::UnknownValue,
                            "explicit release plan names an unknown release point",
                        );
                    }
                }
                if obligations.finalizer || obligations.with_release {
                    if !matches!(
                        planned.strategy,
                        StrategyPlan::RcFallback { .. } | StrategyPlan::Deopt { .. }
                    ) {
                        self.error(
                            subject,
                            PlanErrorKind::UnsoundDropDecision,
                            "finalizer/with value must keep reference counting or deopt",
                        );
                    }
                    for point in &drop_points {
                        if !point.preserved || !sites.contains(&point.id) {
                            self.error(
                                subject,
                                PlanErrorKind::MissingReleasePoint,
                                format!(
                                    "drop release point {} of a release-obligated value is not preserved",
                                    point.id
                                ),
                            );
                        }
                    }
                    if obligations.with_release {
                        for point in &with_points {
                            if !point.preserved || !sites.contains(&point.id) {
                                self.error(
                                    subject,
                                    PlanErrorKind::MissingReleasePoint,
                                    format!(
                                        "with release point {} of a release-obligated value is not preserved",
                                        point.id
                                    ),
                                );
                            }
                        }
                    }
                }
                match &planned.strategy {
                    StrategyPlan::RcFallback { .. } => {
                        for point in &drop_points {
                            if !point.preserved || !sites.contains(&point.id) {
                                self.error(
                                    subject,
                                    PlanErrorKind::MissingReleasePoint,
                                    format!("RC fallback omits drop release point {}", point.id),
                                );
                            }
                        }
                    }
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Unique,
                        ..
                    } => {
                        for point in &drop_points {
                            if !point.preserved || !sites.contains(&point.id) {
                                self.error(
                                    subject,
                                    PlanErrorKind::MissingReleasePoint,
                                    format!(
                                        "unique strategy omits drop release point {}",
                                        point.id
                                    ),
                                );
                            }
                        }
                    }
                    StrategyPlan::Deopt { .. } => {
                        for point in &drop_points {
                            if !point.preserved || !sites.contains(&point.id) {
                                self.error(
                                    subject,
                                    PlanErrorKind::MissingReleasePoint,
                                    format!("deopt omits drop release point {}", point.id),
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
            ReleasePlan::RegionReclaimed { region, reason } => {
                if reason.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::MissingReleasePoint,
                        "region release reason is empty",
                    );
                }
                if !matches!(
                    planned.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Region(r),
                        ..
                    } if r == *region
                ) {
                    self.error(
                        subject,
                        PlanErrorKind::RegionLifetime,
                        "region release plan requires the matching region strategy",
                    );
                }
                for point in &drop_points {
                    if point.preserved {
                        self.error(
                            subject,
                            PlanErrorKind::UnsoundDropDecision,
                            "region-reclaimed pure value still has a preserved drop",
                        );
                    }
                }
            }
            ReleasePlan::NoReleaseNeeded { reason } => {
                if reason.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::MissingReleasePoint,
                        "no-release reason is empty",
                    );
                }
                if obligations.requires_rc()
                    || planned.planned_facts.ownership == Some(Ownership::Unique)
                        && matches!(
                            planned.strategy,
                            StrategyPlan::Selected {
                                strategy: MemoryStrategy::Region(_),
                                ..
                            }
                        )
                {
                    self.error(
                        subject,
                        PlanErrorKind::UnsoundDropDecision,
                        "no-release plan is not allowed for a release-obligated or region value",
                    );
                }
                for point in &drop_points {
                    if point.preserved {
                        self.error(
                            subject,
                            PlanErrorKind::UnsoundDropDecision,
                            "no-release plan has a preserved drop",
                        );
                    }
                }
            }
        }
    }

    fn check_guards(&mut self) {
        let source = &self.plan.source;
        let mut seen = vec![false; self.plan.guards.len()];
        for guard in &self.plan.guards {
            let index = guard.id as usize;
            if index >= seen.len() || seen[index] {
                self.error(
                    format!("guard#{}", guard.id),
                    PlanErrorKind::InvalidGuardFallback,
                    "guard id is out of range or duplicated",
                );
            } else {
                seen[index] = true;
            }
            if !self.block_exists(guard.block) {
                self.error(
                    format!("guard#{}", guard.id),
                    PlanErrorKind::UnknownBlock,
                    "guard block does not exist",
                );
                continue;
            }
            let Some(term) = &source.blocks[guard.block].term else {
                self.error(
                    format!("guard#{}", guard.id),
                    PlanErrorKind::InvalidGuardFallback,
                    "guard block has no terminator",
                );
                continue;
            };
            match term {
                Terminator::Guard {
                    cond,
                    pass: Some(pass),
                    fail: Some(fail),
                } => {
                    if *cond != guard.cond || pass.target != guard.pass || fail.target != guard.fail
                    {
                        self.error(
                            format!("guard#{}", guard.id),
                            PlanErrorKind::InvalidGuardFallback,
                            "plan guard disagrees with the source guard condition or branches",
                        );
                    }
                }
                _ => self.error(
                    format!("guard#{}", guard.id),
                    PlanErrorKind::InvalidGuardFallback,
                    "plan guard block is not an explicit source Guard",
                ),
            }
            match &guard.fallback {
                None => self.error(
                    format!("guard#{}", guard.id),
                    PlanErrorKind::MissingFallback,
                    "plan guard has no fallback",
                ),
                Some(fallback) => self.check_fallback(&format!("guard#{}", guard.id), fallback),
            }
            if guard.reason.trim().is_empty() {
                self.error(
                    format!("guard#{}", guard.id),
                    PlanErrorKind::InvalidGuardFallback,
                    "plan guard has an empty reason",
                );
            }
        }
    }

    fn check_fallback(&mut self, subject: &str, fallback: &FallbackPlan) {
        match fallback {
            FallbackPlan::Guarded {
                guard,
                fail_block,
                fallback,
                detail,
            } => {
                if detail.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::InvalidGuardFallback,
                        "guarded fallback has an empty detail",
                    );
                }
                if !self.value_exists(*guard) {
                    self.error(
                        subject,
                        PlanErrorKind::InvalidGuardFallback,
                        "guarded fallback names an unknown guard value",
                    );
                }
                if !self.block_exists(*fail_block) {
                    self.error(
                        subject,
                        PlanErrorKind::InvalidGuardFallback,
                        "guarded fallback fail block does not exist",
                    );
                }
                let matches_guard = self.plan.guards.iter().any(|guard_entry| {
                    guard_entry.cond == *guard && guard_entry.fail == *fail_block
                });
                if !matches_guard {
                    self.error(
                        subject,
                        PlanErrorKind::InvalidGuardFallback,
                        "guarded fallback does not match a recorded plan guard and its fail block",
                    );
                }
                self.check_fallback(subject, fallback);
            }
            FallbackPlan::ReferenceCounted {
                reason,
                release_sites,
            } => {
                if reason.detail.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::MissingFallback,
                        "reference-counted fallback reason is empty",
                    );
                }
                for site in release_sites {
                    if self.plan.release_point(*site).is_none() {
                        self.error(
                            subject,
                            PlanErrorKind::MissingReleasePoint,
                            "fallback names an unknown release point",
                        );
                    }
                }
            }
            FallbackPlan::Deopt { reason } => {
                if reason.detail.trim().is_empty() {
                    self.error(
                        subject,
                        PlanErrorKind::MissingFallback,
                        "deopt fallback reason is empty",
                    );
                }
            }
        }
    }

    fn check_release_points(&mut self) {
        let source = &self.plan.source;
        let mut seen: Vec<bool> = vec![false; self.plan.release_points.len()];
        for point in &self.plan.release_points {
            let index = point.id as usize;
            if index >= seen.len() || seen[index] {
                self.error(
                    format!("release#{}", point.id),
                    PlanErrorKind::ReleaseOrder,
                    "release point id is out of range or duplicated",
                );
            } else {
                seen[index] = true;
            }
            if !self.block_exists(point.block) {
                self.error(
                    format!("release#{}", point.id),
                    PlanErrorKind::UnknownBlock,
                    "release point block does not exist",
                );
                continue;
            }
            let block = &source.blocks[point.block];
            let Some(inst) = block.insts.get(point.inst_index) else {
                self.error(
                    format!("release#{}", point.id),
                    PlanErrorKind::ReleaseOrder,
                    "release point instruction index is out of range",
                );
                continue;
            };
            match &point.kind {
                ReleaseKind::Drop { value } => {
                    match &inst.op {
                        InstOp::Drop { value: inst_value } if inst_value == value => {}
                        _ => {
                            self.error(
                                format!("release#{}", point.id),
                                PlanErrorKind::ReleaseOrder,
                                "drop release point does not name the source Drop instruction",
                            );
                        }
                    }
                    let Some(planned) = self.plan_value(*value) else {
                        self.error(
                            format!("release#{}", point.id),
                            PlanErrorKind::UnknownValue,
                            "drop release point names a value without a plan",
                        );
                        continue;
                    };
                    let obligations = planned.constraints.obligations;
                    let (expected_obligation, expected_preserved) = if obligations.finalizer {
                        (ReleaseObligation::Finalizer, true)
                    } else if obligations.with_release {
                        (ReleaseObligation::WithRelease, true)
                    } else {
                        match &planned.strategy {
                            StrategyPlan::RcFallback { .. } => {
                                (ReleaseObligation::ReferenceCounted, true)
                            }
                            StrategyPlan::Deopt { .. } => (ReleaseObligation::Deopt, true),
                            StrategyPlan::Selected { strategy, .. } => match strategy {
                                MemoryStrategy::Unique => (ReleaseObligation::UniqueStorage, true),
                                MemoryStrategy::Region(_) => (ReleaseObligation::RegionBulk, false),
                                MemoryStrategy::Stack
                                | MemoryStrategy::Inline
                                | MemoryStrategy::Borrowed
                                | MemoryStrategy::StaticOwned => {
                                    (ReleaseObligation::PureStorage, false)
                                }
                                MemoryStrategy::ReferenceCounted => {
                                    (ReleaseObligation::ReferenceCounted, true)
                                }
                            },
                        }
                    };
                    if point.obligation != expected_obligation
                        || point.preserved != expected_preserved
                    {
                        self.error(
                            format!("release#{}", point.id),
                            PlanErrorKind::UnsoundDropDecision,
                            "release point obligation or preservation disagrees with the value plan",
                        );
                    }
                    if obligations.requires_rc() && !point.preserved {
                        self.error(
                            format!("release#{}", point.id),
                            PlanErrorKind::MissingReleasePoint,
                            "finalizer or with release point is not preserved",
                        );
                    }
                }
                ReleaseKind::WithRelease { order, detail } => {
                    match &inst.op {
                        InstOp::Observe(event)
                            if event.kind == EventKind::WithRelease
                                && event.order == *order
                                && &event.detail == detail => {}
                        _ => self.error(
                            format!("release#{}", point.id),
                            PlanErrorKind::ReleaseOrder,
                            "with-release point does not match the source observation",
                        ),
                    }
                    if point.obligation != ReleaseObligation::WithRelease || !point.preserved {
                        self.error(
                            format!("release#{}", point.id),
                            PlanErrorKind::MissingReleasePoint,
                            "with-release observation must be preserved with WithRelease obligation",
                        );
                    }
                }
            }
            if point.reason.trim().is_empty() {
                self.error(
                    format!("release#{}", point.id),
                    PlanErrorKind::MissingReleasePoint,
                    "release point has an empty reason",
                );
            }
        }
    }

    fn check_ops_and_blocks(&mut self) {
        let source = &self.plan.source;
        for plan_block in &self.plan.blocks {
            if !self.block_exists(plan_block.block) {
                continue;
            }
            let source_block = &source.blocks[plan_block.block];
            let subject = format!("block#{}", block_index(plan_block.block));
            if plan_block.terminator.as_ref() != source_block.term.as_ref() {
                self.error(
                    subject.clone(),
                    PlanErrorKind::ReleaseOrder,
                    "plan block terminator differs from the source terminator",
                );
            }
            let mut next_source_index = 0usize;
            let mut last_op_slice: Vec<usize> = Vec::new();
            for op in &plan_block.ops {
                if let Some(index) = op.source_index() {
                    last_op_slice.push(index);
                }
            }
            if last_op_slice.len() != source_block.insts.len() {
                self.error(
                    subject.clone(),
                    PlanErrorKind::InvalidOperation,
                    format!(
                        "plan block has {} source-indexed operations for {} source instructions",
                        last_op_slice.len(),
                        source_block.insts.len()
                    ),
                );
            }
            for (expected, actual) in last_op_slice.iter().enumerate() {
                if *actual != expected {
                    self.error(
                        subject.clone(),
                        PlanErrorKind::ReleaseOrder,
                        "plan block operations are not in source instruction order",
                    );
                    break;
                }
                next_source_index = expected + 1;
            }
            let _ = next_source_index;
            for op in &plan_block.ops {
                match op {
                    PlanOp::Source {
                        source_index,
                        result,
                        op,
                    } => {
                        if let Some(inst) = source_block.insts.get(*source_index) {
                            if inst.result != *result || inst.op != *op {
                                self.error(
                                    subject.clone(),
                                    PlanErrorKind::InvalidOperation,
                                    "Source plan op does not match the source instruction",
                                );
                            }
                        } else {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::InvalidOperation,
                                "Source plan op index is out of range",
                            );
                        }
                    }
                    PlanOp::Alias {
                        source_index,
                        result,
                        value,
                    } => {
                        if let Some(inst) = source_block.insts.get(*source_index) {
                            match &inst.op {
                                InstOp::Share { value: share_value } if share_value == value => {
                                    if inst.result != *result {
                                        self.error(
                                            subject.clone(),
                                            PlanErrorKind::InvalidOperation,
                                            "Alias result disagrees with source Share result",
                                        );
                                    }
                                }
                                _ => self.error(
                                    subject.clone(),
                                    PlanErrorKind::InvalidOperation,
                                    "Alias does not correspond to a source Share",
                                ),
                            }
                        } else {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::InvalidOperation,
                                "Alias plan op index is out of range",
                            );
                        }
                        let source_plan = self.plan_value(*value);
                        let result_plan = result.and_then(|r| self.plan_value(r));
                        let source_non_owning = source_plan.is_some_and(|pv| {
                            matches!(
                                pv.strategy,
                                StrategyPlan::Selected {
                                    strategy: MemoryStrategy::Borrowed | MemoryStrategy::Region(_),
                                    ..
                                }
                            ) && !pv.constraints.ownership_observable
                        });
                        let result_borrowed = result_plan.is_some_and(|pv| {
                            matches!(
                                pv.strategy,
                                StrategyPlan::Selected {
                                    strategy: MemoryStrategy::Borrowed,
                                    ..
                                }
                            ) && !pv.constraints.ownership_observable
                                && pv.planned_facts.ownership == Some(Ownership::Borrowed)
                        });
                        if !(source_non_owning && result_borrowed) {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::UnsoundDropDecision,
                                "Alias elides Share only when both values are proved non-ownership-observable and the result is a Borrowed view",
                            );
                        }
                    }
                    PlanOp::RcShare {
                        source_index,
                        result,
                        value,
                    } => {
                        if let Some(inst) = source_block.insts.get(*source_index) {
                            match &inst.op {
                                InstOp::Share { value: share_value } if share_value == value => {}
                                _ => self.error(
                                    subject.clone(),
                                    PlanErrorKind::InvalidOperation,
                                    "RcShare does not correspond to a source Share",
                                ),
                            }
                            if inst.result != *result {
                                self.error(
                                    subject.clone(),
                                    PlanErrorKind::InvalidOperation,
                                    "RcShare result disagrees with source Share result",
                                );
                            }
                        } else {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::InvalidOperation,
                                "RcShare plan op index is out of range",
                            );
                        }
                    }
                    PlanOp::Release {
                        source_index,
                        release,
                        value,
                    } => {
                        let Some(point) = self.plan.release_point(*release) else {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::UnknownValue,
                                "Release plan op names an unknown release point",
                            );
                            continue;
                        };
                        if point.block != plan_block.block
                            || point.inst_index != *source_index
                            || !point.preserved
                        {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::ReleaseOrder,
                                "Release plan op is not at its preserved source position",
                            );
                        }
                        match point.kind {
                            ReleaseKind::Drop { value: point_value } if point_value == *value => {}
                            _ => self.error(
                                subject.clone(),
                                PlanErrorKind::ReleaseOrder,
                                "Release plan op value disagrees with its release point",
                            ),
                        }
                    }
                    PlanOp::Observe {
                        source_index,
                        event,
                    } => {
                        if let Some(inst) = source_block.insts.get(*source_index) {
                            match &inst.op {
                                InstOp::Observe(source_event) if source_event == event => {}
                                _ => self.error(
                                    subject.clone(),
                                    PlanErrorKind::ReleaseOrder,
                                    "Observe plan op does not match the source observation",
                                ),
                            }
                        } else {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::ReleaseOrder,
                                "Observe plan op index is out of range",
                            );
                        }
                    }
                    PlanOp::ElideDrop {
                        source_index,
                        value,
                        reason,
                    } => {
                        if let Some(inst) = source_block.insts.get(*source_index) {
                            match &inst.op {
                                InstOp::Drop { value: drop_value } if drop_value == value => {}
                                _ => self.error(
                                    subject.clone(),
                                    PlanErrorKind::UnsoundDropDecision,
                                    "ElideDrop does not correspond to a source Drop",
                                ),
                            }
                        } else {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::UnsoundDropDecision,
                                "ElideDrop index is out of range",
                            );
                        }
                        if reason.trim().is_empty() {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::MissingReleasePoint,
                                "ElideDrop has an empty reason",
                            );
                        }
                        if let Some(planned) = self.plan_value(*value).cloned() {
                            if planned.constraints.obligations.requires_rc() {
                                self.error(
                                    subject.clone(),
                                    PlanErrorKind::UnsoundDropDecision,
                                    "ElideDrop removes a release-obligated value's drop",
                                );
                            }
                            if let StrategyPlan::Selected {
                                strategy: MemoryStrategy::Region(region),
                                ..
                            } = planned.strategy
                            {
                                let has_reset = self.plan.blocks.iter().any(|block| {
                                    block.ops.iter().any(|op| {
                                        matches!(
                                            op,
                                            PlanOp::RegionReset { region: r, .. } if *r == region
                                        )
                                    })
                                });
                                if !has_reset {
                                    self.error(
                                        subject.clone(),
                                        PlanErrorKind::UnsoundDropDecision,
                                        "region-reclaimed drop elision requires a region reset",
                                    );
                                }
                            }
                        }
                    }
                    PlanOp::StaticEntryCopy { param } => {
                        if !self
                            .plan
                            .static_ownership
                            .as_ref()
                            .is_some_and(|static_plan| static_plan.entry_copies.contains(param))
                        {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::InvalidOperation,
                                "static entry copy does not match the static ownership plan",
                            );
                        }
                    }
                    PlanOp::StaticShareMove {
                        source_index,
                        result,
                        value,
                    }
                    | PlanOp::StaticShareCopy {
                        source_index,
                        result,
                        value,
                    } => {
                        let is_move = matches!(op, PlanOp::StaticShareMove { .. });
                        if let Some(inst) = source_block.insts.get(*source_index) {
                            match &inst.op {
                                InstOp::Share { value: share_value } if share_value == value => {
                                    if inst.result != *result {
                                        self.error(
                                            subject.clone(),
                                            PlanErrorKind::InvalidOperation,
                                            "static Share result disagrees with source Share result",
                                        );
                                    }
                                }
                                _ => self.error(
                                    subject.clone(),
                                    PlanErrorKind::InvalidOperation,
                                    "static Share resolution does not correspond to a source Share",
                                ),
                            }
                        } else {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::InvalidOperation,
                                "static Share plan op index is out of range",
                            );
                        }
                        let expected_mode = if is_move {
                            StaticShareMode::Move
                        } else {
                            StaticShareMode::Copy
                        };
                        if !self
                            .plan
                            .static_ownership
                            .as_ref()
                            .is_some_and(|static_plan| {
                                static_plan.share_decisions.iter().any(|decision| {
                                    decision.block == plan_block.block
                                        && decision.inst_index == *source_index
                                        && decision.result == *result
                                        && decision.value == *value
                                        && decision.mode == expected_mode
                                })
                            })
                        {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::UnjustifiedDecision,
                                "static Share resolution disagrees with the static ownership plan",
                            );
                        }
                    }
                    PlanOp::ElideOwnershipProbe {
                        source_index,
                        result,
                    } => {
                        if let Some(inst) = source_block.insts.get(*source_index) {
                            match &inst.op {
                                InstOp::OwnershipUnique { .. } if inst.result == *result => {}
                                _ => self.error(
                                    subject.clone(),
                                    PlanErrorKind::InvalidOperation,
                                    "elided ownership probe does not correspond to a source OwnershipUnique",
                                ),
                            }
                        } else {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::InvalidOperation,
                                "elided ownership probe index is out of range",
                            );
                        }
                        if !self
                            .plan
                            .static_ownership
                            .as_ref()
                            .is_some_and(|static_plan| {
                                static_plan.probe_decisions.iter().any(|decision| {
                                    decision.block == plan_block.block
                                        && decision.inst_index == *source_index
                                        && decision.probe == result.unwrap_or(decision.probe)
                                })
                            })
                        {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::UnjustifiedDecision,
                                "elided ownership probe is not recorded in the static ownership plan",
                            );
                        }
                    }
                    PlanOp::StaticSetUnique {
                        source_index,
                        result,
                        array,
                        index,
                        value,
                        bounds_guard,
                    } => {
                        let mut source_probe = None;
                        if let Some(inst) = source_block.insts.get(*source_index) {
                            match &inst.op {
                                InstOp::ArraySetUnique {
                                    array: sa,
                                    index: si,
                                    value: sv,
                                    bounds_guard: sb,
                                    unique_guard: Some(guard),
                                } if inst.result == *result
                                    && sa == array
                                    && si == index
                                    && sv == value
                                    && sb == bounds_guard => source_probe = Some(*guard),
                                _ => self.error(
                                    subject.clone(),
                                    PlanErrorKind::InvalidOperation,
                                    "static unique store does not correspond to a guarded source ArraySetUnique",
                                ),
                            }
                        } else {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::InvalidOperation,
                                "static unique store index is out of range",
                            );
                        }
                        if self.plan.static_ownership.is_none() {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::InvalidOperation,
                                "static unique store requires a recorded static ownership plan",
                            );
                        } else if let Some(probe) = source_probe
                            && !self
                                .plan
                                .static_ownership
                                .as_ref()
                                .is_some_and(|static_plan| {
                                    static_plan.probe_decisions.iter().any(|decision| {
                                        decision.probe == probe
                                            && decision.value == *array
                                            && decision.resolution
                                                == StaticProbeResolution::AlwaysPass
                                    })
                                })
                        {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::UnjustifiedDecision,
                                "static unique store requires a pass-resolved ownership probe in the recorded static ownership plan",
                            );
                        }
                    }
                    PlanOp::RegionReset {
                        source_index,
                        region,
                    } => {
                        if !self.region_exists(*region) {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::UnknownRegion,
                                "RegionReset names an unknown region",
                            );
                        }
                        if let Some(index) = source_index
                            && *index >= source_block.insts.len()
                        {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::InvalidOperation,
                                "RegionReset source index is out of range",
                            );
                        }
                    }
                }
            }
            // Every source observation and drop must be represented in order.
            for (inst_index, inst) in source_block.insts.iter().enumerate() {
                match &inst.op {
                    InstOp::Observe(source_event) => {
                        let present = plan_block.ops.iter().any(|op| {
                            matches!(
                                op,
                                PlanOp::Observe { source_index, event }
                                    if *source_index == inst_index && event == source_event
                            )
                        });
                        if !present {
                            self.error(
                                subject.clone(),
                                PlanErrorKind::MissingReleasePoint,
                                format!("observation at instruction {inst_index} is missing"),
                            );
                        }
                    }
                    InstOp::Drop { value } => {
                        let mut point_preserved = None;
                        for point in &self.plan.release_points {
                            if point.block == plan_block.block
                                && point.inst_index == inst_index
                                && matches!(point.kind, ReleaseKind::Drop { value: v } if v == *value)
                            {
                                point_preserved = Some(point.preserved);
                            }
                        }
                        match point_preserved {
                            Some(true) => {
                                let preserved = plan_block.ops.iter().any(|op| {
                                    matches!(
                                        op,
                                        PlanOp::Release { source_index, .. }
                                            if *source_index == inst_index
                                    ) && matches!(
                                        op,
                                        PlanOp::Release { release, .. } if self
                                            .plan
                                            .release_point(*release)
                                            .map(|point| point.preserved)
                                            .unwrap_or(false)
                                    )
                                });
                                if !preserved {
                                    self.error(
                                        subject.clone(),
                                        PlanErrorKind::MissingReleasePoint,
                                        format!(
                                            "preserved drop at instruction {inst_index} is missing"
                                        ),
                                    );
                                }
                            }
                            Some(false) => {
                                let elided = plan_block.ops.iter().any(|op| {
                                    matches!(
                                        op,
                                        PlanOp::ElideDrop { source_index, .. }
                                            if *source_index == inst_index
                                    )
                                });
                                if !elided {
                                    self.error(
                                        subject.clone(),
                                        PlanErrorKind::ReleaseOrder,
                                        format!(
                                            "elided drop at instruction {inst_index} is missing"
                                        ),
                                    );
                                }
                            }
                            None => self.error(
                                subject.clone(),
                                PlanErrorKind::MissingReleasePoint,
                                format!("drop at instruction {inst_index} has no release point"),
                            ),
                        }
                    }
                    _ => {}
                }
            }
            // Kinds of source-indexed ops must match their source instruction kind.
            for op in &plan_block.ops {
                let Some(index) = op.source_index() else {
                    continue;
                };
                let Some(inst) = source_block.insts.get(index) else {
                    continue;
                };
                let kind_ok = match (&inst.op, op) {
                    (InstOp::Observe(_), PlanOp::Observe { .. }) => true,
                    (InstOp::Drop { .. }, PlanOp::Release { .. } | PlanOp::ElideDrop { .. }) => {
                        true
                    }
                    (
                        InstOp::Share { .. },
                        PlanOp::Alias { .. }
                        | PlanOp::RcShare { .. }
                        | PlanOp::StaticShareMove { .. }
                        | PlanOp::StaticShareCopy { .. },
                    ) => true,
                    (InstOp::OwnershipUnique { .. }, PlanOp::ElideOwnershipProbe { .. }) => true,
                    (InstOp::ArraySetUnique { .. }, PlanOp::StaticSetUnique { .. }) => true,
                    (InstOp::Observe(_), _)
                    | (InstOp::Drop { .. }, _)
                    | (InstOp::Share { .. }, _) => false,
                    (_, PlanOp::Source { .. }) => true,
                    (_, PlanOp::RegionReset { .. }) => true,
                    _ => false,
                };
                if !kind_ok {
                    self.error(
                        subject.clone(),
                        PlanErrorKind::InvalidOperation,
                        format!("plan operation kind at source instruction {index} is invalid"),
                    );
                }
            }
        }
    }

    fn check_decisions(&mut self) {
        let mut seen_ids = vec![false; self.plan.decision_log.len()];
        for record in &self.plan.decision_log {
            let index = record.id as usize;
            if index >= seen_ids.len() || seen_ids[index] {
                self.error(
                    format!("decision#{}", record.id),
                    PlanErrorKind::InvalidOperation,
                    "decision id is out of range or duplicated",
                );
            } else {
                seen_ids[index] = true;
            }
            if record.rule.trim().is_empty() {
                self.error(
                    format!("decision#{}", record.id),
                    PlanErrorKind::UnjustifiedDecision,
                    "decision has an empty rule",
                );
            }
            match &record.fallback {
                None => self.error(
                    format!("decision#{}", record.id),
                    PlanErrorKind::MissingFallback,
                    "decision has no fallback",
                ),
                Some(fallback) => self.check_fallback(&format!("decision#{}", record.id), fallback),
            }
            match &record.subject {
                DecisionSubject::Value(value) => {
                    if !self.value_exists(*value) {
                        self.error(
                            format!("decision#{}", record.id),
                            PlanErrorKind::UnknownValue,
                            "decision subject value does not exist",
                        );
                    }
                }
                DecisionSubject::Param(index) => {
                    if *index >= self.plan.source.params.len() {
                        self.error(
                            format!("decision#{}", record.id),
                            PlanErrorKind::InvalidOperation,
                            "decision subject parameter index is out of range",
                        );
                    }
                }
                DecisionSubject::Guard(guard) => {
                    if *guard as usize >= self.plan.guards.len() {
                        self.error(
                            format!("decision#{}", record.id),
                            PlanErrorKind::InvalidGuardFallback,
                            "decision subject guard does not exist",
                        );
                    }
                }
                DecisionSubject::Region(region) => {
                    if !self.region_exists(*region) {
                        self.error(
                            format!("decision#{}", record.id),
                            PlanErrorKind::UnknownRegion,
                            "decision subject region does not exist",
                        );
                    }
                }
                DecisionSubject::Release(point) if self.plan.release_point(*point).is_none() => {
                    self.error(
                        format!("decision#{}", record.id),
                        PlanErrorKind::MissingReleasePoint,
                        "decision subject release point does not exist",
                    );
                }
                _ => {}
            }
        }
        // Every value must have a ValuePlan decision record.
        for planned in &self.plan.values {
            let present = self.plan.decision_log.iter().any(|record| {
                record.subject == DecisionSubject::Value(planned.value)
                    && record.kind == DecisionKind::ValuePlan
            });
            if !present {
                self.error(
                    self.value_subject(planned.value),
                    PlanErrorKind::MissingDecision,
                    "value has no ValuePlan decision record",
                );
            }
        }
        // Conventions must have log records with fallbacks.
        for (index, _) in self.plan.params.iter().enumerate() {
            let present = self.plan.decision_log.iter().any(|record| {
                record.subject == DecisionSubject::Param(index)
                    && record.kind == DecisionKind::ParamConvention
                    && record.fallback.is_some()
            });
            if !present {
                self.error(
                    format!("param{index}"),
                    PlanErrorKind::MissingDecision,
                    "parameter convention has no decision record with a fallback",
                );
            }
        }
        let result_present = self.plan.decision_log.iter().any(|record| {
            record.subject == DecisionSubject::Result
                && record.kind == DecisionKind::ResultConvention
                && record.fallback.is_some()
        });
        if !result_present {
            self.error(
                "result",
                PlanErrorKind::MissingDecision,
                "result convention has no decision record with a fallback",
            );
        }
    }

    fn check_conventions(&mut self) {
        for (index, decision) in self.plan.params.iter().enumerate() {
            let subject = format!("param{index}");
            self.check_convention_decision(&subject, decision, true);
            if let Some(value) = self.plan.source.params.get(index).copied()
                && let Some(plan_value) = self.plan.value(value)
            {
                let obligations = plan_value.constraints.obligations;
                if obligations.requires_rc()
                    && !matches!(
                        decision.convention,
                        Convention::ReferenceCounted | Convention::Deopt
                    )
                {
                    self.error(
                            subject.clone(),
                            PlanErrorKind::UnsoundCallConvention,
                            "release-obligated parameter convention must use reference counting or deopt",
                        );
                }
                if obligations.has_boundary() && decision.convention != Convention::Deopt {
                    self.error(
                        subject.clone(),
                        PlanErrorKind::UnsoundCallConvention,
                        "boundary or unknown parameter obligation must deopt",
                    );
                }
                self.check_value_convention(&subject, decision.convention, plan_value, false);
            }
        }
        let subject = "result";
        self.check_convention_decision(subject, &self.plan.result, false);
        let return_values: Vec<ValueId> = self
            .plan
            .source
            .blocks
            .iter()
            .filter_map(|(_, block)| match &block.term {
                Some(Terminator::Return { value }) => Some(*value),
                _ => None,
            })
            .collect();
        let mut obligations = Obligations::pure_data();
        for value in &return_values {
            if let Some(plan_value) = self.plan.value(*value) {
                obligations = obligations.merge(plan_value.constraints.obligations);
            }
        }
        if obligations.requires_rc()
            && !matches!(
                self.plan.result.convention,
                Convention::ReferenceCounted | Convention::Deopt
            )
        {
            self.error(
                subject,
                PlanErrorKind::UnsoundCallConvention,
                "release-obligated result convention must use reference counting or deopt",
            );
        }
        if obligations.has_boundary() && self.plan.result.convention != Convention::Deopt {
            self.error(
                subject,
                PlanErrorKind::UnsoundCallConvention,
                "boundary or unknown result obligation must deopt",
            );
        }
        for value in &return_values {
            if let Some(plan_value) = self.plan.value(*value) {
                self.check_value_convention(subject, self.plan.result.convention, plan_value, true);
            }
        }
    }

    fn check_value_convention(
        &mut self,
        subject: &str,
        convention: Convention,
        plan_value: &PlanValue,
        is_result: bool,
    ) {
        let obligations = plan_value.constraints.obligations;
        if matches!(
            convention,
            Convention::Borrowed | Convention::Unique | Convention::Region(_)
        ) && !function_constraints_safe(self.plan.function_constraints)
        {
            self.error(
                subject.to_owned(),
                PlanErrorKind::UnsoundCallConvention,
                "fast calling convention requires function constraints with no fail, suspend or host interaction",
            );
        }
        match convention {
            Convention::Value => {
                if plan_value.ty.holds_heap_reference()
                    || !matches!(
                        plan_value.strategy,
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::Stack | MemoryStrategy::Inline,
                            ..
                        }
                    )
                    || !obligations.is_pure_data()
                {
                    self.error(
                        subject.to_owned(),
                        PlanErrorKind::UnsoundCallConvention,
                        "by-value convention requires a pure inline value plan",
                    );
                }
            }
            Convention::Borrowed => {
                if is_result
                    || !obligations.is_pure_data()
                    || !matches!(
                        plan_value.strategy,
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::Borrowed,
                            ..
                        }
                    )
                    || plan_value.planned_facts.ownership != Some(Ownership::Borrowed)
                    || !plan_value.constraints.read_only
                    || plan_value.constraints.escape != EscapeState::NonEscaping
                {
                    self.error(
                        subject.to_owned(),
                        PlanErrorKind::UnsoundCallConvention,
                        "borrowed convention requires a pure BORROWED read-only non-escaping value plan",
                    );
                }
            }
            Convention::Unique => {
                if obligations != Obligations::pure_data()
                    || plan_value.input_facts.ownership != Some(Ownership::Unique)
                    || plan_value.planned_facts.ownership != Some(Ownership::Unique)
                    || !matches!(
                        plan_value.strategy,
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::Unique,
                            ..
                        }
                    )
                {
                    self.error(
                        subject.to_owned(),
                        PlanErrorKind::UnsoundCallConvention,
                        "unique convention requires a proved unique value plan",
                    );
                }
            }
            Convention::Region(region) => {
                if is_result || !obligations.is_pure_data() {
                    self.error(
                        subject.to_owned(),
                        PlanErrorKind::UnsoundCallConvention,
                        "region convention requires a pure-data parameter plan",
                    );
                }
                if !is_result
                    && !matches!(
                        plan_value.strategy,
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::Borrowed
                                | MemoryStrategy::Unique
                                | MemoryStrategy::Region(_),
                            ..
                        }
                    )
                {
                    self.error(
                        subject.to_owned(),
                        PlanErrorKind::UnsoundCallConvention,
                        "region parameter requires a borrow, unique or region compatible value plan",
                    );
                }
                if !self.region_exists(region) {
                    self.error(
                        subject.to_owned(),
                        PlanErrorKind::UnknownRegion,
                        "region convention names an unknown region",
                    );
                }
            }
            Convention::ReferenceCounted => {
                let compatible = if is_result {
                    matches!(
                        plan_value.strategy,
                        StrategyPlan::RcFallback { .. } | StrategyPlan::Deopt { .. }
                    )
                } else {
                    matches!(
                        plan_value.strategy,
                        StrategyPlan::RcFallback { .. }
                            | StrategyPlan::Deopt { .. }
                            | StrategyPlan::Selected {
                                strategy: MemoryStrategy::Unique,
                                ..
                            }
                    )
                };
                if !compatible {
                    self.error(
                        subject.to_owned(),
                        PlanErrorKind::UnsoundCallConvention,
                        "reference-counted convention requires an owning RC/deopt value plan",
                    );
                }
            }
            Convention::Deopt => {
                if is_result
                    && matches!(
                        plan_value.strategy,
                        StrategyPlan::Selected {
                            strategy: MemoryStrategy::Borrowed | MemoryStrategy::Region(_),
                            ..
                        }
                    )
                {
                    self.error(
                        subject.to_owned(),
                        PlanErrorKind::UnsoundCallConvention,
                        "deopt result cannot claim a borrowed or region value plan",
                    );
                }
            }
        }
    }

    fn check_convention_decision(
        &mut self,
        subject: &str,
        decision: &ConventionDecision,
        is_param: bool,
    ) {
        if !is_param && matches!(decision.convention, Convention::Borrowed) {
            self.error(
                subject,
                PlanErrorKind::CallConventionMismatch,
                "borrowed convention is not valid for a function result",
            );
        }
        if !is_param && matches!(decision.convention, Convention::Region(_)) {
            self.error(
                subject,
                PlanErrorKind::RegionLifetime,
                "region convention is not valid for a function result",
            );
        }
        if decision.rule.trim().is_empty() || decision.reason.trim().is_empty() {
            self.error(
                subject,
                PlanErrorKind::UnjustifiedDecision,
                "convention decision has an empty rule or reason",
            );
        }
        match &decision.fallback {
            None => self.error(
                subject,
                PlanErrorKind::MissingFallback,
                "convention decision has no fallback",
            ),
            Some(fallback) => self.check_fallback(subject, fallback),
        }
        if let Convention::Region(region) = decision.convention
            && !self.region_exists(region)
        {
            self.error(
                subject,
                PlanErrorKind::UnknownRegion,
                "convention region does not exist",
            );
        }
    }
}

fn plan_transitions_derive_or_keep(planned: &PlanValue, kind: FactKind) -> bool {
    planned.fact_transitions.iter().any(|transition| {
        transition.kind == kind
            && matches!(
                transition.action,
                PlanFactAction::Keep | PlanFactAction::Derive { .. }
            )
    })
}

fn fallback_is_deopt(fallback: &FallbackPlan) -> bool {
    match fallback {
        FallbackPlan::Deopt { .. } => true,
        FallbackPlan::Guarded { fallback, .. } => fallback_is_deopt(fallback),
        FallbackPlan::ReferenceCounted { .. } => false,
    }
}

fn fallback_has_rc(fallback: &FallbackPlan) -> bool {
    match fallback {
        FallbackPlan::ReferenceCounted { .. } => true,
        FallbackPlan::Guarded { fallback, .. } => fallback_has_rc(fallback),
        FallbackPlan::Deopt { .. } => false,
    }
}

fn inst_operand_values(op: &InstOp) -> Vec<(ValueId, &'static str)> {
    let mut out = Vec::new();
    match op {
        InstOp::Const(_) | InstOp::Observe(_) | InstOp::RegionReset { .. } => {}
        InstOp::Alias { value } => out.push((*value, "aliased operand")),
        InstOp::Move { value } => out.push((*value, "moved operand")),
        InstOp::CopyValue { value } => out.push((*value, "copied operand")),
        InstOp::DirectCall { args, .. } => {
            for arg in args {
                out.push((*arg, "call argument"));
            }
        }
        InstOp::Binary { lhs, rhs, .. } | InstOp::FloatBinary { lhs, rhs, .. } => {
            out.push((*lhs, "operand"));
            out.push((*rhs, "operand"));
        }
        InstOp::Unary { operand, .. }
        | InstOp::FloatNeg { value: operand }
        | InstOp::Sqrt { value: operand } => out.push((*operand, "operand")),
        InstOp::ArrayLen { array } => out.push((*array, "array operand")),
        InstOp::ArrayGet {
            array,
            index,
            guard,
        } => {
            out.push((*array, "array operand"));
            out.push((*index, "index operand"));
            out.push((*guard, "guard operand"));
        }
        InstOp::ArrayGetProven { array, index } => {
            out.push((*array, "array operand"));
            out.push((*index, "index operand"));
        }
        InstOp::ArraySetUnique {
            array,
            index,
            value,
            bounds_guard,
            unique_guard,
        } => {
            out.push((*array, "array operand"));
            out.push((*index, "index operand"));
            out.push((*value, "stored value"));
            out.push((*bounds_guard, "guard operand"));
            if let Some(guard) = unique_guard {
                out.push((*guard, "guard operand"));
            }
        }
        InstOp::ArraySetCopy {
            array,
            index,
            value,
            bounds_guard,
        } => {
            out.push((*array, "array operand"));
            out.push((*index, "index operand"));
            out.push((*value, "stored value"));
            out.push((*bounds_guard, "guard operand"));
        }
        InstOp::ArrayRepeat { value, len } => {
            out.push((*value, "stored value"));
            out.push((*len, "length operand"));
        }
        InstOp::ArrayFromList { elems } => {
            for elem in elems {
                out.push((*elem, "stored value"));
            }
        }
        InstOp::RecordNew { fields } => {
            for field in fields {
                out.push((*field, "stored field"));
            }
        }
        InstOp::RecordGet { base, .. } => out.push((*base, "record operand")),
        InstOp::EnumNew { fields, .. } => {
            for field in fields {
                out.push((*field, "stored field"));
            }
        }
        InstOp::EnumTag { value } => out.push((*value, "enum operand")),
        InstOp::EnumField { value, .. } => out.push((*value, "enum operand")),
        InstOp::OwnershipUnique { value } => out.push((*value, "ownership operand")),
        InstOp::StringAppend { lhs, rhs } => {
            out.push((*lhs, "string operand"));
            out.push((*rhs, "string operand"));
        }
        InstOp::Share { value } => out.push((*value, "shared operand")),
        InstOp::Drop { value } => out.push((*value, "dropped operand")),
        InstOp::ReprConvert { value, .. } => out.push((*value, "converted operand")),
    }
    out
}

fn is_store_operand(op: &InstOp, value: ValueId) -> bool {
    match op {
        InstOp::ArraySetUnique { value: v, .. }
        | InstOp::ArraySetCopy { value: v, .. }
        | InstOp::ArrayRepeat { value: v, .. } => *v == value,
        InstOp::ArrayFromList { elems } => elems.contains(&value),
        InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => fields.contains(&value),
        _ => false,
    }
}

fn function_constraints_safe(constraints: FunctionConstraints) -> bool {
    constraints.may_fail.is_false()
        && constraints.may_suspend.is_false()
        && !constraints.host_interaction
}

fn type_is_pure_inline_shell_verify(ty: &Type) -> bool {
    match ty {
        Type::Int | Type::Bool | Type::Float => true,
        Type::Record(fields) => fields.iter().all(type_is_pure_inline_shell_verify),
        Type::Sum(variants) => variants
            .iter()
            .all(|fields| fields.iter().all(type_is_pure_inline_shell_verify)),
        Type::String | Type::Array(_) | Type::Error => false,
    }
}

fn escape_rank_verify(state: EscapeState) -> u8 {
    match state {
        EscapeState::NonEscaping => 0,
        EscapeState::Unknown => 1,
        EscapeState::Escaping => 2,
    }
}

fn combine_verify_state(a: ConstraintState, b: ConstraintState) -> ConstraintState {
    match (a, b) {
        (ConstraintState::Known(true), _) | (_, ConstraintState::Known(true)) => {
            ConstraintState::Known(true)
        }
        (ConstraintState::Unknown, _) | (_, ConstraintState::Unknown) => ConstraintState::Unknown,
        _ => ConstraintState::Known(false),
    }
}

fn escape_at_least(recorded: EscapeState, expected: EscapeState) -> bool {
    let rank = |state: EscapeState| match state {
        EscapeState::NonEscaping => 0u8,
        EscapeState::Unknown => 1,
        EscapeState::Escaping => 2,
    };
    rank(recorded) >= rank(expected)
}

fn type_has_managed_heap_verify(ty: &Type) -> bool {
    match ty {
        Type::Array(_) => true,
        Type::Record(fields) => fields.iter().any(type_has_managed_heap_verify),
        Type::Sum(variants) => variants
            .iter()
            .any(|fields| fields.iter().any(type_has_managed_heap_verify)),
        Type::Int | Type::Bool | Type::Float | Type::String | Type::Error => false,
    }
}

/// Verifies one planned function.
pub fn verify_plan_function(plan: &PlanFunction) -> Result<(), Vec<PlanVerifyError>> {
    let errors = Verifier::new(plan).run();
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

fn verify_call_plan(module: &PlanModule, call: &PlanCallPlan, errors: &mut Vec<PlanVerifyError>) {
    let caller_name = module.functions.get(call.caller).map(|f| f.name.clone());
    let mut err = |subject: String, kind: PlanErrorKind, message: String| {
        errors.push(PlanVerifyError {
            function: caller_name.clone(),
            subject,
            kind,
            message,
        });
    };
    let Some(caller) = module.functions.get(call.caller) else {
        err(
            format!("call#{}", call.site),
            PlanErrorKind::CallConventionMismatch,
            "call caller function index is out of range".to_owned(),
        );
        return;
    };
    let Some(callee) = module.functions.get(call.callee) else {
        err(
            format!("call#{}", call.site),
            PlanErrorKind::CallConventionMismatch,
            "call callee function index is out of range".to_owned(),
        );
        return;
    };
    let subject = format!("call#{}", call.site);
    if call.callee_may_fail != callee.function_constraints.may_fail
        || call.callee_may_suspend != callee.function_constraints.may_suspend
        || call.callee_host_interaction != callee.function_constraints.host_interaction
        || call.callee_has_with_release != callee.function_constraints.has_with_release
    {
        err(
            subject.clone(),
            PlanErrorKind::ConstraintMismatch,
            "call recorded callee constraints disagree with the callee function summary".to_owned(),
        );
    }
    let expected_call_fail = match call.may_fail_override {
        Some(override_state) => {
            combine_verify_state(callee.function_constraints.may_fail, override_state)
        }
        None => callee.function_constraints.may_fail,
    };
    let expected_call_suspend = match call.may_suspend_override {
        Some(override_state) => {
            combine_verify_state(callee.function_constraints.may_suspend, override_state)
        }
        None => callee.function_constraints.may_suspend,
    };
    if call.may_fail != expected_call_fail
        || call.may_suspend != expected_call_suspend
        || call.host_interaction != callee.function_constraints.host_interaction
    {
        err(
            subject.clone(),
            PlanErrorKind::ConstraintMismatch,
            "call effective constraints disagree with callee constraints and overrides".to_owned(),
        );
    }
    if call.escapes.len() != call.args.len() || call.escape_overrides.len() != call.args.len() {
        err(
            subject.clone(),
            PlanErrorKind::ConstraintMismatch,
            "call escape constraints and overrides must match the argument count".to_owned(),
        );
    } else {
        for (index, arg) in call.args.iter().enumerate() {
            let callee_param = callee.source.params[index];
            let callee_escape = callee
                .value(callee_param)
                .map(|plan_value| plan_value.constraints.escape)
                .unwrap_or(EscapeState::Unknown);
            if let Some(override_state) = call.escape_overrides[index]
                && escape_rank_verify(override_state) < escape_rank_verify(callee_escape)
            {
                err(
                    format!("{subject}.arg{index}"),
                    PlanErrorKind::ConstraintMismatch,
                    format!(
                        "call escape override {:?} weakens callee parameter escape {:?} for argument value {:?}",
                        override_state, callee_escape, arg
                    ),
                );
            }
            let expected_escape =
                call.escape_overrides[index].map_or(callee_escape, |override_state| {
                    if escape_rank_verify(override_state) >= escape_rank_verify(callee_escape) {
                        override_state
                    } else {
                        callee_escape
                    }
                });
            if call.escapes[index] != expected_escape {
                err(
                    format!("{subject}.arg{index}"),
                    PlanErrorKind::ConstraintMismatch,
                    format!(
                        "call escape state {:?} disagrees with override/callee escape {:?} for argument value {:?}",
                        call.escapes[index], expected_escape, arg
                    ),
                );
            }
        }
    }
    if call.args.len() != callee.params.len() || call.args.len() != callee.source.params.len() {
        err(
            subject.clone(),
            PlanErrorKind::CallConventionMismatch,
            format!(
                "call passes {} arguments, callee has {} parameters",
                call.args.len(),
                callee.params.len()
            ),
        );
    }
    if call.arg_conventions.len() != call.args.len() {
        err(
            subject.clone(),
            PlanErrorKind::CallConventionMismatch,
            "call argument convention count does not match arguments".to_owned(),
        );
    }
    if call.fallback.is_none() {
        err(
            subject.clone(),
            PlanErrorKind::MissingFallback,
            "call plan has no fallback".to_owned(),
        );
    }
    if let Some(fallback) = &call.fallback {
        check_call_fallback(&subject, fallback, module, &mut err);
    }
    if call.result_convention.is_none() {
        err(
            subject.clone(),
            PlanErrorKind::MissingFallback,
            "call plan has no result convention".to_owned(),
        );
    }
    for (index, decision) in call.arg_conventions.iter().enumerate() {
        let dsubject = format!("{subject}.arg{index}");
        if decision.rule.trim().is_empty() || decision.reason.trim().is_empty() {
            err(
                dsubject.clone(),
                PlanErrorKind::UnjustifiedDecision,
                "call argument convention has an empty rule or reason".to_owned(),
            );
        }
        match &decision.fallback {
            None => err(
                dsubject.clone(),
                PlanErrorKind::MissingFallback,
                "call argument convention has no fallback".to_owned(),
            ),
            Some(fallback) => check_call_fallback(&dsubject, fallback, module, &mut err),
        }
        if let Some(callee_param) = callee.params.get(index) {
            if decision.convention != callee_param.convention {
                err(
                    dsubject.clone(),
                    PlanErrorKind::CallConventionMismatch,
                    format!(
                        "caller argument convention {} disagrees with callee parameter convention {}",
                        decision.convention, callee_param.convention
                    ),
                );
            }
        } else {
            err(
                dsubject.clone(),
                PlanErrorKind::CallConventionMismatch,
                "call argument has no matching callee parameter convention".to_owned(),
            );
        }
        if let Some(arg) = call.args.get(index) {
            let Some(plan_value) = caller.value(*arg) else {
                err(
                    dsubject.clone(),
                    PlanErrorKind::UnknownValue,
                    "call argument value has no plan".to_owned(),
                );
                continue;
            };
            check_call_argument_convention(
                &dsubject,
                decision.convention,
                plan_value,
                call,
                index,
                &mut err,
            );
        }
    }
    if let Some(result_decision) = &call.result_convention {
        if result_decision.convention != callee.result.convention {
            err(
                subject.clone(),
                PlanErrorKind::CallConventionMismatch,
                format!(
                    "call result convention {} disagrees with callee result convention {}",
                    result_decision.convention, callee.result.convention
                ),
            );
        }
        if result_decision.rule.trim().is_empty() || result_decision.reason.trim().is_empty() {
            err(
                subject.clone(),
                PlanErrorKind::UnjustifiedDecision,
                "call result convention has an empty rule or reason".to_owned(),
            );
        }
        match &result_decision.fallback {
            None => err(
                subject.clone(),
                PlanErrorKind::MissingFallback,
                "call result convention has no fallback".to_owned(),
            ),
            Some(fallback) => check_call_fallback(&subject, fallback, module, &mut err),
        }
        if matches!(result_decision.convention, Convention::Region(_)) {
            err(
                subject.clone(),
                PlanErrorKind::RegionLifetime,
                "call result convention cannot be a region".to_owned(),
            );
        }
        match call.result {
            Some(result_value) => {
                if !caller.source.value_exists(result_value) {
                    err(
                        subject.clone(),
                        PlanErrorKind::UnknownValue,
                        "call result value does not exist in the caller source function".to_owned(),
                    );
                } else if let Some(plan_value) = caller.value(result_value) {
                    check_call_result_value_compat(
                        &subject,
                        result_decision.convention,
                        plan_value,
                        &mut err,
                    );
                } else {
                    err(
                        subject.clone(),
                        PlanErrorKind::UnknownValue,
                        "call result value has no caller plan".to_owned(),
                    );
                }
            }
            None => {
                if !matches!(
                    result_decision.convention,
                    Convention::Value | Convention::Unique
                ) {
                    err(
                        subject.clone(),
                        PlanErrorKind::CallConventionMismatch,
                        "call result convention requires a caller result value".to_owned(),
                    );
                }
            }
        }
    }
    let expected_specialization = expected_call_specialization(call, callee);
    if !specialization_matches(&call.specialization, &expected_specialization) {
        err(
            subject.clone(),
            PlanErrorKind::CallConventionMismatch,
            format!(
                "call specialization {:?} does not agree with argument/result conventions (expected {:?})",
                call.specialization, expected_specialization
            ),
        );
    }
    match &call.specialization {
        CallSpecialization::None => {}
        CallSpecialization::Borrowed { params, proof } => {
            if proof.trim().is_empty() || params.is_empty() {
                err(
                    subject.clone(),
                    PlanErrorKind::UnjustifiedDecision,
                    "borrowed call specialization has no proof or parameters".to_owned(),
                );
            }
            for &index in params {
                if call.arg_conventions.get(index).map(|d| d.convention)
                    != Some(Convention::Borrowed)
                {
                    err(
                        subject.clone(),
                        PlanErrorKind::CallConventionMismatch,
                        "borrowed specialization names a non-borrowed argument".to_owned(),
                    );
                }
            }
        }
        CallSpecialization::Unique {
            params,
            result_unique,
            proof,
        } => {
            if proof.trim().is_empty() || (params.is_empty() && !*result_unique) {
                err(
                    subject.clone(),
                    PlanErrorKind::UnjustifiedDecision,
                    "unique call specialization has no proof or parameters/result".to_owned(),
                );
            }
            for &index in params {
                if call.arg_conventions.get(index).map(|d| d.convention) != Some(Convention::Unique)
                {
                    err(
                        subject.clone(),
                        PlanErrorKind::CallConventionMismatch,
                        "unique specialization names a non-unique argument".to_owned(),
                    );
                }
            }
            if *result_unique && callee.result.convention != Convention::Unique {
                err(
                    subject.clone(),
                    PlanErrorKind::CallConventionMismatch,
                    "unique result specialization disagrees with callee result convention"
                        .to_owned(),
                );
            }
        }
        CallSpecialization::Region { params, proof } => {
            if proof.trim().is_empty() || params.is_empty() {
                err(
                    subject.clone(),
                    PlanErrorKind::UnjustifiedDecision,
                    "region call specialization has no proof or parameters".to_owned(),
                );
            }
            for &index in params {
                if !matches!(
                    call.arg_conventions.get(index).map(|d| d.convention),
                    Some(Convention::Region(_))
                ) {
                    err(
                        subject.clone(),
                        PlanErrorKind::CallConventionMismatch,
                        "region specialization names a non-region argument".to_owned(),
                    );
                }
            }
        }
        CallSpecialization::RcFallback { reason } => {
            if reason.detail.trim().is_empty() {
                err(
                    subject.clone(),
                    PlanErrorKind::MissingFallback,
                    "RC call specialization has an empty reason".to_owned(),
                );
            }
            if !call.fallback.as_ref().map(fallback_has_rc).unwrap_or(false) {
                err(
                    subject.clone(),
                    PlanErrorKind::UnjustifiedDecision,
                    "RC specialization requires an RC call fallback".to_owned(),
                );
            }
        }
        CallSpecialization::Deopt { reason } => {
            if reason.detail.trim().is_empty() {
                err(
                    subject.clone(),
                    PlanErrorKind::MissingFallback,
                    "deopt call specialization has an empty reason".to_owned(),
                );
            }
            if !call
                .fallback
                .as_ref()
                .map(fallback_is_deopt)
                .unwrap_or(false)
            {
                err(
                    subject.clone(),
                    PlanErrorKind::UnjustifiedDecision,
                    "deopt specialization requires a deopt call fallback".to_owned(),
                );
            }
        }
    }
    // Call decisions must carry fallbacks and subjects.
    let mut seen_ids = vec![false; call.decisions.len()];
    for record in &call.decisions {
        let index = record.id as usize;
        if index >= seen_ids.len() || seen_ids[index] {
            err(
                subject.clone(),
                PlanErrorKind::InvalidOperation,
                "call decision id is out of range or duplicated".to_owned(),
            );
        } else {
            seen_ids[index] = true;
        }
        if record.rule.trim().is_empty() {
            err(
                subject.clone(),
                PlanErrorKind::UnjustifiedDecision,
                "call decision has an empty rule".to_owned(),
            );
        }
        match &record.fallback {
            None => err(
                subject.clone(),
                PlanErrorKind::MissingFallback,
                "call decision has no fallback".to_owned(),
            ),
            Some(fallback) => check_call_fallback(&subject, fallback, module, &mut err),
        }
        match &record.subject {
            DecisionSubject::CallArg { call: c, index }
                if *c == call.site && *index < call.args.len() => {}
            DecisionSubject::CallResult { call: c } if *c == call.site => {}
            _ => err(
                subject.clone(),
                PlanErrorKind::InvalidOperation,
                "call decision subject does not name this call".to_owned(),
            ),
        }
    }
}

fn check_call_fallback<F: FnMut(String, PlanErrorKind, String)>(
    subject: &str,
    fallback: &FallbackPlan,
    module: &PlanModule,
    err: &mut F,
) {
    match fallback {
        FallbackPlan::Guarded {
            guard,
            fail_block,
            fallback,
            detail,
        } => {
            if detail.trim().is_empty() {
                err(
                    subject.to_owned(),
                    PlanErrorKind::InvalidGuardFallback,
                    "call guarded fallback has an empty detail".to_owned(),
                );
            }
            let _ = (guard, fail_block);
            check_call_fallback(subject, fallback, module, err);
        }
        FallbackPlan::ReferenceCounted {
            reason,
            release_sites,
        } => {
            if reason.detail.trim().is_empty() {
                err(
                    subject.to_owned(),
                    PlanErrorKind::MissingFallback,
                    "call RC fallback reason is empty".to_owned(),
                );
            }
            let _ = (release_sites, module);
        }
        FallbackPlan::Deopt { reason } => {
            if reason.detail.trim().is_empty() {
                err(
                    subject.to_owned(),
                    PlanErrorKind::MissingFallback,
                    "call deopt fallback reason is empty".to_owned(),
                );
            }
        }
    }
}

fn check_call_result_value_compat<F: FnMut(String, PlanErrorKind, String)>(
    subject: &str,
    convention: Convention,
    plan_value: &PlanValue,
    err: &mut F,
) {
    let obligations = plan_value.constraints.obligations;
    match convention {
        Convention::Value => {
            if plan_value.ty.holds_heap_reference()
                || !obligations.is_pure_data()
                || !matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Stack | MemoryStrategy::Inline,
                        ..
                    }
                )
            {
                err(
                    subject.to_owned(),
                    PlanErrorKind::UnsoundCallConvention,
                    "by-value call result requires a pure inline stack/inline value plan"
                        .to_owned(),
                );
            }
        }
        Convention::Unique => {
            if obligations != Obligations::pure_data()
                || plan_value.constraints.escape == EscapeState::Unknown
                || !matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Unique,
                        ..
                    }
                )
                || plan_value.planned_facts.ownership != Some(Ownership::Unique)
            {
                err(
                    subject.to_owned(),
                    PlanErrorKind::UnsoundCallConvention,
                    "unique call result requires a unique ownership value plan".to_owned(),
                );
            }
        }
        Convention::ReferenceCounted => {
            if !matches!(
                plan_value.strategy,
                StrategyPlan::RcFallback { .. } | StrategyPlan::Deopt { .. }
            ) {
                err(
                    subject.to_owned(),
                    PlanErrorKind::UnsoundCallConvention,
                    "reference-counted call result requires an RC/deopt value plan".to_owned(),
                );
            }
        }
        Convention::Deopt => {}
        Convention::Borrowed => {
            err(
                subject.to_owned(),
                PlanErrorKind::CallConventionMismatch,
                "borrowed convention is not valid for a call result".to_owned(),
            );
        }
        Convention::Region(_) => {
            err(
                subject.to_owned(),
                PlanErrorKind::RegionLifetime,
                "region convention is not valid for a call result".to_owned(),
            );
        }
    }
}

fn check_call_argument_convention<F: FnMut(String, PlanErrorKind, String)>(
    subject: &str,
    convention: Convention,
    plan_value: &PlanValue,
    call: &PlanCallPlan,
    index: usize,
    err: &mut F,
) {
    let obligations = plan_value.constraints.obligations;
    let escape = call
        .escapes
        .get(index)
        .copied()
        .unwrap_or(EscapeState::Unknown);
    if obligations.requires_rc()
        && !matches!(convention, Convention::ReferenceCounted | Convention::Deopt)
    {
        err(
            subject.to_owned(),
            PlanErrorKind::UnsoundCallConvention,
            "release-obligated call argument must use reference counting or deopt".to_owned(),
        );
    }
    if (obligations.host_boundary || obligations.untracked || obligations.unknown)
        && convention != Convention::Deopt
    {
        err(
            subject.to_owned(),
            PlanErrorKind::UnsoundCallConvention,
            "host-boundary, untracked or unknown argument must deopt".to_owned(),
        );
    }
    let total_non_escaping = call.may_fail.is_false()
        && call.may_suspend.is_false()
        && !call.host_interaction
        && escape == EscapeState::NonEscaping;
    match convention {
        Convention::Value => {
            if !obligations.is_pure_data()
                || plan_value.ty.holds_heap_reference()
                || !matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Stack | MemoryStrategy::Inline,
                        ..
                    }
                )
            {
                err(
                    subject.to_owned(),
                    PlanErrorKind::UnsoundCallConvention,
                    "by-value convention requires a pure inline stack/inline value plan".to_owned(),
                );
            }
        }
        Convention::Borrowed => {
            if !obligations.is_pure_data()
                || !matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Borrowed,
                        ..
                    }
                )
                || plan_value.planned_facts.ownership != Some(Ownership::Borrowed)
                || !plan_value.constraints.read_only
                || plan_value.constraints.escape != EscapeState::NonEscaping
                || !total_non_escaping
            {
                err(
                    subject.to_owned(),
                    PlanErrorKind::UnsoundCallConvention,
                    "borrowed call convention requires a BORROWED read-only non-escaping value plan and total non-escaping call"
                        .to_owned(),
                );
            }
        }
        Convention::Unique => {
            if obligations != Obligations::pure_data()
                || !total_non_escaping
                || plan_value.input_facts.ownership != Some(Ownership::Unique)
                || plan_value.planned_facts.ownership != Some(Ownership::Unique)
                || !matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Unique,
                        ..
                    }
                )
                || plan_value.constraints.escape == EscapeState::Unknown
            {
                err(
                    subject.to_owned(),
                    PlanErrorKind::UnsoundCallConvention,
                    "unique call convention requires a proved unique total non-escaping call"
                        .to_owned(),
                );
            }
        }
        Convention::Region(region) => {
            let arg_is_region = matches!(
                plan_value.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(plan_region),
                    ..
                } if plan_value.planned_facts.region == Some(plan_region)
            );
            if !obligations.is_pure_data() || !total_non_escaping || !arg_is_region {
                err(
                    subject.to_owned(),
                    PlanErrorKind::UnsoundCallConvention,
                    "region call convention requires a region-stored value plan and total non-escaping call"
                        .to_owned(),
                );
            }
            let _ = region;
        }
        Convention::ReferenceCounted => {
            if !matches!(
                plan_value.strategy,
                StrategyPlan::RcFallback { .. } | StrategyPlan::Deopt { .. }
            ) {
                err(
                    subject.to_owned(),
                    PlanErrorKind::UnsoundCallConvention,
                    "reference-counted call convention requires an RC fallback or deopt argument plan"
                        .to_owned(),
                );
            }
            if matches!(
                plan_value.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(_),
                    ..
                }
            ) {
                err(
                    subject.to_owned(),
                    PlanErrorKind::RegionLifetime,
                    "region-stored argument cannot use reference-counted call ownership".to_owned(),
                );
            }
        }
        Convention::Deopt => {
            if matches!(
                plan_value.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(_),
                    ..
                }
            ) && !total_non_escaping
            {
                err(
                    subject.to_owned(),
                    PlanErrorKind::RegionLifetime,
                    "deopt call with a region argument requires a total non-escaping call"
                        .to_owned(),
                );
            }
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum ExpectedSpecialization {
    None,
    Borrowed(Vec<usize>),
    Unique {
        params: Vec<usize>,
        result_unique: bool,
    },
    Region(Vec<usize>),
    RcFallback,
    Deopt,
}

fn expected_call_specialization(
    call: &PlanCallPlan,
    callee: &PlanFunction,
) -> ExpectedSpecialization {
    let result_convention = call
        .result_convention
        .as_ref()
        .map(|decision| decision.convention)
        .unwrap_or(callee.result.convention);
    if call
        .arg_conventions
        .iter()
        .any(|decision| decision.convention == Convention::Deopt)
        || result_convention == Convention::Deopt
    {
        return ExpectedSpecialization::Deopt;
    }
    if call
        .arg_conventions
        .iter()
        .any(|decision| decision.convention == Convention::ReferenceCounted)
        || result_convention == Convention::ReferenceCounted
    {
        return ExpectedSpecialization::RcFallback;
    }
    let region_params: Vec<usize> = call
        .arg_conventions
        .iter()
        .enumerate()
        .filter_map(|(index, decision)| {
            matches!(decision.convention, Convention::Region(_)).then_some(index)
        })
        .collect();
    if !region_params.is_empty() {
        return ExpectedSpecialization::Region(region_params);
    }
    let unique_params: Vec<usize> = call
        .arg_conventions
        .iter()
        .enumerate()
        .filter_map(|(index, decision)| {
            (decision.convention == Convention::Unique).then_some(index)
        })
        .collect();
    let result_unique = result_convention == Convention::Unique;
    if !unique_params.is_empty() || result_unique {
        return ExpectedSpecialization::Unique {
            params: unique_params,
            result_unique,
        };
    }
    let borrowed_params: Vec<usize> = call
        .arg_conventions
        .iter()
        .enumerate()
        .filter_map(|(index, decision)| {
            (decision.convention == Convention::Borrowed).then_some(index)
        })
        .collect();
    if !borrowed_params.is_empty() {
        return ExpectedSpecialization::Borrowed(borrowed_params);
    }
    ExpectedSpecialization::None
}

fn specialization_matches(actual: &CallSpecialization, expected: &ExpectedSpecialization) -> bool {
    match (actual, expected) {
        (CallSpecialization::None, ExpectedSpecialization::None) => true,
        (
            CallSpecialization::Borrowed { params, .. },
            ExpectedSpecialization::Borrowed(expected_params),
        ) => params == expected_params,
        (
            CallSpecialization::Unique {
                params,
                result_unique,
                ..
            },
            ExpectedSpecialization::Unique {
                params: expected_params,
                result_unique: expected_result,
            },
        ) => params == expected_params && result_unique == expected_result,
        (
            CallSpecialization::Region { params, .. },
            ExpectedSpecialization::Region(expected_params),
        ) => params == expected_params,
        (CallSpecialization::RcFallback { .. }, ExpectedSpecialization::RcFallback) => true,
        (CallSpecialization::Deopt { .. }, ExpectedSpecialization::Deopt) => true,
        _ => false,
    }
}

fn reconstructed_input(module: &PlanModule) -> PlanInput {
    let functions = module
        .functions
        .iter()
        .map(|function| {
            FunctionInput::with_metadata(
                function.source.clone(),
                function.function_metadata.clone(),
            )
        })
        .collect();
    let calls = module
        .calls
        .iter()
        .map(|call| CallSiteInput {
            caller: call.caller,
            callee: call.callee,
            block: call.block,
            args: call.args.clone(),
            result: call.result,
            may_fail: call.may_fail_override,
            may_suspend: call.may_suspend_override,
            escapes_args: call.escape_overrides.clone(),
        })
        .collect();
    PlanInput { functions, calls }
}

fn verify_module_analysis(module: &PlanModule, errors: &mut Vec<PlanVerifyError>) {
    let input = reconstructed_input(module);
    let analysis = match analyze_input(&input) {
        Ok(analysis) => analysis,
        Err(error) => {
            errors.push(PlanVerifyError {
                function: None,
                subject: "module analysis".to_owned(),
                kind: PlanErrorKind::ConstraintMismatch,
                message: format!("module source analysis failed: {error}"),
            });
            return;
        }
    };
    for (fn_index, function) in module.functions.iter().enumerate() {
        let Some(expected) = analysis.analyses.get(fn_index) else {
            continue;
        };
        if function.function_constraints != expected.constraints {
            errors.push(PlanVerifyError {
                function: Some(function.name.clone()),
                subject: "function constraints".to_owned(),
                kind: PlanErrorKind::ConstraintMismatch,
                message: "function constraints disagree with the full module fixed-point analysis"
                    .to_owned(),
            });
        }
        for value in &function.values {
            let expected_value =
                value_constraints_for(&input.functions[fn_index], expected, value.value);
            if value.constraints != expected_value {
                errors.push(PlanVerifyError {
                    function: Some(function.name.clone()),
                    subject: format!("%{}", value_index(value.value)),
                    kind: PlanErrorKind::ConstraintMismatch,
                    message: "value constraints disagree with the full module fixed-point analysis"
                        .to_owned(),
                });
            }
        }
    }
    for (call_index, call) in module.calls.iter().enumerate() {
        let Some(expected) = analysis.derived_calls.get(call_index) else {
            errors.push(PlanVerifyError {
                function: module.functions.get(call.caller).map(|f| f.name.clone()),
                subject: format!("call#{}", call.site),
                kind: PlanErrorKind::ConstraintMismatch,
                message: "module analysis did not produce this call site".to_owned(),
            });
            continue;
        };
        let subject = format!("call#{}", call.site);
        let function = module.functions.get(call.caller).map(|f| f.name.clone());
        if call.site as usize != call_index
            || call.caller != expected.caller
            || call.callee != expected.callee
            || call.args != expected.input.args
            || call.result != expected.input.result
            || call.block != expected.input.block
        {
            errors.push(PlanVerifyError {
                function: function.clone(),
                subject: subject.clone(),
                kind: PlanErrorKind::ConstraintMismatch,
                message:
                    "call identity or arguments disagree with the call site index and analysis"
                        .to_owned(),
            });
        }
        let callee_expected = analysis
            .analyses
            .get(call.callee)
            .map(|analysis| analysis.constraints);
        let callee_matches = callee_expected
            .map(|constraints| {
                call.callee_may_fail == constraints.may_fail
                    && call.callee_may_suspend == constraints.may_suspend
                    && call.callee_host_interaction == constraints.host_interaction
                    && call.callee_has_with_release == constraints.has_with_release
            })
            .unwrap_or(false);
        if !callee_matches {
            errors.push(PlanVerifyError {
                function: function.clone(),
                subject: subject.clone(),
                kind: PlanErrorKind::ConstraintMismatch,
                message: "recorded callee constraints disagree with the callee final summary"
                    .to_owned(),
            });
        }
        if call.may_fail != expected.may_fail
            || call.may_suspend != expected.may_suspend
            || call.host_interaction != expected.host_interaction
            || call.escapes != expected.escapes
            || call.escape_overrides != expected.escape_overrides
            || call.may_fail_override != expected.input.may_fail
            || call.may_suspend_override != expected.input.may_suspend
        {
            errors.push(PlanVerifyError {
                function,
                subject,
                kind: PlanErrorKind::ConstraintMismatch,
                message: "call constraint/escape fields disagree with the fixed-point analysis"
                    .to_owned(),
            });
        }
    }
    if analysis.derived_calls.len() != module.calls.len() {
        errors.push(PlanVerifyError {
            function: None,
            subject: "module analysis".to_owned(),
            kind: PlanErrorKind::ConstraintMismatch,
            message: "module call analysis count disagrees with the planned call list".to_owned(),
        });
    }
}

/// Verifies a planned module.
pub fn verify_plan(module: &PlanModule) -> Result<(), Vec<PlanVerifyError>> {
    let mut errors = Vec::new();
    for function in &module.functions {
        if let Err(mut function_errors) = verify_plan_function(function) {
            errors.append(&mut function_errors);
        }
    }
    for call in &module.calls {
        verify_call_plan(module, call, &mut errors);
        for (index, role) in [(call.caller, "caller"), (call.callee, "callee")] {
            if let Some(function) = module.functions.get(index)
                && function.static_ownership.is_some()
            {
                errors.push(PlanVerifyError {
                    function: Some(function.name.clone()),
                    subject: format!("call#{}", call.site),
                    kind: PlanErrorKind::UnjustifiedDecision,
                    message: format!(
                        "static ownership is not eligible for a function with module call edges ({role})"
                    ),
                });
            }
        }
    }
    verify_module_analysis(module, &mut errors);
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
