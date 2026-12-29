//! Materialisation of verified plans into executable, verified fact-preserving Low SSA.
//!
//! A plan records memory-strategy decisions, representation and shape plans, release points,
//! guards and direct-call conventions. [`materialize_function`] and [`materialize_module`] turn a
//! verified plan into concrete Low SSA operations:
//!
//! - planned representation changes become explicit `ReprConvert` instructions and derived
//!   values carrying the planned facts;
//! - `PlanOp::Alias` becomes a non-owning `Alias` instruction and `PlanOp::RcShare` remains an
//!   explicit `Share` instruction;
//! - `PlanOp::Release` remains an explicit `Drop` and `PlanOp::ElideDrop` removes only pure-data
//!   drops whose release was proved unnecessary;
//! - `PlanOp::Observe` keeps its event and order token (including every `WithRelease`);
//! - `PlanOp::RegionReset` becomes an explicit `RegionReset` instruction executed by the
//!   reference evaluator;
//! - direct calls become explicit `DirectCall` instructions in the caller plus
//!   [`MaterializedCall`] contract records with the selected conventions and fallback.
//!
//! The materialiser verifies the input plan and the resulting Low SSA program before returning;
//! it never returns a function or module that fails verification. Unsupported plan shapes return
//! a structured [`MaterializeError`] instead of a placeholder.

use std::fmt;

use rustc_hash::FxHashMap;
use smol_str::SmolStr;

use crate::facts::{Facts, Provenance, Repr};
use crate::ir::{BlockId, ConversionKind, Function, InstOp, Instruction, Terminator, ValueId};
use crate::verify::{VerifyError, verify};

use super::cfg::Cfg;
use super::execute::PlanOpCounts;
use super::ir::*;
use super::verify::{verify_plan, verify_plan_function};

/// The category of a materialisation refusal.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum MaterializeErrorKind {
    /// The input plan failed plan verification for a structural reason.
    PlanInvalid,
    /// A decision, guard or call has no stated fallback.
    MissingFallback,
    /// A source `Drop`/`WithRelease` obligation was dropped or reordered.
    MissingRelease,
    /// A region reset is missing, duplicated or placed outside its region scope.
    InvalidRegionReset,
    /// A calling convention or fast strategy is unsafe or unproved.
    UnsafeConvention,
    /// A fast strategy or unique claim is not justified by the plan constraints.
    UnsoundProof,
    /// A planned representation change cannot be expressed as `ReprConvert`.
    ConversionImpossible,
    /// A direct call has no block placement or is not representable in the supported fragment.
    UnsupportedCall,
    /// The materialised function or module failed the Low SSA verifier.
    VerificationFailed,
}

impl MaterializeErrorKind {
    pub fn name(self) -> &'static str {
        match self {
            MaterializeErrorKind::PlanInvalid => "plan-invalid",
            MaterializeErrorKind::MissingFallback => "missing-fallback",
            MaterializeErrorKind::MissingRelease => "missing-release",
            MaterializeErrorKind::InvalidRegionReset => "invalid-region-reset",
            MaterializeErrorKind::UnsafeConvention => "unsafe-convention",
            MaterializeErrorKind::UnsoundProof => "unsound-proof",
            MaterializeErrorKind::ConversionImpossible => "conversion-impossible",
            MaterializeErrorKind::UnsupportedCall => "unsupported-call",
            MaterializeErrorKind::VerificationFailed => "verification-failed",
        }
    }
}

/// A structured materialisation refusal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializeError {
    pub function: Option<SmolStr>,
    pub kind: MaterializeErrorKind,
    pub message: String,
}

impl MaterializeError {
    fn new(
        function: Option<SmolStr>,
        kind: MaterializeErrorKind,
        message: impl Into<String>,
    ) -> Self {
        MaterializeError {
            function,
            kind,
            message: message.into(),
        }
    }
}

impl fmt::Display for MaterializeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(function) = &self.function {
            write!(f, "fn {function}: {} [{}]", self.message, self.kind.name())
        } else {
            write!(f, "{} [{}]", self.message, self.kind.name())
        }
    }
}

impl std::error::Error for MaterializeError {}

/// One explicit representation conversion inserted by materialisation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializedConversion {
    pub value: ValueId,
    pub converted: ValueId,
    pub from: Repr,
    pub to: Repr,
    pub kind: ConversionKind,
}

/// A materialised function: verified Low SSA plus its conversion map and plan-operation counts.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializedFunction {
    pub function: Function,
    pub conversions: Vec<MaterializedConversion>,
    /// For every plan value, the materialised value carrying its planned representation.
    pub value_map: FxHashMap<ValueId, ValueId>,
    pub plan_counts: PlanOpCounts,
}

/// Explicit verified direct-call operation in a materialised module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializedCall {
    pub site: CallSiteId,
    pub caller: usize,
    pub callee: usize,
    pub block: BlockId,
    /// Instruction index of the `DirectCall` in the materialised caller function.
    pub instruction: usize,
    pub args: Vec<ValueId>,
    /// Fresh caller value receiving the result, or `None` for a resultless call.
    pub result: Option<ValueId>,
    /// The caller plan's result slot preserved for provenance.
    pub plan_result_slot: Option<ValueId>,
    pub arg_conventions: Vec<Convention>,
    pub result_convention: Option<Convention>,
    pub may_fail: ConstraintState,
    pub may_suspend: ConstraintState,
    pub host_interaction: bool,
    pub specialization: CallSpecialization,
    /// Required; `None` is rejected by module verification.
    pub fallback: Option<FallbackPlan>,
}

/// Counts of materialised low-level operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct MaterializationStats {
    pub functions: u32,
    pub conversions: u32,
    pub aliases: u32,
    pub rc_shares: u32,
    pub releases: u32,
    pub observes: u32,
    pub elided_drops: u32,
    pub region_resets: u32,
    pub calls: u32,
}

impl MaterializationStats {
    pub fn merge(&mut self, other: MaterializationStats) {
        self.functions += other.functions;
        self.conversions += other.conversions;
        self.aliases += other.aliases;
        self.rc_shares += other.rc_shares;
        self.releases += other.releases;
        self.observes += other.observes;
        self.elided_drops += other.elided_drops;
        self.region_resets += other.region_resets;
        self.calls += other.calls;
    }

    pub fn rc_or_drop_ops(&self) -> u32 {
        self.rc_shares + self.releases
    }
}

/// A materialised module of Low SSA functions and explicit direct-call operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializedModule {
    pub functions: Vec<MaterializedFunction>,
    pub calls: Vec<MaterializedCall>,
    pub stats: MaterializationStats,
}

/// A materialised module verification error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaterializeVerifyError {
    pub function: Option<SmolStr>,
    pub site: Option<CallSiteId>,
    pub message: String,
}

impl fmt::Display for MaterializeVerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(function) = &self.function {
            write!(f, "fn {function}: {}", self.message)?;
        } else if let Some(site) = self.site {
            write!(f, "call#{site}: {}", self.message)?;
        } else {
            f.write_str(&self.message)?;
        }
        Ok(())
    }
}

fn map_plan_error(error: &PlanVerifyError) -> MaterializeErrorKind {
    match error.kind {
        PlanErrorKind::MissingFallback => MaterializeErrorKind::MissingFallback,
        PlanErrorKind::MissingReleasePoint
        | PlanErrorKind::UnsoundDropDecision
        | PlanErrorKind::ReleaseOrder => MaterializeErrorKind::MissingRelease,
        PlanErrorKind::RegionLifetime
        | PlanErrorKind::UnknownRegion
        | PlanErrorKind::OrphanRegion => MaterializeErrorKind::InvalidRegionReset,
        PlanErrorKind::UnsoundCallConvention | PlanErrorKind::CallConventionMismatch => {
            MaterializeErrorKind::UnsafeConvention
        }
        PlanErrorKind::UnjustifiedDecision | PlanErrorKind::OwnershipAgreement => {
            MaterializeErrorKind::UnsoundProof
        }
        PlanErrorKind::UnsupportedRepresentation => MaterializeErrorKind::ConversionImpossible,
        _ => MaterializeErrorKind::PlanInvalid,
    }
}

fn verify_plan_checked(plan: &PlanFunction) -> Result<(), MaterializeError> {
    if let Err(errors) = verify_plan_function(plan) {
        let first = &errors[0];
        return Err(MaterializeError::new(
            Some(plan.name.clone()),
            map_plan_error(first),
            format!(
                "plan verification failed with {} error(s): {}",
                errors.len(),
                errors
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ")
            ),
        ));
    }
    // Explicit fallback checks (the plan verifier already rejects these; the materialiser states
    // the contract in its own error vocabulary as well).
    for record in &plan.decision_log {
        if record.fallback.is_none() {
            return Err(MaterializeError::new(
                Some(plan.name.clone()),
                MaterializeErrorKind::MissingFallback,
                format!("decision#{} has no fallback", record.id),
            ));
        }
    }
    for guard in &plan.guards {
        if guard.fallback.is_none() {
            return Err(MaterializeError::new(
                Some(plan.name.clone()),
                MaterializeErrorKind::MissingFallback,
                format!("guard#{} has no fallback", guard.id),
            ));
        }
    }
    for decision in plan.params.iter().chain(std::iter::once(&plan.result)) {
        if decision.fallback.is_none() {
            return Err(MaterializeError::new(
                Some(plan.name.clone()),
                MaterializeErrorKind::MissingFallback,
                format!("convention {} has no fallback", decision.convention),
            ));
        }
    }
    Ok(())
}

fn conversion_kind(from: Repr, to: Repr) -> Option<ConversionKind> {
    if from == to {
        return None;
    }
    if to == Repr::Box && from != Repr::Box {
        return Some(ConversionKind::Box);
    }
    if from == Repr::Box {
        return Some(ConversionKind::Unbox);
    }
    if to == Repr::InlineAggregate {
        return Some(ConversionKind::Inline);
    }
    if to == Repr::Ref {
        return Some(ConversionKind::ToRef);
    }
    if to == Repr::Region {
        return Some(ConversionKind::ToRegion);
    }
    None
}

fn conversion_instruction(conversion: &MaterializedConversion) -> Instruction {
    Instruction::new(
        Some(conversion.converted),
        InstOp::ReprConvert {
            value: conversion.value,
            to: conversion.to,
            kind: conversion.kind,
        },
    )
}

fn value_is_instruction_operand(f: &Function, target: ValueId) -> bool {
    for (_, block) in f.blocks.iter() {
        for inst in &block.insts {
            if crate::verify::inst_used_values(inst).contains(&target) {
                return true;
            }
        }
    }
    false
}

fn substitute_terminator_with_map(
    term: &mut Terminator,
    replacements: &FxHashMap<ValueId, ValueId>,
) {
    fn sub(v: &mut ValueId, replacements: &FxHashMap<ValueId, ValueId>) {
        if let Some(replacement) = replacements.get(v) {
            *v = *replacement;
        }
    }
    fn sub_branch(branch: &mut crate::ir::Branch, replacements: &FxHashMap<ValueId, ValueId>) {
        for arg in &mut branch.args {
            sub(arg, replacements);
        }
    }
    match term {
        Terminator::Br(branch) => sub_branch(branch, replacements),
        Terminator::CondBr {
            cond,
            then_branch,
            else_branch,
        } => {
            sub(cond, replacements);
            sub_branch(then_branch, replacements);
            sub_branch(else_branch, replacements);
        }
        Terminator::Guard { cond, pass, fail } => {
            sub(cond, replacements);
            if let Some(branch) = pass {
                sub_branch(branch, replacements);
            }
            if let Some(branch) = fail {
                sub_branch(branch, replacements);
            }
        }
        Terminator::Defect(defect) => match &mut defect.message {
            crate::ir::DefectMessage::None | crate::ir::DefectMessage::Static(_) => {}
            crate::ir::DefectMessage::Value(value) => sub(value, replacements),
            crate::ir::DefectMessage::ArraySetOutOfRange { index, size } => {
                sub(index, replacements);
                sub(size, replacements);
            }
        },
        Terminator::Fail { error, .. } => sub(error, replacements),
        Terminator::Return { value } => sub(value, replacements),
        Terminator::Unreachable => {}
    }
}

fn check_release_emission(plan: &PlanFunction) -> Result<(), MaterializeError> {
    let mut emitted: FxHashMap<(BlockId, usize), usize> = FxHashMap::default();
    for block in &plan.blocks {
        for op in &block.ops {
            match op {
                PlanOp::Release { source_index, .. } | PlanOp::Observe { source_index, .. } => {
                    *emitted.entry((block.block, *source_index)).or_insert(0) += 1;
                }
                _ => {}
            }
        }
    }
    for point in &plan.release_points {
        if !point.preserved {
            continue;
        }
        if point.obligation.must_preserve()
            && emitted
                .get(&(point.block, point.inst_index))
                .copied()
                .unwrap_or(0)
                != 1
        {
            return Err(MaterializeError::new(
                Some(plan.name.clone()),
                MaterializeErrorKind::MissingRelease,
                format!(
                    "preserved release#{} ({:?}) is not emitted exactly once at block {:?} instruction {}",
                    point.id, point.kind, point.block, point.inst_index
                ),
            ));
        }
    }
    Ok(())
}

fn check_guards(plan: &PlanFunction) -> Result<(), MaterializeError> {
    for block in &plan.blocks {
        if let Some(Terminator::Guard { cond, pass, fail }) = &block.terminator {
            if pass.is_none() || fail.is_none() {
                return Err(MaterializeError::new(
                    Some(plan.name.clone()),
                    MaterializeErrorKind::UnsafeConvention,
                    format!(
                        "guard on {cond:?} in block {:?} lacks a branch",
                        block.block
                    ),
                ));
            }
            let recorded = plan
                .guards
                .iter()
                .filter(|g| g.block == block.block && g.cond == *cond)
                .count();
            if recorded != 1 {
                return Err(MaterializeError::new(
                    Some(plan.name.clone()),
                    MaterializeErrorKind::PlanInvalid,
                    format!(
                        "guard on {cond:?} in block {:?} has {recorded} plan records, expected one",
                        block.block
                    ),
                ));
            }
            for guard in plan.guards.iter().filter(|g| g.block == block.block) {
                if guard.fallback.is_none() {
                    return Err(MaterializeError::new(
                        Some(plan.name.clone()),
                        MaterializeErrorKind::MissingFallback,
                        format!("guard#{} has no fallback branch plan", guard.id),
                    ));
                }
            }
        }
    }
    Ok(())
}

fn resolve_use(
    out: &mut Function,
    function_name: &SmolStr,
    conversions: &FxHashMap<ValueId, MaterializedConversion>,
    input_facts: &FxHashMap<ValueId, Facts>,
    source_value: ValueId,
    direct_allowed: bool,
    edits: &mut Vec<Instruction>,
) -> Result<ValueId, MaterializeError> {
    let Some(conversion) = conversions.get(&source_value) else {
        return Ok(source_value);
    };
    let planned = conversion.converted;
    if direct_allowed && out.values[planned].facts.ty == out.values[source_value].facts.ty {
        return Ok(planned);
    }
    let mut target_facts = input_facts
        .get(&source_value)
        .cloned()
        .unwrap_or_else(|| out.values[source_value].facts.clone());
    let from = out.values[planned].facts.repr;
    let to = target_facts.repr;
    let Some(kind) = conversion_kind(from, to) else {
        return Err(MaterializeError::new(
            Some(function_name.clone()),
            MaterializeErrorKind::ConversionImpossible,
            format!(
                "no explicit roundtrip conversion from {from} to {to} for value {source_value:?}"
            ),
        ));
    };
    target_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("plan-representation-roundtrip"),
        sources: vec![planned],
    };
    let hint = SmolStr::from(format!("{}_source", out.values[source_value].hint));
    let back = out.alloc_value(hint, target_facts);
    edits.push(Instruction::new(
        Some(back),
        InstOp::ReprConvert {
            value: planned,
            to,
            kind,
        },
    ));
    Ok(back)
}

#[allow(clippy::too_many_arguments)]
fn rewrite_instruction_op(
    out: &mut Function,
    function_name: &SmolStr,
    conversions: &FxHashMap<ValueId, MaterializedConversion>,
    input_facts: &FxHashMap<ValueId, Facts>,
    op: &mut InstOp,
    edits: &mut Vec<Instruction>,
) -> Result<(), MaterializeError> {
    use InstOp::*;
    let mut rw = |value: &mut ValueId, direct: bool| -> Result<(), MaterializeError> {
        let resolved = resolve_use(
            out,
            function_name,
            conversions,
            input_facts,
            *value,
            direct,
            edits,
        )?;
        *value = resolved;
        Ok(())
    };
    match op {
        Const(_) | Observe(_) | RegionReset { .. } | Alias { .. } | ReprConvert { .. } => {}
        Binary { lhs, rhs, .. } | FloatBinary { lhs, rhs, .. } => {
            rw(lhs, false)?;
            rw(rhs, false)?;
        }
        Unary { operand, .. } | FloatNeg { value: operand } | Sqrt { value: operand } => {
            rw(operand, false)?
        }
        ArrayLen { array } => rw(array, true)?,
        ArrayGet {
            array,
            index,
            guard,
        } => {
            rw(array, true)?;
            rw(index, false)?;
            rw(guard, false)?;
        }
        ArrayGetProven { array, index } => {
            rw(array, true)?;
            rw(index, false)?;
        }
        ArraySetUnique {
            array,
            index,
            value,
            bounds_guard,
            unique_guard,
        } => {
            rw(array, false)?;
            rw(index, false)?;
            rw(value, false)?;
            rw(bounds_guard, false)?;
            if let Some(guard) = unique_guard {
                rw(guard, false)?;
            }
        }
        ArraySetCopy {
            array,
            index,
            value,
            bounds_guard,
        } => {
            rw(array, false)?;
            rw(index, false)?;
            rw(value, false)?;
            rw(bounds_guard, false)?;
        }
        ArrayRepeat { value, len } => {
            rw(value, false)?;
            rw(len, false)?;
        }
        ArrayFromList { elems } => {
            for elem in elems {
                rw(elem, false)?;
            }
        }
        RecordNew { fields } | EnumNew { fields, .. } => {
            for field in fields {
                rw(field, true)?;
            }
        }
        RecordGet { base, .. }
        | EnumTag { value: base }
        | EnumField { value: base, .. }
        | OwnershipUnique { value: base } => rw(base, true)?,
        StringAppend { lhs, rhs } => {
            rw(lhs, true)?;
            rw(rhs, true)?;
        }
        Drop { value } => rw(value, false)?,
        Share { value } => rw(value, false)?,
        DirectCall { args, .. } => {
            for arg in args {
                rw(arg, true)?;
            }
        }
    }
    Ok(())
}

fn rewrite_terminator(
    out: &mut Function,
    function_name: &SmolStr,
    conversions: &FxHashMap<ValueId, MaterializedConversion>,
    input_facts: &FxHashMap<ValueId, Facts>,
    term: &mut Terminator,
    edits: &mut Vec<Instruction>,
) -> Result<(), MaterializeError> {
    let mut rw = |value: &mut ValueId, direct: bool| -> Result<(), MaterializeError> {
        let resolved = resolve_use(
            out,
            function_name,
            conversions,
            input_facts,
            *value,
            direct,
            edits,
        )?;
        *value = resolved;
        Ok(())
    };
    fn rewrite_branch(
        branch: &mut crate::ir::Branch,
        rw: &mut impl FnMut(&mut ValueId, bool) -> Result<(), MaterializeError>,
    ) -> Result<(), MaterializeError> {
        for arg in &mut branch.args {
            rw(arg, false)?;
        }
        Ok(())
    }
    match term {
        Terminator::Br(branch) => rewrite_branch(branch, &mut rw)?,
        Terminator::CondBr {
            cond,
            then_branch,
            else_branch,
        } => {
            rw(cond, false)?;
            rewrite_branch(then_branch, &mut rw)?;
            rewrite_branch(else_branch, &mut rw)?;
        }
        Terminator::Guard { cond, pass, fail } => {
            rw(cond, false)?;
            if let Some(branch) = pass {
                rewrite_branch(branch, &mut rw)?;
            }
            if let Some(branch) = fail {
                rewrite_branch(branch, &mut rw)?;
            }
        }
        Terminator::Defect(defect) => match &mut defect.message {
            crate::ir::DefectMessage::None | crate::ir::DefectMessage::Static(_) => {}
            crate::ir::DefectMessage::Value(value) => rw(value, true)?,
            crate::ir::DefectMessage::ArraySetOutOfRange { index, size } => {
                rw(index, false)?;
                rw(size, false)?;
            }
        },
        Terminator::Fail { error, .. } => rw(error, true)?,
        Terminator::Return { value } => rw(value, true)?,
        Terminator::Unreachable => {}
    }
    Ok(())
}

/// Materialises one verified plan into a verified Low SSA function.
pub fn materialize_function(plan: &PlanFunction) -> Result<MaterializedFunction, MaterializeError> {
    verify_plan_checked(plan)?;
    check_release_emission(plan)?;
    check_guards(plan)?;

    let mut out = plan.source.clone();
    out.rewrites.clear();
    let mut conversions_by_value: FxHashMap<ValueId, MaterializedConversion> = FxHashMap::default();
    let mut conversions = Vec::new();
    let mut value_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    let mut input_facts: FxHashMap<ValueId, Facts> = FxHashMap::default();
    let mut planned_facts_by_value: FxHashMap<ValueId, Facts> = FxHashMap::default();

    for planned in &plan.values {
        let value = planned.value;
        if !out.value_exists(value) {
            return Err(MaterializeError::new(
                Some(plan.name.clone()),
                MaterializeErrorKind::PlanInvalid,
                format!("plan value {value:?} is missing from the source function"),
            ));
        }
        input_facts.insert(value, planned.input_facts.clone());
        planned_facts_by_value.insert(value, planned.planned_facts.clone());
        if planned.planned_facts.repr != planned.input_facts.repr {
            let from = planned.input_facts.repr;
            let to = planned.planned_facts.repr;
            let Some(kind) = conversion_kind(from, to) else {
                return Err(MaterializeError::new(
                    Some(plan.name.clone()),
                    MaterializeErrorKind::ConversionImpossible,
                    format!("no explicit conversion from {from} to {to} for value {value:?}"),
                ));
            };
            let mut facts: Facts = planned.planned_facts.clone();
            facts.provenance = Provenance::Derived {
                rule: SmolStr::from("plan-representation-conversion"),
                sources: vec![value],
            };
            let hint = SmolStr::from(format!("{}_plan", out.values[value].hint));
            let converted = out.alloc_value(hint, facts);
            let conversion = MaterializedConversion {
                value,
                converted,
                from,
                to,
                kind,
            };
            conversions_by_value.insert(value, conversion.clone());
            conversions.push(conversion);
            value_map.insert(value, converted);
        } else {
            value_map.insert(value, value);
        }
    }

    let function_param_conversions: Vec<MaterializedConversion> = out
        .params
        .iter()
        .filter_map(|param| conversions_by_value.get(param).cloned())
        .collect();

    let plan_blocks: FxHashMap<BlockId, &PlanBlock> = plan
        .blocks
        .iter()
        .map(|block| (block.block, block))
        .collect();
    for (bid, _) in plan.source.blocks.iter() {
        if !plan_blocks.contains_key(&bid) {
            return Err(MaterializeError::new(
                Some(plan.name.clone()),
                MaterializeErrorKind::PlanInvalid,
                format!("plan has no block entry for source block {bid:?}"),
            ));
        }
    }

    let block_ids: Vec<BlockId> = plan.source.blocks.iter().map(|(bid, _)| bid).collect();
    for &bid in &block_ids {
        let plan_block = plan_blocks[&bid];
        let block_param_conversions: Vec<MaterializedConversion> = out.blocks[bid]
            .params
            .iter()
            .filter_map(|param| conversions_by_value.get(param).cloned())
            .collect();
        let mut insts: Vec<Instruction> = Vec::new();
        let mut inserted_params = false;
        let mut leading_resets = true;
        for op in &plan_block.ops {
            if leading_resets && matches!(op, PlanOp::RegionReset { .. }) {
                if let PlanOp::RegionReset { region, .. } = op {
                    insts.push(Instruction::new(
                        None,
                        InstOp::RegionReset { region: *region },
                    ));
                }
                continue;
            }
            if !inserted_params {
                inserted_params = true;
                leading_resets = false;
                if bid == out.entry {
                    for conversion in &function_param_conversions {
                        insts.push(conversion_instruction(conversion));
                    }
                }
                for conversion in &block_param_conversions {
                    insts.push(conversion_instruction(conversion));
                }
            }
            match op {
                PlanOp::Source { result, op, .. } => {
                    insts.push(Instruction::new(*result, op.clone()));
                    if let Some(result) = result
                        && let Some(conversion) = conversions_by_value.get(result)
                    {
                        insts.push(conversion_instruction(conversion));
                    }
                }
                PlanOp::Alias {
                    result,
                    value,
                    source_index,
                } => {
                    if let Some(result) = result {
                        if let Some(planned) = planned_facts_by_value.get(result) {
                            let source_facts = out.values[*value].facts.clone();
                            let mut merged = planned.clone();
                            merged.ty = source_facts.ty.clone();
                            merged.repr = source_facts.repr;
                            merged.region = source_facts.region;
                            merged.range = source_facts.range;
                            merged.element_layout = source_facts.element_layout.clone();
                            merged.sizes = source_facts.sizes.clone();
                            if merged.ownership == Some(crate::facts::Ownership::Unique)
                                || merged.ownership == Some(crate::facts::Ownership::Shared)
                                || merged.ownership == Some(crate::facts::Ownership::Owned)
                            {
                                merged.ownership = Some(crate::facts::Ownership::Borrowed);
                            }
                            out.values[*result].facts = merged;
                        }
                        let _ = source_index;
                        insts.push(Instruction::new(
                            Some(*result),
                            InstOp::Alias { value: *value },
                        ));
                        if let Some(conversion) = conversions_by_value.get(result) {
                            insts.push(conversion_instruction(conversion));
                        }
                    }
                }
                PlanOp::RcShare { result, value, .. } => {
                    insts.push(Instruction::new(*result, InstOp::Share { value: *value }));
                    if let Some(result) = result
                        && let Some(conversion) = conversions_by_value.get(result)
                    {
                        insts.push(conversion_instruction(conversion));
                    }
                }
                PlanOp::Release { value, .. } => {
                    insts.push(Instruction::new(None, InstOp::Drop { value: *value }));
                }
                PlanOp::Observe { event, .. } => {
                    insts.push(Instruction::new(None, InstOp::Observe(event.clone())));
                }
                PlanOp::ElideDrop { .. } => {}
                PlanOp::RegionReset { region, .. } => {
                    insts.push(Instruction::new(
                        None,
                        InstOp::RegionReset { region: *region },
                    ));
                }
            }
        }
        if !inserted_params {
            if bid == out.entry {
                for conversion in &function_param_conversions {
                    insts.push(conversion_instruction(conversion));
                }
            }
            for conversion in &block_param_conversions {
                insts.push(conversion_instruction(conversion));
            }
        }
        out.blocks[bid].insts = insts;
        out.blocks[bid].term = plan_block.terminator.clone();
    }

    // Rewrite dominated instruction and terminator uses to the converted representation values.
    // Source instructions whose verifier requires the original representation receive an
    // explicit roundtrip conversion; returns, mature array/string consumers and allowed terminator
    // operands use the planned representation directly.
    let forward_results: std::collections::HashSet<ValueId> = conversions
        .iter()
        .map(|conversion| conversion.converted)
        .collect();
    for &bid in &block_ids {
        let old_insts = std::mem::take(&mut out.blocks[bid].insts);
        let mut new_insts = Vec::with_capacity(old_insts.len());
        for mut inst in old_insts {
            if inst
                .result
                .is_some_and(|result| forward_results.contains(&result))
            {
                new_insts.push(inst);
                continue;
            }
            let mut edits = Vec::new();
            rewrite_instruction_op(
                &mut out,
                &plan.name,
                &conversions_by_value,
                &input_facts,
                &mut inst.op,
                &mut edits,
            )?;
            new_insts.extend(edits);
            new_insts.push(inst);
        }
        let mut term = out.blocks[bid].term.clone().ok_or_else(|| {
            MaterializeError::new(
                Some(plan.name.clone()),
                MaterializeErrorKind::PlanInvalid,
                format!("block {bid:?} has no terminator during materialisation"),
            )
        })?;
        let mut edits = Vec::new();
        rewrite_terminator(
            &mut out,
            &plan.name,
            &conversions_by_value,
            &input_facts,
            &mut term,
            &mut edits,
        )?;
        if !edits.is_empty() {
            let mut insert_at = new_insts.len();
            while insert_at > 0 {
                match &new_insts[insert_at - 1].op {
                    InstOp::RegionReset { region }
                        if out.regions[*region].kind == crate::ir::RegionKind::Function =>
                    {
                        insert_at -= 1;
                    }
                    _ => break,
                }
            }
            new_insts.splice(insert_at..insert_at, edits);
        }
        out.blocks[bid].insts = new_insts;
        out.blocks[bid].term = Some(term);
    }

    if let Err(errors) = verify(&out) {
        return Err(MaterializeError::new(
            Some(plan.name.clone()),
            MaterializeErrorKind::VerificationFailed,
            format!(
                "materialised function failed verification: {}",
                errors
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ")
            ),
        ));
    }

    Ok(MaterializedFunction {
        function: out,
        conversions,
        value_map,
        plan_counts: super::execute::plan_op_counts(plan),
    })
}

fn callee_result_facts(
    caller_plan: &PlanFunction,
    slot: ValueId,
) -> Result<Facts, MaterializeError> {
    let Some(planned) = caller_plan.value(slot) else {
        return Err(MaterializeError::new(
            Some(caller_plan.name.clone()),
            MaterializeErrorKind::UnsupportedCall,
            format!("call result slot {slot:?} has no plan value"),
        ));
    };
    let mut facts = planned.planned_facts.clone();
    facts.provenance = Provenance::Instruction;
    Ok(facts)
}

/// Materialises a verified module plan into Low SSA functions and explicit direct-call operations.
pub fn materialize_module(module: &PlanModule) -> Result<MaterializedModule, MaterializeError> {
    if let Err(errors) = verify_plan(module) {
        let first = &errors[0];
        return Err(MaterializeError::new(
            first.function.clone(),
            map_plan_error(first),
            format!(
                "module plan verification failed with {} error(s): {}",
                errors.len(),
                errors
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ")
            ),
        ));
    }
    let mut functions = Vec::with_capacity(module.functions.len());
    for plan in &module.functions {
        functions.push(materialize_function(plan)?);
    }
    let mut calls: Vec<MaterializedCall> = Vec::new();
    for call in &module.calls {
        let caller_plan = &module.functions[call.caller];
        let callee_plan = &module.functions[call.callee];
        let Some(call_block) = call.block else {
            return Err(MaterializeError::new(
                Some(caller_plan.name.clone()),
                MaterializeErrorKind::UnsupportedCall,
                format!(
                    "call#{} has no block placement; direct calls require an explicit block",
                    call.site
                ),
            ));
        };
        if !caller_plan.source.block_exists(call_block) {
            return Err(MaterializeError::new(
                Some(caller_plan.name.clone()),
                MaterializeErrorKind::UnsupportedCall,
                format!(
                    "call#{} names unknown caller block {call_block:?}",
                    call.site
                ),
            ));
        }
        if call.fallback.is_none() {
            return Err(MaterializeError::new(
                Some(caller_plan.name.clone()),
                MaterializeErrorKind::MissingFallback,
                format!("call#{} has no fallback plan", call.site),
            ));
        }
        let safe_call =
            call.may_fail.is_false() && call.may_suspend.is_false() && !call.host_interaction;
        let fast_convention = call.result_convention.as_ref().is_some_and(|d| {
            matches!(
                d.convention,
                Convention::Borrowed | Convention::Unique | Convention::Region(_)
            )
        }) || call.arg_conventions.iter().any(|d| {
            matches!(
                d.convention,
                Convention::Borrowed | Convention::Unique | Convention::Region(_)
            )
        });
        if !safe_call && fast_convention {
            return Err(MaterializeError::new(
                Some(caller_plan.name.clone()),
                MaterializeErrorKind::UnsafeConvention,
                format!(
                    "call#{} uses a fast convention while the call may fail, may be unknown, suspend or cross a host boundary",
                    call.site
                ),
            ));
        }
        if call.arg_conventions.len() != call.args.len() {
            return Err(MaterializeError::new(
                Some(caller_plan.name.clone()),
                MaterializeErrorKind::UnsupportedCall,
                format!(
                    "call#{} records {} argument conventions for {} arguments",
                    call.site,
                    call.arg_conventions.len(),
                    call.args.len()
                ),
            ));
        }
        if call.result.is_none()
            && matches!(
                call.result_convention.as_ref().map(|d| d.convention),
                Some(Convention::ReferenceCounted | Convention::Deopt)
            )
        {
            return Err(MaterializeError::new(
                Some(caller_plan.name.clone()),
                MaterializeErrorKind::UnsafeConvention,
                format!(
                    "call#{} has a non-Value/Unique result convention without a result slot",
                    call.site
                ),
            ));
        }
        if matches!(
            call.result_convention.as_ref().map(|d| d.convention),
            Some(Convention::Borrowed | Convention::Region(_))
        ) {
            return Err(MaterializeError::new(
                Some(caller_plan.name.clone()),
                MaterializeErrorKind::UnsafeConvention,
                format!(
                    "call#{} uses Borrowed or Region as a result convention",
                    call.site
                ),
            ));
        }
        let caller = &mut functions[call.caller];
        let resolved_args: Vec<ValueId> = call
            .args
            .iter()
            .map(|arg| caller.value_map.get(arg).copied().unwrap_or(*arg))
            .collect();
        let mut fresh_result = None;
        let mut pending_result_slot: Option<(ValueId, Vec<ValueId>, ValueId)> = None;
        if let Some(slot) = call.result {
            if value_is_instruction_operand(&caller_plan.source, slot) {
                return Err(MaterializeError::new(
                    Some(caller_plan.name.clone()),
                    MaterializeErrorKind::UnsupportedCall,
                    format!(
                        "call#{} result slot {slot:?} is used by a source instruction; only unused or terminator-used result slots are materialised",
                        call.site
                    ),
                ));
            }
            let planned_slot = caller.value_map.get(&slot).copied().unwrap_or(slot);
            let mut slot_ids = vec![slot];
            if planned_slot != slot {
                slot_ids.push(planned_slot);
            }
            loop {
                let mut changed = false;
                for (_, block) in caller.function.blocks.iter() {
                    for inst in &block.insts {
                        if let Some(result) = inst.result
                            && let InstOp::ReprConvert { value, .. } = &inst.op
                            && slot_ids.contains(value)
                            && !slot_ids.contains(&result)
                        {
                            slot_ids.push(result);
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            let facts = callee_result_facts(caller_plan, slot)?;
            let fresh = caller
                .function
                .alloc_value(SmolStr::from("call_result"), facts);
            pending_result_slot = Some((slot, slot_ids, fresh));
            fresh_result = Some(fresh);
        }
        let callee_name = callee_plan.name.clone();
        let target_block = &mut caller.function.blocks[call_block];
        // Insert before trailing function-region resets so the call executes before exit reclamation.
        let mut insert_at = target_block.insts.len();
        while insert_at > 0 {
            match &target_block.insts[insert_at - 1].op {
                InstOp::RegionReset { region }
                    if caller.function.regions[*region].kind == crate::ir::RegionKind::Function =>
                {
                    insert_at -= 1;
                }
                _ => break,
            }
        }
        target_block.insts.insert(
            insert_at,
            Instruction::new(
                fresh_result,
                InstOp::DirectCall {
                    callee: callee_name,
                    args: resolved_args.clone(),
                },
            ),
        );
        let instruction = insert_at;
        if let Some((slot, slot_ids, fresh)) = pending_result_slot {
            let fresh_facts = caller.function.values[fresh].facts.clone();
            let cfg = Cfg::new(&caller.function);
            let block_ids: Vec<BlockId> =
                caller.function.blocks.iter().map(|(bid, _)| bid).collect();
            for bid in block_ids {
                let Some(mut term) = caller.function.blocks[bid].term.clone() else {
                    continue;
                };
                let used_values = crate::verify::term_used_values(&term);
                let mut replacements: FxHashMap<ValueId, ValueId> = FxHashMap::default();
                let mut edits: Vec<Instruction> = Vec::new();
                let mut uses_slot = false;
                for used in used_values {
                    if !slot_ids.contains(&used) || replacements.contains_key(&used) {
                        continue;
                    }
                    uses_slot = true;
                    if !cfg.dominates(call_block, bid) {
                        return Err(MaterializeError::new(
                            Some(caller_plan.name.clone()),
                            MaterializeErrorKind::UnsupportedCall,
                            format!(
                                "call#{} result slot {slot:?} is used in a terminator not dominated by call block {call_block:?}",
                                call.site
                            ),
                        ));
                    }
                    let used_facts = caller.function.values[used].facts.clone();
                    if used_facts.ty != fresh_facts.ty {
                        return Err(MaterializeError::new(
                            Some(caller_plan.name.clone()),
                            MaterializeErrorKind::UnsupportedCall,
                            format!(
                                "call#{} result slot {slot:?} is used in a terminator with a different type",
                                call.site
                            ),
                        ));
                    }
                    if used_facts.repr == fresh_facts.repr {
                        replacements.insert(used, fresh);
                    } else {
                        let Some(kind) = conversion_kind(fresh_facts.repr, used_facts.repr) else {
                            return Err(MaterializeError::new(
                                Some(caller_plan.name.clone()),
                                MaterializeErrorKind::ConversionImpossible,
                                format!(
                                    "no conversion from call result representation {} to terminator representation {} for call#{}",
                                    fresh_facts.repr, used_facts.repr, call.site
                                ),
                            ));
                        };
                        let mut converted_facts = used_facts.clone();
                        converted_facts.provenance = Provenance::Derived {
                            rule: SmolStr::from("call-result-roundtrip"),
                            sources: vec![fresh],
                        };
                        let hint = SmolStr::from(format!(
                            "{}_call_result",
                            caller.function.values[used].hint
                        ));
                        let converted = caller.function.alloc_value(hint, converted_facts);
                        edits.push(Instruction::new(
                            Some(converted),
                            InstOp::ReprConvert {
                                value: fresh,
                                to: used_facts.repr,
                                kind,
                            },
                        ));
                        replacements.insert(used, converted);
                    }
                }
                if !uses_slot {
                    continue;
                }
                let mut insert_at = caller.function.blocks[bid].insts.len();
                while insert_at > 0 {
                    match &caller.function.blocks[bid].insts[insert_at - 1].op {
                        InstOp::RegionReset { region }
                            if caller.function.regions[*region].kind
                                == crate::ir::RegionKind::Function =>
                        {
                            insert_at -= 1;
                        }
                        _ => break,
                    }
                }
                caller.function.blocks[bid]
                    .insts
                    .splice(insert_at..insert_at, edits);
                substitute_terminator_with_map(&mut term, &replacements);
                caller.function.blocks[bid].term = Some(term);
            }
        }
        calls.push(MaterializedCall {
            site: call.site,
            caller: call.caller,
            callee: call.callee,
            block: call_block,
            instruction,
            args: resolved_args,
            result: fresh_result,
            plan_result_slot: call.result,
            arg_conventions: call
                .arg_conventions
                .iter()
                .map(|decision| decision.convention)
                .collect(),
            result_convention: call
                .result_convention
                .as_ref()
                .map(|decision| decision.convention),
            may_fail: call.may_fail,
            may_suspend: call.may_suspend,
            host_interaction: call.host_interaction,
            specialization: call.specialization.clone(),
            fallback: call.fallback.clone(),
        });
    }

    let materialized = MaterializedModule {
        functions,
        calls,
        stats: MaterializationStats::default(),
    };
    for (caller_index, function) in materialized.functions.iter().enumerate() {
        for (bid, block) in function.function.blocks.iter() {
            for (ii, inst) in block.insts.iter().enumerate() {
                if let InstOp::DirectCall { callee, args } = &inst.op {
                    let matched = materialized.calls.iter().any(|call| {
                        if call.caller != caller_index
                            || call.block != bid
                            || call.instruction != ii
                            || call.args != *args
                            || call.result != inst.result
                        {
                            return false;
                        }
                        materialized
                            .functions
                            .get(call.callee)
                            .is_some_and(|callee_fn| callee_fn.function.name == *callee)
                    });
                    if !matched {
                        return Err(MaterializeError::new(
                            Some(function.function.name.clone()),
                            MaterializeErrorKind::UnsupportedCall,
                            format!(
                                "DirectCall to {callee} at block {bid:?} instruction {ii} has no matching MaterializedCall record"
                            ),
                        ));
                    }
                }
            }
        }
    }
    if let Err(errors) = verify_materialized_module(&materialized) {
        let first = &errors[0];
        return Err(MaterializeError::new(
            first.function.clone(),
            MaterializeErrorKind::VerificationFailed,
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
        ));
    }
    let mut result = materialized;
    let mut stats = MaterializationStats {
        functions: result.functions.len() as u32,
        calls: result.calls.len() as u32,
        ..MaterializationStats::default()
    };
    for function in &result.functions {
        stats.conversions += function.conversions.len() as u32;
        for (_, block) in function.function.blocks.iter() {
            for inst in &block.insts {
                match inst.op {
                    InstOp::Alias { .. } => stats.aliases += 1,
                    InstOp::Share { .. } => stats.rc_shares += 1,
                    InstOp::Drop { .. } => stats.releases += 1,
                    InstOp::Observe(_) => stats.observes += 1,
                    InstOp::RegionReset { .. } => stats.region_resets += 1,
                    _ => {}
                }
            }
        }
        stats.elided_drops += function.plan_counts.elided_drops;
    }
    result.stats = stats;
    Ok(result)
}

fn value_type(f: &Function, value: ValueId) -> Option<crate::facts::Type> {
    f.value_exists(value)
        .then(|| f.values[value].facts.ty.clone())
}

/// Verifies a materialised function with the Low SSA verifier.
pub fn verify_materialized_function(
    function: &MaterializedFunction,
) -> Result<(), Vec<VerifyError>> {
    verify(&function.function)
}

/// Verifies a materialised module: every Low SSA function and every direct-call operation.
pub fn verify_materialized_module(
    module: &MaterializedModule,
) -> Result<(), Vec<MaterializeVerifyError>> {
    let mut errors = Vec::new();
    let mut name_counts: FxHashMap<SmolStr, usize> = FxHashMap::default();
    for function in &module.functions {
        if function.function.name.is_empty() {
            errors.push(MaterializeVerifyError {
                function: None,
                site: None,
                message: "function name must not be empty".to_owned(),
            });
        }
        *name_counts
            .entry(function.function.name.clone())
            .or_insert(0) += 1;
        if let Err(verify_errors) = verify(&function.function) {
            for error in verify_errors {
                errors.push(MaterializeVerifyError {
                    function: Some(function.function.name.clone()),
                    site: None,
                    message: error.to_string(),
                });
            }
        }
    }
    for (name, count) in &name_counts {
        if *count > 1 {
            errors.push(MaterializeVerifyError {
                function: None,
                site: None,
                message: format!(
                    "function name {name} appears {count} times; direct call resolution requires unique names"
                ),
            });
        }
    }
    let mut matched_call_sites = std::collections::HashSet::new();
    for (caller_index, function) in module.functions.iter().enumerate() {
        for (bid, block) in function.function.blocks.iter() {
            for (ii, inst) in block.insts.iter().enumerate() {
                let InstOp::DirectCall { callee, args } = &inst.op else {
                    continue;
                };
                let matches: Vec<&MaterializedCall> = module
                    .calls
                    .iter()
                    .filter(|call| {
                        call.caller == caller_index
                            && call.block == bid
                            && call.instruction == ii
                            && call.args == *args
                            && call.result == inst.result
                    })
                    .collect();
                if matches.len() != 1 {
                    errors.push(MaterializeVerifyError {
                        function: Some(function.function.name.clone()),
                        site: matches.first().map(|call| call.site),
                        message: format!(
                            "DirectCall at block {bid:?} instruction {ii} has {} matching call records, expected one",
                            matches.len()
                        ),
                    });
                } else {
                    let record = matches[0];
                    let record_callee_name = module
                        .functions
                        .get(record.callee)
                        .map(|callee_fn| callee_fn.function.name.as_str());
                    if record_callee_name != Some(callee.as_str()) {
                        errors.push(MaterializeVerifyError {
                            function: Some(function.function.name.clone()),
                            site: Some(record.site),
                            message: format!(
                                "DirectCall target {callee} does not match callee index {}",
                                record.callee
                            ),
                        });
                    }
                    matched_call_sites.insert(record.site);
                }
            }
        }
    }
    let mut seen_sites = std::collections::HashSet::new();
    for call in &module.calls {
        let site = Some(call.site);
        if !seen_sites.insert(call.site) {
            errors.push(MaterializeVerifyError {
                function: None,
                site,
                message: "duplicate call site id".to_owned(),
            });
        }
        if call.fallback.is_none() {
            errors.push(MaterializeVerifyError {
                function: None,
                site,
                message: "direct call has no fallback".to_owned(),
            });
        }
        if !matched_call_sites.contains(&call.site) {
            errors.push(MaterializeVerifyError {
                function: None,
                site,
                message: "call record has no matching DirectCall instruction".to_owned(),
            });
        }
        if call.arg_conventions.len() != call.args.len() {
            errors.push(MaterializeVerifyError {
                function: None,
                site,
                message: format!(
                    "call records {} argument conventions for {} arguments",
                    call.arg_conventions.len(),
                    call.args.len()
                ),
            });
        }
        let Some(caller) = module.functions.get(call.caller) else {
            errors.push(MaterializeVerifyError {
                function: None,
                site,
                message: format!("caller index {} is out of range", call.caller),
            });
            continue;
        };
        let Some(callee) = module.functions.get(call.callee) else {
            errors.push(MaterializeVerifyError {
                function: None,
                site,
                message: format!("callee index {} is out of range", call.callee),
            });
            continue;
        };
        let f = &caller.function;
        if !caller.function.block_exists(call.block) {
            errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message: format!("call block {:?} does not exist", call.block),
            });
            continue;
        }
        let block = &caller.function.blocks[call.block];
        let Some(inst) = block.insts.get(call.instruction) else {
            errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message: format!(
                    "call instruction index {} is out of range in block {:?}",
                    call.instruction, call.block
                ),
            });
            continue;
        };
        match &inst.op {
            InstOp::DirectCall { callee: name, args } => {
                if name != &callee.function.name {
                    errors.push(MaterializeVerifyError {
                        function: Some(f.name.clone()),
                        site,
                        message: format!(
                            "DirectCall target {name} does not match callee {}",
                            callee.function.name
                        ),
                    });
                }
                if args != &call.args {
                    errors.push(MaterializeVerifyError {
                        function: Some(f.name.clone()),
                        site,
                        message: "DirectCall arguments disagree with call record".to_owned(),
                    });
                }
                if inst.result != call.result {
                    errors.push(MaterializeVerifyError {
                        function: Some(f.name.clone()),
                        site,
                        message: "DirectCall result disagrees with call record".to_owned(),
                    });
                }
            }
            _ => errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message: "call site instruction is not a DirectCall".to_owned(),
            }),
        }
        if call.args.len() != callee.function.params.len() {
            errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message: format!(
                    "call passes {} arguments, callee expects {}",
                    call.args.len(),
                    callee.function.params.len()
                ),
            });
        } else {
            for (i, (arg, param)) in call
                .args
                .iter()
                .zip(callee.function.params.iter())
                .enumerate()
            {
                if value_type(f, *arg) != value_type(&callee.function, *param) {
                    errors.push(MaterializeVerifyError {
                        function: Some(f.name.clone()),
                        site,
                        message: format!(
                            "call argument {i} type does not match callee parameter type"
                        ),
                    });
                }
            }
        }
        if let Some(result) = call.result
            && value_type(f, result) != Some(callee.function.ret_ty.clone())
        {
            errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message: "call result type does not match callee return type".to_owned(),
            });
        }
        let fast = matches!(
            call.result_convention,
            Some(Convention::Borrowed | Convention::Unique | Convention::Region(_))
        ) || call.arg_conventions.iter().any(|convention| {
            matches!(
                convention,
                Convention::Borrowed | Convention::Unique | Convention::Region(_)
            )
        });
        let safe_call =
            call.may_fail.is_false() && call.may_suspend.is_false() && !call.host_interaction;
        if fast && !safe_call {
            errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message: "fast calling convention used on a call whose fail/suspend/host constraints are not all proved safe"
                    .to_owned(),
            });
        }
        match call.result_convention {
            None => errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message: "direct call has no recorded result convention".to_owned(),
            }),
            Some(Convention::Borrowed | Convention::Region(_)) => {
                errors.push(MaterializeVerifyError {
                    function: Some(f.name.clone()),
                    site,
                    message: "Borrowed or Region cannot be used as a result convention".to_owned(),
                });
            }
            Some(_) => {}
        }
        if call.result.is_none()
            && matches!(
                call.result_convention,
                Some(Convention::ReferenceCounted | Convention::Deopt)
            )
        {
            errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message: "non-Value/Unique result convention requires a call result slot"
                    .to_owned(),
            });
        }
        if let Some(slot) = call.plan_result_slot
            && !f.value_exists(slot)
        {
            errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message: format!("plan result slot {slot:?} does not exist in the caller"),
            });
        }
        let specialization_ok = match &call.specialization {
            CallSpecialization::Deopt { .. } => {
                call.result_convention == Some(Convention::Deopt)
                    || call.arg_conventions.contains(&Convention::Deopt)
            }
            CallSpecialization::RcFallback { .. } => {
                call.result_convention == Some(Convention::ReferenceCounted)
                    || call.arg_conventions.contains(&Convention::ReferenceCounted)
            }
            CallSpecialization::Borrowed { params, .. } => {
                !params.is_empty()
                    && params.iter().all(|index| {
                        call.arg_conventions.get(*index) == Some(&Convention::Borrowed)
                    })
            }
            CallSpecialization::Unique {
                params,
                result_unique,
                ..
            } => {
                (*result_unique || !params.is_empty())
                    && params
                        .iter()
                        .all(|index| call.arg_conventions.get(*index) == Some(&Convention::Unique))
                    && (!*result_unique || call.result_convention == Some(Convention::Unique))
            }
            CallSpecialization::Region { params, .. } => {
                !params.is_empty()
                    && params.iter().all(|index| {
                        matches!(
                            call.arg_conventions.get(*index),
                            Some(Convention::Region(_))
                        )
                    })
            }
            CallSpecialization::None => {
                call.result_convention == Some(Convention::Value)
                    && call
                        .arg_conventions
                        .iter()
                        .all(|convention| *convention == Convention::Value)
            }
        };
        if !specialization_ok {
            errors.push(MaterializeVerifyError {
                function: Some(f.name.clone()),
                site,
                message:
                    "call specialization disagrees with the recorded argument/result conventions"
                        .to_owned(),
            });
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
