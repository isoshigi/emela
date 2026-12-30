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
//!   [`MaterializedCall`] contract records with the selected conventions and fallback. The module
//!   verifier enforces the shared-heap call contract: heap-free `Value`, read-only
//!   `Borrowed`/`Region` callee parameters, non-duplicated last-use `Unique` transfers, and
//!   value-copy boundaries for `ReferenceCounted`/`Deopt` (see
//!   `docs/ir-fact-preserving-plan-pipeline.md`).
//!
//! The materialiser verifies the input plan and the resulting Low SSA program before returning;
//! it never returns a function or module that fails verification. Unsupported plan shapes return
//! a structured [`MaterializeError`] instead of a placeholder.

use std::fmt;

use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::facts::{Facts, Ownership, Provenance, Repr, Scalar, Type};
use crate::ir::{
    BlockId, Const, ConversionKind, Function, InstOp, Instruction, Terminator, ValueId,
};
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
        Move { value } | CopyValue { value } => rw(value, false)?,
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

fn substitute_static_value(value: &mut ValueId, subst: &FxHashMap<ValueId, ValueId>) {
    if let Some(next) = subst.get(value) {
        *value = *next;
    }
}

fn substitute_static_provenance(provenance: &mut Provenance, subst: &FxHashMap<ValueId, ValueId>) {
    if let Provenance::Derived { sources, .. } = provenance {
        for source in sources.iter_mut() {
            substitute_static_value(source, subst);
        }
    }
}

fn ensure_derived_provenance_source(provenance: &mut Provenance, source: ValueId) {
    match provenance {
        Provenance::Derived { rule, sources } => {
            if rule.trim().is_empty() {
                *rule = SmolStr::from("static-share-resolution");
            }
            if !sources.contains(&source) {
                sources.push(source);
            }
        }
        _ => {
            *provenance = Provenance::Derived {
                rule: SmolStr::from("static-share-resolution"),
                sources: vec![source],
            };
        }
    }
}

fn substitute_static_branch(branch: &mut crate::ir::Branch, subst: &FxHashMap<ValueId, ValueId>) {
    for arg in &mut branch.args {
        substitute_static_value(arg, subst);
    }
}

fn substitute_static_term(term: &mut Terminator, subst: &FxHashMap<ValueId, ValueId>) {
    match term {
        Terminator::Br(branch) => substitute_static_branch(branch, subst),
        Terminator::CondBr {
            cond,
            then_branch,
            else_branch,
        } => {
            substitute_static_value(cond, subst);
            substitute_static_branch(then_branch, subst);
            substitute_static_branch(else_branch, subst);
        }
        Terminator::Guard { cond, pass, fail } => {
            substitute_static_value(cond, subst);
            if let Some(branch) = pass {
                substitute_static_branch(branch, subst);
            }
            if let Some(branch) = fail {
                substitute_static_branch(branch, subst);
            }
        }
        Terminator::Defect(defect) => match &mut defect.message {
            crate::ir::DefectMessage::None | crate::ir::DefectMessage::Static(_) => {}
            crate::ir::DefectMessage::Value(value) => substitute_static_value(value, subst),
            crate::ir::DefectMessage::ArraySetOutOfRange { index, size } => {
                substitute_static_value(index, subst);
                substitute_static_value(size, subst);
            }
        },
        Terminator::Fail { error, .. } => substitute_static_value(error, subst),
        Terminator::Return { value } => substitute_static_value(value, subst),
        Terminator::Unreachable => {}
    }
}

fn substitute_static_op(op: &mut InstOp, subst: &FxHashMap<ValueId, ValueId>) {
    use InstOp::*;
    let rw = |v: &mut ValueId| substitute_static_value(v, subst);
    match op {
        Const(_) | Observe(_) | RegionReset { .. } => {}
        Binary { lhs, rhs, .. } | FloatBinary { lhs, rhs, .. } => {
            rw(lhs);
            rw(rhs);
        }
        Unary { operand, .. } => rw(operand),
        FloatNeg { value }
        | Sqrt { value }
        | Share { value }
        | Drop { value }
        | Alias { value }
        | Move { value }
        | CopyValue { value }
        | ReprConvert { value, .. }
        | OwnershipUnique { value } => rw(value),
        ArrayLen { array } => rw(array),
        ArrayGet {
            array,
            index,
            guard,
        } => {
            rw(array);
            rw(index);
            rw(guard);
        }
        ArrayGetProven { array, index } => {
            rw(array);
            rw(index);
        }
        ArraySetUnique {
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
        ArraySetCopy {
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
        ArrayRepeat { value, len } => {
            rw(value);
            rw(len);
        }
        ArrayFromList { elems } => {
            for elem in elems {
                rw(elem);
            }
        }
        RecordNew { fields } | EnumNew { fields, .. } => {
            for field in fields {
                rw(field);
            }
        }
        RecordGet { base, .. } | EnumTag { value: base } | EnumField { value: base, .. } => {
            rw(base);
        }
        StringAppend { lhs, rhs } => {
            rw(lhs);
            rw(rhs);
        }
        DirectCall { args, .. } => {
            for arg in args {
                rw(arg);
            }
        }
    }
}

/// Materialises one verified plan into a verified Low SSA function.
pub fn materialize_function(plan: &PlanFunction) -> Result<MaterializedFunction, MaterializeError> {
    verify_plan_checked(plan)?;
    check_release_emission(plan)?;
    check_guards(plan)?;

    let static_plan = plan.static_ownership.as_ref();
    let mut out = plan.source.clone();
    out.rewrites.clear();
    out.static_pure_data = static_plan.is_some();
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

    let mut static_move_origins: Vec<(ValueId, ValueId)> = Vec::new();
    let mut static_share_origins: Vec<(ValueId, ValueId)> = Vec::new();
    let mut entry_copy_insts: Vec<Instruction> = Vec::new();
    let mut extraction_copy_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    let mut pending_operand_copies: PendingOperandCopies = FxHashMap::default();
    let mut static_subst: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    if let Some(static_plan) = static_plan {
        for &param in &static_plan.entry_copies {
            let planned = planned_facts_by_value.get(&param).cloned().ok_or_else(|| {
                MaterializeError::new(
                    Some(plan.name.clone()),
                    MaterializeErrorKind::PlanInvalid,
                    format!("static entry copy parameter {param:?} has no plan value"),
                )
            })?;
            let mut facts = planned;
            facts.provenance = Provenance::Derived {
                rule: SmolStr::from("static-entry-copy"),
                sources: vec![param],
            };
            if matches!(facts.ty, crate::facts::Type::Array(_)) {
                facts.ownership = Some(crate::facts::Ownership::Unique);
            }
            let hint = SmolStr::from(format!("{}_static_copy", out.values[param].hint));
            let copy = out.alloc_value(hint, facts);
            entry_copy_insts.push(Instruction::new(
                Some(copy),
                InstOp::CopyValue { value: param },
            ));
            static_subst.insert(param, copy);
            value_map.insert(param, copy);
        }
        for site in &static_plan.extraction_copies {
            let planned = planned_facts_by_value
                .get(&site.result)
                .cloned()
                .ok_or_else(|| {
                    MaterializeError::new(
                        Some(plan.name.clone()),
                        MaterializeErrorKind::PlanInvalid,
                        format!("static extraction copy {:?} has no plan value", site.result),
                    )
                })?;
            let mut facts = planned;
            facts.provenance = Provenance::Derived {
                rule: SmolStr::from("static-extraction-copy"),
                sources: vec![site.result],
            };
            if matches!(facts.ty, crate::facts::Type::Array(_)) {
                facts.ownership = Some(crate::facts::Ownership::Unique);
            }
            let hint = SmolStr::from(format!("{}_static_copy", out.values[site.result].hint));
            let copy = out.alloc_value(hint, facts);
            extraction_copy_map.insert(site.result, copy);
            static_subst.insert(site.result, copy);
            value_map.insert(site.result, copy);
        }
        for site in &static_plan.operand_copies {
            let resolved_source = static_subst.get(&site.value).copied().unwrap_or(site.value);
            let mut facts = planned_facts_by_value
                .get(&site.value)
                .cloned()
                .unwrap_or_else(|| out.values[site.value].facts.clone());
            facts.provenance = Provenance::Derived {
                rule: SmolStr::from("static-operand-copy"),
                sources: vec![resolved_source],
            };
            if matches!(facts.ty, crate::facts::Type::Array(_)) {
                facts.ownership = Some(crate::facts::Ownership::Unique);
            }
            let hint = SmolStr::from(format!("{}_static_copy", out.values[site.value].hint));
            let copy = out.alloc_value(hint, facts);
            pending_operand_copies
                .entry((site.block, site.inst_index))
                .or_default()
                .push((site.slot, copy, resolved_source));
        }
        for entries in pending_operand_copies.values_mut() {
            entries.sort_by_key(|(slot, _, _)| match slot {
                StaticCopySlot::ConstructionField(i) => (0u8, *i),
                StaticCopySlot::ArraySetValue => (1u8, 0),
                StaticCopySlot::ArraySetCopyValue => (2u8, 0),
            });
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
    let mut fail_cond_by_block: FxHashMap<BlockId, ValueId> = FxHashMap::default();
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
            if let Some(source_index) = op.source_index()
                && let Some(copies) = pending_operand_copies.get(&(bid, source_index))
            {
                for (_, copy, source) in copies {
                    insts.push(Instruction::new(
                        Some(*copy),
                        InstOp::CopyValue { value: *source },
                    ));
                }
            }
            match op {
                PlanOp::Source {
                    source_index,
                    result,
                    op,
                } => {
                    let mut op = op.clone();
                    if static_plan.is_some() {
                        substitute_static_op(&mut op, &static_subst);
                        if let Some(copies) = pending_operand_copies.get(&(bid, *source_index)) {
                            apply_static_operand_copies(&mut op, copies);
                        }
                    }
                    insts.push(Instruction::new(*result, op));
                    if let Some(result) = result
                        && let Some(conversion) = conversions_by_value.get(result)
                    {
                        insts.push(conversion_instruction(conversion));
                    }
                    if let Some(result) = result
                        && let Some(copy) = extraction_copy_map.get(result)
                    {
                        insts.push(Instruction::new(
                            Some(*copy),
                            InstOp::CopyValue { value: *result },
                        ));
                    }
                }
                PlanOp::StaticShareMove { result, value, .. } => {
                    let mut value = *value;
                    substitute_static_value(&mut value, &static_subst);
                    if let Some(result) = *result {
                        static_move_origins.push((result, value));
                        static_share_origins.push((result, value));
                    }
                    insts.push(Instruction::new(*result, InstOp::Move { value }));
                }
                PlanOp::StaticShareCopy { result, value, .. } => {
                    let mut value = *value;
                    substitute_static_value(&mut value, &static_subst);
                    if let Some(result) = *result {
                        static_share_origins.push((result, value));
                    }
                    insts.push(Instruction::new(*result, InstOp::CopyValue { value }));
                }
                PlanOp::StaticSetUnique {
                    source_index,
                    result,
                    array,
                    index,
                    value,
                    bounds_guard,
                } => {
                    let mut array = *array;
                    let mut index = *index;
                    let mut value = *value;
                    let mut bounds_guard = *bounds_guard;
                    if static_plan.is_some() {
                        substitute_static_value(&mut array, &static_subst);
                        substitute_static_value(&mut index, &static_subst);
                        substitute_static_value(&mut value, &static_subst);
                        substitute_static_value(&mut bounds_guard, &static_subst);
                        if let Some(copies) = pending_operand_copies.get(&(bid, *source_index)) {
                            for (slot, copy, _) in copies {
                                if matches!(slot, StaticCopySlot::ArraySetValue) {
                                    value = *copy;
                                }
                            }
                        }
                    }
                    insts.push(Instruction::new(
                        *result,
                        InstOp::ArraySetUnique {
                            array,
                            index,
                            value,
                            bounds_guard,
                            unique_guard: None,
                        },
                    ));
                }
                PlanOp::ElideOwnershipProbe {
                    source_index,
                    result,
                } => {
                    let resolution = static_plan.and_then(|sp| {
                        sp.probe_decisions
                            .iter()
                            .find(|decision| {
                                decision.block == bid && decision.inst_index == *source_index
                            })
                            .map(|decision| decision.resolution)
                    });
                    match resolution {
                        Some(StaticProbeResolution::AlwaysPass) => {
                            if let Some(result) = result {
                                insts.push(Instruction::new(
                                    Some(*result),
                                    InstOp::Const(Const::Bool(true)),
                                ));
                            }
                        }
                        Some(StaticProbeResolution::AlwaysFail) => {
                            let cond_facts = Facts::new(Type::Bool, Repr::Scalar(Scalar::I32));
                            let cond = out.alloc_value("static_probe_false", cond_facts);
                            insts.push(Instruction::new(
                                Some(cond),
                                InstOp::Const(Const::Bool(false)),
                            ));
                            fail_cond_by_block.insert(bid, cond);
                        }
                        _ => {}
                    }
                }
                PlanOp::StaticEntryCopy { .. } => {}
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
                        let mut value = *value;
                        if static_plan.is_some() {
                            substitute_static_value(&mut value, &static_subst);
                        }
                        insts.push(Instruction::new(Some(*result), InstOp::Alias { value }));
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
        let mut term = plan_block.terminator.clone();
        if static_plan.is_some()
            && let Some(term_ref) = &mut term
        {
            let original_cond = match term_ref {
                Terminator::Guard { cond, .. } => Some(*cond),
                _ => None,
            };
            substitute_static_term(term_ref, &static_subst);
            if let Some(cond) = original_cond
                && let Some(guard) = plan
                    .guards
                    .iter()
                    .find(|guard| guard.block == bid && guard.cond == cond)
                && guard.resolution != GuardResolution::Runtime
                && let Terminator::Guard {
                    cond: _,
                    pass: Some(pass),
                    fail: Some(fail),
                } = term_ref
            {
                let resolved_cond = match guard.resolution {
                        GuardResolution::AlwaysPass => cond,
                        GuardResolution::AlwaysFail => *fail_cond_by_block.get(&bid).ok_or_else(
                            || {
                                MaterializeError::new(
                                    Some(plan.name.clone()),
                                    MaterializeErrorKind::PlanInvalid,
                                    format!(
                                        "resolved failed ownership probe in block {bid:?} has no static false condition"
                                    ),
                                )
                            },
                        )?,
                        GuardResolution::Runtime => unreachable!(),
                    };
                *term_ref = Terminator::CondBr {
                    cond: resolved_cond,
                    then_branch: pass.clone(),
                    else_branch: fail.clone(),
                };
            }
        }
        out.blocks[bid].insts = insts;
        out.blocks[bid].term = term;
    }

    if let Some(static_plan) = static_plan {
        if !entry_copy_insts.is_empty() && out.block_exists(out.entry) {
            let entry = out.entry;
            let existing = std::mem::take(&mut out.blocks[entry].insts);
            let mut merged = entry_copy_insts;
            merged.extend(existing);
            out.blocks[entry].insts = merged;
        }
        for decision in &static_plan.probe_decisions {
            if decision.resolution != StaticProbeResolution::AlwaysFail {
                continue;
            }
            let Some(Terminator::Guard {
                pass: Some(pass), ..
            }) = (if plan.source.block_exists(decision.block) {
                plan.source.blocks[decision.block].term.as_ref()
            } else {
                None
            })
            else {
                return Err(MaterializeError::new(
                    Some(plan.name.clone()),
                    MaterializeErrorKind::PlanInvalid,
                    "statically failed ownership probe has no pass branch".to_owned(),
                ));
            };
            if !out.block_exists(pass.target) {
                return Err(MaterializeError::new(
                    Some(plan.name.clone()),
                    MaterializeErrorKind::PlanInvalid,
                    "statically failed ownership probe pass block is missing".to_owned(),
                ));
            }
            let mut value = decision.value;
            substitute_static_value(&mut value, &static_subst);
            // Keep the probe definition and its guarded unique store inside a structurally valid
            // but statically unreachable arm: the resolved guard condition is a constant false
            // branch, and a local Guard with the new probe condition preserves the Low SSA
            // contract check on the unreachable store. Code generation and execution never emit
            // or enter these blocks.
            let pass_target = pass.target;
            if !out.blocks[pass_target].params.is_empty() {
                return Err(MaterializeError::new(
                    Some(plan.name.clone()),
                    MaterializeErrorKind::PlanInvalid,
                    "statically failed ownership probe pass block has parameters".to_owned(),
                ));
            }
            let unique_insts = std::mem::take(&mut out.blocks[pass_target].insts);
            let unique_term = out.blocks[pass_target].term.take();
            let unique_block = out
                .blocks
                .alloc(crate::ir::Block::new("static_unique_dead"));
            out.blocks[unique_block].insts = unique_insts;
            out.blocks[unique_block].term = unique_term;
            let dead_fail = out
                .blocks
                .alloc(crate::ir::Block::new("static_unique_fail"));
            out.blocks[dead_fail].term = Some(Terminator::Unreachable);
            out.blocks[pass_target].insts = vec![Instruction::new(
                Some(decision.probe),
                InstOp::OwnershipUnique { value },
            )];
            out.blocks[pass_target].term = Some(Terminator::Guard {
                cond: decision.probe,
                pass: Some(crate::ir::Branch::new(unique_block, Vec::new())),
                fail: Some(crate::ir::Branch::new(dead_fail, Vec::new())),
            });
        }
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

    if static_plan.is_some() {
        for planned in &plan.values {
            let value = planned.value;
            let mapped = value_map.get(&value).copied().unwrap_or(value);
            if mapped == value && out.value_exists(value) {
                let mut facts = planned.planned_facts.clone();
                // Source operands replaced by static entry/extraction/operand copies must also
                // replace those values in derived provenance so Move/CopyValue provenance checks
                // name the materialised operand.
                substitute_static_provenance(&mut facts.provenance, &static_subst);
                out.values[value].facts = facts;
            }
        }
        // A static Share move preserves the resolved source value's facts exactly, keeping the
        // result's own provenance, so the Low SSA Move preservation checks hold after the
        // planned-fact pass above.
        for &(result, source) in &static_move_origins {
            if out.value_exists(result) && out.value_exists(source) {
                let mut provenance = out.values[result].facts.provenance.clone();
                substitute_static_provenance(&mut provenance, &static_subst);
                let mut facts = out.values[source].facts.clone();
                facts.provenance = provenance;
                out.values[result].facts = facts;
            }
        }
        // A static Share resolution becomes a CopyValue or Move from the resolved source value.
        // Its result provenance must name that materialised operand while keeping any sources
        // declared by the source Share result.
        for &(result, source) in &static_share_origins {
            if out.value_exists(result) && out.value_exists(source) {
                ensure_derived_provenance_source(&mut out.values[result].facts.provenance, source);
            }
        }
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

type PendingOperandCopies = FxHashMap<(BlockId, usize), Vec<(StaticCopySlot, ValueId, ValueId)>>;

fn apply_static_operand_copies(op: &mut InstOp, copies: &[(StaticCopySlot, ValueId, ValueId)]) {
    for (slot, copy, _) in copies {
        match (slot, &mut *op) {
            (StaticCopySlot::ConstructionField(index), InstOp::RecordNew { fields })
            | (StaticCopySlot::ConstructionField(index), InstOp::EnumNew { fields, .. }) => {
                if let Some(field) = fields.get_mut(*index) {
                    *field = *copy;
                }
            }
            (StaticCopySlot::ArraySetValue, InstOp::ArraySetUnique { value, .. }) => {
                *value = *copy;
            }
            (StaticCopySlot::ArraySetCopyValue, InstOp::ArraySetCopy { value, .. }) => {
                *value = *copy;
            }
            _ => {}
        }
    }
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
        if call.result.is_none()
            && callee_plan.source.ret_ty.holds_heap_reference()
            && matches!(
                call.result_convention.as_ref().map(|d| d.convention),
                Some(Convention::Value | Convention::Unique)
            )
        {
            return Err(MaterializeError::new(
                Some(caller_plan.name.clone()),
                MaterializeErrorKind::UnsafeConvention,
                format!(
                    "call#{} is resultless with a Value/Unique result convention but callee {} returns heap-bearing type {}; require a result slot",
                    call.site, callee_plan.name, callee_plan.source.ret_ty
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

/// Union-find over SSA values that can denote the same runtime ownership token.
///
/// Alias and representation-conversion results denote their operand's token in both directions;
/// a branch argument and its target block parameter denote the same forwarded token except when
/// a natural-loop back edge passes a loop-local fresh value, whose current execution produces a
/// new token rather than the header parameter's previous-iteration token; and an
/// `ArraySetUnique` result is the consumed array token returned to the caller. The same-block
/// token set feeds both same-call checks and the initial taint of the flow-sensitive post-call
/// propagation.
struct TokenAliases {
    parent: FxHashMap<ValueId, ValueId>,
}

impl TokenAliases {
    fn of_function(f: &Function) -> Self {
        let mut aliases = TokenAliases {
            parent: FxHashMap::default(),
        };
        let cfg = Cfg::new(f);
        let mut def_blocks: FxHashMap<ValueId, BlockId> = FxHashMap::default();
        for (bid, block) in f.blocks.iter() {
            for &param in &block.params {
                def_blocks.insert(param, bid);
            }
            for inst in &block.insts {
                if let Some(result) = inst.result {
                    def_blocks.insert(result, bid);
                }
            }
        }
        for (bid, block) in f.blocks.iter() {
            for inst in &block.insts {
                let Some(result) = inst.result else {
                    continue;
                };
                match &inst.op {
                    InstOp::Alias { value } | InstOp::ReprConvert { value, .. } => {
                        aliases.union(*value, result);
                    }
                    InstOp::ArraySetUnique { array, .. } => {
                        aliases.union(*array, result);
                    }
                    _ => {}
                }
            }
            if let Some(term) = &block.term {
                for branch in term.branches() {
                    if !f.block_exists(branch.target) {
                        continue;
                    }
                    let params = &f.blocks[branch.target].params;
                    let mut edge: Vec<(ValueId, ValueId)> = Vec::new();
                    for (&arg, &param) in branch.args.iter().zip(params.iter()) {
                        if !f.value_exists(arg) || !f.value_exists(param) {
                            continue;
                        }
                        // A back-edge argument defined inside the loop produces a fresh token per
                        // iteration. Its current value does not denote the token held by the target
                        // parameter at the loop header; the parameter receives the previous
                        // iteration's token. Forward taint propagation still follows the branch.
                        let loop_local = cfg.dominates(branch.target, bid)
                            && def_blocks
                                .get(&arg)
                                .is_some_and(|def| cfg.dominates(branch.target, *def));
                        if !loop_local {
                            aliases.union(arg, param);
                        }
                        edge.push((arg, param));
                    }
                    for left in 0..edge.len() {
                        for right in (left + 1)..edge.len() {
                            let left_root = aliases.find(edge[left].0);
                            let right_root = aliases.find(edge[right].0);
                            if left_root == right_root {
                                aliases.union(edge[left].1, edge[right].1);
                            }
                        }
                    }
                }
            }
        }
        aliases
    }

    fn find(&mut self, value: ValueId) -> ValueId {
        let mut root = value;
        while let Some(&parent) = self.parent.get(&root) {
            if parent == root {
                break;
            }
            root = parent;
        }
        let mut current = value;
        while current != root {
            let Some(&parent) = self.parent.get(&current) else {
                break;
            };
            self.parent.insert(current, root);
            if parent == root {
                break;
            }
            current = parent;
        }
        root
    }

    fn union(&mut self, left: ValueId, right: ValueId) {
        let left_root = self.find(left);
        let right_root = self.find(right);
        if left_root != right_root {
            self.parent.insert(right_root, left_root);
        }
    }
}

fn extraction_result_owns_reference(f: &Function, result: Option<ValueId>) -> bool {
    result.is_some_and(|value| {
        f.value_exists(value)
            && f.values[value].facts.ty.holds_heap_reference()
            && matches!(
                f.values[value].facts.ownership,
                Some(Ownership::Owned | Ownership::Unique | Ownership::Shared)
            )
    })
}

/// Verifies a materialised function with the Low SSA verifier.
pub fn verify_materialized_function(
    function: &MaterializedFunction,
) -> Result<(), Vec<VerifyError>> {
    verify(&function.function)
}

/// Checks the type and ownership preconditions of one materialised direct-call contract.
///
/// The shared-heap contract distinguishes by-value scalars (`Value`), borrowed/region read-only
/// views, ownership transfer (`Unique`) and value-copy fallback (`ReferenceCounted`/`Deopt`).
/// A heap-bearing value cannot silently use `Value`, and a `Unique` transfer must consume an
/// owning token that the caller does not use again after the call.
fn check_call_contract(
    module: &MaterializedModule,
    caller_index: usize,
    call: &MaterializedCall,
    caller: &MaterializedFunction,
    callee: &MaterializedFunction,
    errors: &mut Vec<MaterializeVerifyError>,
) {
    let f = &caller.function;
    let cf = &callee.function;
    let mut push = |site: CallSiteId, message: String| {
        errors.push(MaterializeVerifyError {
            function: Some(f.name.clone()),
            site: Some(site),
            message,
        });
    };
    let mut token_aliases = TokenAliases::of_function(f);
    let mut unique_args: Vec<ValueId> = Vec::new();
    let mut unique_roots: FxHashMap<ValueId, (usize, ValueId)> = FxHashMap::default();
    for (index, &arg) in call.args.iter().enumerate() {
        let Some(convention) = call.arg_conventions.get(index).copied() else {
            continue;
        };
        let Some(arg_facts) = f.value_exists(arg).then(|| &f.values[arg].facts) else {
            continue;
        };
        let ty = &arg_facts.ty;
        match convention {
            Convention::Value => {
                if ty.holds_heap_reference() {
                    push(
                        call.site,
                        format!(
                            "value convention cannot pass heap-bearing argument {index} of type {ty}; use Borrowed, Unique or ReferenceCounted"
                        ),
                    );
                }
            }
            Convention::Borrowed => {
                if !ty.holds_heap_reference() {
                    push(
                        call.site,
                        format!(
                            "borrowed convention requires a heap-bearing argument type, found {ty} at argument {index}"
                        ),
                    );
                }
                check_borrowed_parameter(module, call, callee, index, &mut push);
            }
            Convention::Region(region) => {
                if !ty.holds_heap_reference() {
                    push(
                        call.site,
                        format!(
                            "region convention requires a heap-bearing argument type, found {ty} at argument {index}"
                        ),
                    );
                }
                if !cf.region_exists(region) {
                    push(
                        call.site,
                        format!(
                            "region convention names missing callee region {region:?} at argument {index}"
                        ),
                    );
                }
                check_borrowed_parameter(module, call, callee, index, &mut push);
            }
            Convention::Unique => {
                if !ty.holds_heap_reference() {
                    push(
                        call.site,
                        format!(
                            "unique convention requires a heap-bearing argument type, found {ty} at argument {index}"
                        ),
                    );
                }
                if !matches!(
                    arg_facts.ownership,
                    Some(Ownership::Owned | Ownership::Unique)
                ) {
                    push(
                        call.site,
                        format!(
                            "unique convention requires an owning Owned/Unique argument token, found {:?} at argument {index}",
                            arg_facts.ownership
                        ),
                    );
                }
                if arg_facts.region.is_some() || arg_facts.repr == Repr::Region {
                    push(
                        call.site,
                        format!("unique convention cannot transfer region-stored argument {index}"),
                    );
                }
                let root = token_aliases.find(arg);
                if let Some(&(_, first)) = unique_roots.get(&root) {
                    push(
                        call.site,
                        format!(
                            "unique convention transfers argument value {arg:?} more than once at one call (same token as {first:?})"
                        ),
                    );
                } else {
                    unique_roots.insert(root, (index, arg));
                }
                unique_args.push(arg);
            }
            Convention::ReferenceCounted | Convention::Deopt => {}
        }
    }
    // A unique token also passed under another convention in the same call gives the callee a
    // second view of the consumed token (for example a Unique transfer plus a Borrowed alias).
    for (&root, &(unique_index, _)) in &unique_roots {
        for (index, &arg) in call.args.iter().enumerate() {
            if index == unique_index || !f.value_exists(arg) {
                continue;
            }
            let Some(convention) = call.arg_conventions.get(index).copied() else {
                continue;
            };
            if convention == Convention::Unique {
                continue;
            }
            if token_aliases.find(arg) == root {
                push(
                    call.site,
                    format!(
                        "unique convention transfers the token of argument {unique_index} that is also passed with {convention:?} convention at argument {index}"
                    ),
                );
            }
        }
    }
    // A unique transfer consumes the caller's token. Propagate the transferred token forward over
    // the CFG: fresh instruction results replace their value with a new token, branch edges
    // reassign target parameters, and loop back-edges that pass fresh values do not taint them.
    if !unique_args.is_empty() {
        let transferred_roots: FxHashSet<ValueId> = unique_args
            .iter()
            .map(|arg| token_aliases.find(*arg))
            .collect();
        let mut seed: FxHashSet<ValueId> = FxHashSet::default();
        for (value, _) in f.values.iter() {
            if transferred_roots.contains(&token_aliases.find(value)) {
                seed.insert(value);
            }
        }
        if let Some(followed) = unique_transfer_reaches_use(f, call, &seed) {
            push(
                call.site,
                if followed {
                    "unique call transfer is followed by a use of the transferred caller token"
                        .to_owned()
                } else {
                    "unique call transfer reaches a use of the transferred caller token".to_owned()
                },
            );
        }
    }
    let result_type = match call.result {
        Some(result) => f
            .value_exists(result)
            .then(|| f.values[result].facts.ty.clone()),
        None => Some(cf.ret_ty.clone()),
    };
    if let Some(ty) = result_type {
        match call.result_convention {
            Some(Convention::Value) => {
                if ty.holds_heap_reference() {
                    if call.result.is_some() {
                        push(
                            call.site,
                            format!(
                                "value convention cannot return heap-bearing type {ty} from the call"
                            ),
                        );
                    } else {
                        push(
                            call.site,
                            format!(
                                "resultless call with value convention cannot discard heap-bearing callee result type {ty}; require a result slot"
                            ),
                        );
                    }
                }
            }
            Some(Convention::Unique) => {
                if let Some(result) = call.result {
                    if !f.value_exists(result) {
                        return;
                    }
                    let result_facts = &f.values[result].facts;
                    if !result_facts.ty.holds_heap_reference() {
                        push(
                            call.site,
                            format!(
                                "unique result convention requires a heap-bearing type, found {ty}"
                            ),
                        );
                    }
                    if !matches!(
                        result_facts.ownership,
                        Some(Ownership::Owned | Ownership::Unique)
                    ) {
                        push(
                            call.site,
                            format!(
                                "unique result convention requires an owning Owned/Unique caller result token, found {:?}",
                                result_facts.ownership
                            ),
                        );
                    }
                    if result_facts.region.is_some() || result_facts.repr == Repr::Region {
                        push(
                            call.site,
                            "unique result convention cannot return a region-stored result"
                                .to_owned(),
                        );
                    }
                } else if ty.holds_heap_reference() {
                    push(
                        call.site,
                        format!(
                            "resultless call with unique convention cannot discard heap-bearing callee result type {ty}; require a result slot"
                        ),
                    );
                }
            }
            _ => {}
        }
    }
    let _ = caller_index;
}

/// Checks that a borrowed/region callee parameter is only read without retaining or transferring
/// ownership: no mutation, consume, sharing, owner-count observation, region retag, owning
/// extraction, retaining container construction, escaping return/fail/defect, or ownership
/// transfer to another call. Block-parameter forwarding and heap-bearing extraction/container
/// results are followed so a borrowed view cannot be laundered through a branch argument,
/// extraction result or container result.
fn check_borrowed_parameter(
    module: &MaterializedModule,
    call: &MaterializedCall,
    callee: &MaterializedFunction,
    param_index: usize,
    push: &mut impl FnMut(CallSiteId, String),
) {
    let cf = &callee.function;
    let Some(&param) = cf.params.get(param_index) else {
        return;
    };
    let mut aliases: Vec<ValueId> = vec![param];
    loop {
        let mut changed = false;
        for (_, block) in cf.blocks.iter() {
            for inst in &block.insts {
                let Some(result) = inst.result else {
                    continue;
                };
                if !cf.value_exists(result) {
                    continue;
                }
                let alias = match &inst.op {
                    InstOp::Alias { value } | InstOp::ReprConvert { value, .. } => {
                        aliases.contains(value)
                    }
                    InstOp::ArrayGet { array, .. } | InstOp::ArrayGetProven { array, .. } => {
                        aliases.contains(array)
                    }
                    InstOp::RecordGet { base, .. } => aliases.contains(base),
                    InstOp::EnumField { value, .. } => aliases.contains(value),
                    InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => {
                        fields.iter().any(|value| aliases.contains(value))
                    }
                    InstOp::ArrayFromList { elems } => {
                        elems.iter().any(|value| aliases.contains(value))
                    }
                    InstOp::ArrayRepeat { value, .. } => aliases.contains(value),
                    InstOp::ArraySetUnique { array, value, .. } => {
                        aliases.contains(array) || aliases.contains(value)
                    }
                    InstOp::ArraySetCopy { array, value, .. } => {
                        aliases.contains(array) || aliases.contains(value)
                    }
                    _ => false,
                };
                if alias
                    && cf.values[result].facts.ty.holds_heap_reference()
                    && !aliases.contains(&result)
                {
                    aliases.push(result);
                    changed = true;
                }
            }
            if let Some(term) = &block.term {
                for branch in term.branches() {
                    if cf.block_exists(branch.target) {
                        let target = &cf.blocks[branch.target];
                        for (&arg, &target_param) in branch.args.iter().zip(target.params.iter()) {
                            if aliases.contains(&arg) && !aliases.contains(&target_param) {
                                aliases.push(target_param);
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut reject = |what: &str, block: BlockId| {
        push(
            call.site,
            format!(
                "borrowed/region argument {param_index} of {} is used by {what} in block {block:?}",
                cf.name
            ),
        );
    };
    for (bid, block) in cf.blocks.iter() {
        for (inst_index, inst) in block.insts.iter().enumerate() {
            let fields_alias =
                |fields: &[ValueId]| fields.iter().any(|value| aliases.contains(value));
            match &inst.op {
                InstOp::Drop { value } if aliases.contains(value) => {
                    reject("Drop", bid);
                }
                InstOp::Share { value } if aliases.contains(value) => {
                    reject("Share", bid);
                }
                InstOp::ArraySetUnique { array, value, .. } => {
                    if aliases.contains(array) {
                        reject("ArraySetUnique", bid);
                    }
                    if aliases.contains(value) {
                        reject("ArraySetUnique value", bid);
                    }
                }
                InstOp::ArraySetCopy { array, value, .. } => {
                    if aliases.contains(array) {
                        reject("ArraySetCopy array", bid);
                    }
                    if aliases.contains(value) {
                        reject("ArraySetCopy value", bid);
                    }
                }
                InstOp::RecordNew { fields } if fields_alias(fields) => {
                    reject("RecordNew", bid);
                }
                InstOp::EnumNew { fields, .. } if fields_alias(fields) => {
                    reject("EnumNew", bid);
                }
                InstOp::ArrayFromList { elems } if fields_alias(elems) => {
                    reject("ArrayFromList", bid);
                }
                InstOp::ArrayRepeat { value, .. } if aliases.contains(value) => {
                    reject("ArrayRepeat", bid);
                }
                InstOp::ArrayGet { array, .. } | InstOp::ArrayGetProven { array, .. }
                    if aliases.contains(array)
                        && extraction_result_owns_reference(cf, inst.result) =>
                {
                    reject("an owning ArrayGet extraction", bid);
                }
                InstOp::RecordGet { base, .. }
                    if aliases.contains(base)
                        && extraction_result_owns_reference(cf, inst.result) =>
                {
                    reject("an owning RecordGet extraction", bid);
                }
                InstOp::EnumField { value, .. }
                    if aliases.contains(value)
                        && extraction_result_owns_reference(cf, inst.result) =>
                {
                    reject("an owning EnumField extraction", bid);
                }
                InstOp::OwnershipUnique { value } if aliases.contains(value) => {
                    reject("OwnershipUnique", bid);
                }
                InstOp::ReprConvert { value, to, .. }
                    if aliases.contains(value) && *to == Repr::Region =>
                {
                    reject("ReprConvert to Region", bid);
                }
                InstOp::DirectCall { args, .. } => {
                    for (arg_index, arg) in args.iter().enumerate() {
                        if !aliases.contains(arg) {
                            continue;
                        }
                        let record = module.calls.iter().find(|record| {
                            record.caller == call.callee
                                && record.block == bid
                                && record.instruction == inst_index
                                && record.args == *args
                        });
                        let allowed = record.is_some_and(|record| {
                            record
                                .arg_conventions
                                .get(arg_index)
                                .is_some_and(|convention| {
                                    matches!(
                                        convention,
                                        Convention::Borrowed | Convention::Region(_)
                                    )
                                })
                        });
                        if !allowed {
                            reject("a direct call with a non-borrowing convention", bid);
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(term) = &block.term {
            match term {
                Terminator::Return { value } if aliases.contains(value) => {
                    reject("Return", bid);
                }
                Terminator::Fail { error, .. } if aliases.contains(error) => {
                    reject("Fail", bid);
                }
                Terminator::Defect(defect) => match &defect.message {
                    crate::ir::DefectMessage::None | crate::ir::DefectMessage::Static(_) => {}
                    crate::ir::DefectMessage::Value(value) if aliases.contains(value) => {
                        reject("a defect message", bid);
                    }
                    crate::ir::DefectMessage::ArraySetOutOfRange { index, size }
                        if aliases.contains(index) || aliases.contains(size) =>
                    {
                        reject("a defect index/size operand", bid);
                    }
                    _ => {}
                },
                _ => {}
            }
        }
    }
    let _ = call;
}

/// Propagates the transferred-token taint forward from one direct call over the CFG.
///
/// The state at a program point is the set of SSA values whose current runtime token is one of
/// the tokens transferred by the call. Fresh instruction results replace their value with a new
/// token, branch edges assign target parameters from their arguments, and re-entering the call
/// starts a new transfer after checking its arguments. The returned boolean is true when the
/// offending use is in the call block after the call.
fn unique_transfer_reaches_use(
    f: &Function,
    call: &MaterializedCall,
    seed: &FxHashSet<ValueId>,
) -> Option<bool> {
    use std::collections::VecDeque;

    let mut states: FxHashMap<(BlockId, usize), FxHashSet<ValueId>> = FxHashMap::default();
    let mut queued: FxHashSet<(BlockId, usize)> = FxHashSet::default();
    let mut work: VecDeque<(BlockId, usize)> = VecDeque::new();
    let start = (call.block, call.instruction + 1);
    let mut initial = seed.clone();
    if f.block_exists(call.block)
        && let Some(inst) = f.blocks[call.block].insts.get(call.instruction)
        && let Some(result) = inst.result
    {
        initial.remove(&result);
    }
    states.insert(start, initial);
    queued.insert(start);
    work.push_back(start);
    while let Some(point) = work.pop_front() {
        queued.remove(&point);
        let (bid, index) = point;
        if !f.block_exists(bid) {
            continue;
        }
        let block = &f.blocks[bid];
        let state = states.get(&point).cloned().unwrap_or_default();
        if index < block.insts.len() {
            let inst = &block.insts[index];
            let is_transfer_call = bid == call.block && index == call.instruction;
            let used = crate::verify::inst_used_values(inst);
            if used.iter().any(|value| state.contains(value)) {
                return Some(bid == call.block && index > call.instruction);
            }
            let aliases_operand = if is_transfer_call {
                false
            } else {
                match &inst.op {
                    InstOp::Alias { value } | InstOp::ReprConvert { value, .. } => {
                        state.contains(value)
                    }
                    InstOp::ArraySetUnique { array, .. } => state.contains(array),
                    _ => false,
                }
            };
            let mut out = state;
            if is_transfer_call {
                if let Some(result) = inst.result {
                    out.remove(&result);
                }
                out.extend(seed.iter().copied());
                if let Some(result) = inst.result {
                    out.remove(&result);
                }
            } else if let Some(result) = inst.result {
                out.remove(&result);
                if aliases_operand {
                    out.insert(result);
                }
            }
            let next = (bid, index + 1);
            if let Some(existing) = states.get_mut(&next) {
                let before = existing.len();
                existing.extend(out);
                if existing.len() != before && queued.insert(next) {
                    work.push_back(next);
                }
            } else {
                states.insert(next, out);
                queued.insert(next);
                work.push_back(next);
            }
            continue;
        }
        let Some(term) = &block.term else {
            continue;
        };
        let used = crate::verify::term_used_values(term);
        if used.iter().any(|value| state.contains(value)) {
            return Some(bid == call.block);
        }
        for branch in term.branches() {
            if !f.block_exists(branch.target) {
                continue;
            }
            let params = &f.blocks[branch.target].params;
            let mut edge = state.clone();
            for &param in params {
                edge.remove(&param);
            }
            for (&arg, &param) in branch.args.iter().zip(params.iter()) {
                if state.contains(&arg) {
                    edge.insert(param);
                }
            }
            let next = (branch.target, 0);
            if let Some(existing) = states.get_mut(&next) {
                let before = existing.len();
                existing.extend(edge);
                if existing.len() != before && queued.insert(next) {
                    work.push_back(next);
                }
            } else {
                states.insert(next, edge);
                queued.insert(next);
                work.push_back(next);
            }
        }
    }
    None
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
        check_call_contract(module, call.caller, call, caller, callee, &mut errors);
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
