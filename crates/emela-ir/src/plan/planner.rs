//! The memory-strategy planner: combined ownership, region, layout, representation, calling
//! convention and release decisions with an explicit cost model and fallback plan.
//!
//! The planner consumes fact-preserving SSA functions plus explicit planning metadata. It never
//! invents a fact: every selected strategy is justified by an established fact, a structural
//! use/escape proof or a documented contract, and every change to a value's facts is recorded as
//! a keep / kill / derive transition. When a constraint is unknown or carries a finalizer,
//! `with` release, host boundary or untracked representation, the planner keeps explicit
//! reference counting or deopts with a reason instead of emitting an unsound plan.

use std::collections::VecDeque;
use std::fmt::Write as _;

use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::facts::{ArrayElementLayout, FactKind, Facts, Ownership, Repr, Scalar, Type};
use crate::ir::*;

use super::cfg::Cfg;
use super::ir::*;

/// Counts in the use analysis saturate at this small cap so the fixed point over cyclic block
/// parameters is finite. The exact multiplicity is not used for correctness; zero/non-zero and
/// small relative costs are what decisions consume.
pub(super) const USE_COUNT_CAP: u32 = 16;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Uses {
    pub(super) reads: u32,
    pub(super) field_reads: u32,
    pub(super) mutations: u32,
    pub(super) drops: u32,
    pub(super) shares: u32,
    pub(super) stores: u32,
    pub(super) returns: u32,
    pub(super) failures: u32,
    pub(super) defect_reads: u32,
    pub(super) passed_to_call: u32,
    pub(super) call_mutates: bool,
    pub(super) call_escaping: bool,
    pub(super) call_escape_unknown: bool,
    pub(super) call_can_borrow: bool,
    pub(super) ownership_observable: bool,
    pub(super) share_rc_required: bool,
    pub(super) use_blocks: Vec<BlockId>,
    pub(super) branch_arg_targets: Vec<(BlockId, BlockId)>,
}

impl Default for Uses {
    fn default() -> Self {
        Uses {
            reads: 0,
            field_reads: 0,
            mutations: 0,
            drops: 0,
            shares: 0,
            stores: 0,
            returns: 0,
            failures: 0,
            defect_reads: 0,
            passed_to_call: 0,
            call_mutates: false,
            call_escaping: false,
            call_escape_unknown: false,
            call_can_borrow: true,
            ownership_observable: false,
            share_rc_required: false,
            use_blocks: Vec::new(),
            branch_arg_targets: Vec::new(),
        }
    }
}

fn capped_add(a: u32, b: u32) -> u32 {
    a.saturating_add(b).min(USE_COUNT_CAP)
}

impl Uses {
    pub(super) fn uses_ownership(&self) -> bool {
        self.mutations > 0
            || self.drops > 0
            || self.stores > 0
            || self.returns > 0
            || self.failures > 0
            || self.defect_reads > 0
            || self.shares > 0
            || self.ownership_observable
            || self.call_mutates
            || (self.passed_to_call > 0 && !self.call_can_borrow)
    }

    fn touch_block(&mut self, block: BlockId) {
        if !self.use_blocks.contains(&block) {
            self.use_blocks.push(block);
        }
    }

    fn is_empty(&self) -> bool {
        self.reads == 0
            && self.field_reads == 0
            && self.mutations == 0
            && self.drops == 0
            && self.shares == 0
            && self.stores == 0
            && self.returns == 0
            && self.failures == 0
            && self.defect_reads == 0
            && self.passed_to_call == 0
            && !self.call_mutates
            && !self.call_escaping
            && !self.call_escape_unknown
            && !self.ownership_observable
            && !self.share_rc_required
            && self.use_blocks.is_empty()
            && self.branch_arg_targets.is_empty()
    }

    fn normalize(&mut self) {
        self.use_blocks
            .sort_by_key(|block| u32::from(block.into_raw()));
        self.use_blocks.dedup();
        self.branch_arg_targets.sort_by_key(|(source, target)| {
            (u32::from(source.into_raw()), u32::from(target.into_raw()))
        });
        self.branch_arg_targets.dedup();
    }
}

/// Merges `src` into `dst` with monotone, order-independent lattice operations.
pub(super) fn merge_uses(dst: &mut Uses, src: &Uses) -> bool {
    let mut changed = false;
    let merge_count = |target: &mut u32, addition: u32, changed: &mut bool| {
        let next = capped_add(*target, addition);
        if next != *target {
            *target = next;
            *changed = true;
        }
    };
    merge_count(&mut dst.reads, src.reads, &mut changed);
    merge_count(&mut dst.field_reads, src.field_reads, &mut changed);
    merge_count(&mut dst.mutations, src.mutations, &mut changed);
    merge_count(&mut dst.drops, src.drops, &mut changed);
    merge_count(&mut dst.shares, src.shares, &mut changed);
    merge_count(&mut dst.stores, src.stores, &mut changed);
    merge_count(&mut dst.returns, src.returns, &mut changed);
    merge_count(&mut dst.failures, src.failures, &mut changed);
    merge_count(&mut dst.defect_reads, src.defect_reads, &mut changed);
    merge_count(&mut dst.passed_to_call, src.passed_to_call, &mut changed);
    if src.call_mutates && !dst.call_mutates {
        dst.call_mutates = true;
        changed = true;
    }
    if src.call_escaping && !dst.call_escaping {
        dst.call_escaping = true;
        changed = true;
    }
    if src.call_escape_unknown && !dst.call_escape_unknown {
        dst.call_escape_unknown = true;
        changed = true;
    }
    if !src.call_can_borrow && dst.call_can_borrow {
        dst.call_can_borrow = false;
        changed = true;
    }
    if src.ownership_observable && !dst.ownership_observable {
        dst.ownership_observable = true;
        changed = true;
    }
    if src.share_rc_required && !dst.share_rc_required {
        dst.share_rc_required = true;
        changed = true;
    }
    for block in &src.use_blocks {
        if !dst.use_blocks.contains(block) {
            dst.use_blocks.push(*block);
            changed = true;
        }
    }
    for edge in &src.branch_arg_targets {
        if !dst.branch_arg_targets.contains(edge) {
            dst.branch_arg_targets.push(*edge);
            changed = true;
        }
    }
    changed
}

#[derive(Debug, Clone)]
pub(super) struct FunctionAnalysis {
    pub(super) constraints: FunctionConstraints,
    pub(super) obligations: FxHashMap<ValueId, Obligations>,
    pub(super) uses: FxHashMap<ValueId, Uses>,
    pub(super) escape: FxHashMap<ValueId, EscapeState>,
    pub(super) proven_unique: FxHashMap<ValueId, bool>,
    pub(super) ranges: FxHashMap<ValueId, Option<crate::facts::IntRange>>,
    pub(super) sizes: FxHashMap<ValueId, Vec<crate::facts::SizeFact>>,
    pub(super) defs: FxHashMap<ValueId, PendingDef>,
}

#[derive(Debug, Clone)]
pub(super) struct DerivedCall {
    pub(super) site: CallSiteId,
    pub(super) caller: usize,
    pub(super) callee: usize,
    pub(super) input: CallSiteInput,
    pub(super) may_fail: ConstraintState,
    pub(super) may_suspend: ConstraintState,
    pub(super) host_interaction: bool,
    pub(super) escapes: Vec<EscapeState>,
    pub(super) escape_overrides: Vec<Option<EscapeState>>,
}

#[derive(Debug, Clone)]
pub(super) struct AnalysisResult {
    pub(super) analyses: Vec<FunctionAnalysis>,
    pub(super) derived_calls: Vec<DerivedCall>,
}

#[derive(Debug, Clone)]
pub(super) struct PendingDef {
    pub(super) block: BlockId,
    pub(super) op: InstOp,
}

#[derive(Debug, Clone)]
struct PendingValue {
    value: ValueId,
    ty: Type,
    input_facts: Facts,
    planned_facts: Facts,
    strategy: StrategyPlan,
    shape: ShapePlan,
    aggregate: AggregatePlan,
    release: ReleasePlan,
    constraints: ValueConstraints,
    guard: Option<GuardId>,
    rule: SmolStr,
    transitions: Vec<PlanFactTransition>,
}

fn value_index(value: ValueId) -> usize {
    u32::from(value.into_raw()) as usize
}

fn region_index(region: RegionId) -> usize {
    u32::from(region.into_raw()) as usize
}

fn combine_state(a: ConstraintState, b: ConstraintState) -> ConstraintState {
    match (a, b) {
        (ConstraintState::Known(true), _) | (_, ConstraintState::Known(true)) => {
            ConstraintState::Known(true)
        }
        (ConstraintState::Unknown, _) | (_, ConstraintState::Unknown) => ConstraintState::Unknown,
        _ => ConstraintState::Known(false),
    }
}

fn escape_rank(state: EscapeState) -> u8 {
    match state {
        EscapeState::NonEscaping => 0,
        EscapeState::Unknown => 1,
        EscapeState::Escaping => 2,
    }
}

fn local_constraints(f: &Function) -> (ConstraintState, ConstraintState, bool, bool) {
    let mut body_fail = false;
    let mut body_suspend = false;
    let mut host_interaction = false;
    let mut has_with_release = false;
    let mut has_direct_call = false;
    for (_, block) in f.blocks.iter() {
        if let Some(Terminator::Fail { .. }) = &block.term {
            body_fail = true;
        }
        for inst in &block.insts {
            match &inst.op {
                InstOp::Observe(event) => match event.kind {
                    EventKind::Suspend => body_suspend = true,
                    EventKind::HostCall => host_interaction = true,
                    EventKind::WithRelease => has_with_release = true,
                    EventKind::Effect(_) => {}
                },
                InstOp::DirectCall { .. } => {
                    has_direct_call = true;
                }
                _ => {}
            }
        }
    }
    let fail = if body_fail {
        ConstraintState::Known(true)
    } else if has_direct_call {
        ConstraintState::Unknown
    } else {
        ConstraintState::Known(false)
    };
    let suspend = if body_suspend {
        ConstraintState::Known(true)
    } else if has_direct_call {
        ConstraintState::Unknown
    } else {
        ConstraintState::Known(false)
    };
    (
        fail,
        suspend,
        host_interaction || has_direct_call,
        has_with_release || has_direct_call,
    )
}

pub(super) fn type_obligations(ty: &Type, rules: &[(Type, Obligations)]) -> Obligations {
    let mut result = Obligations::pure_data();
    for (rule_ty, obligations) in rules {
        if rule_ty == ty {
            result = result.merge(*obligations);
        }
    }
    match ty {
        Type::Array(elem) => result = result.merge(type_obligations(elem, rules)),
        Type::Record(fields) => {
            for field in fields {
                result = result.merge(type_obligations(field, rules));
            }
        }
        Type::Sum(variants) => {
            for fields in variants {
                for field in fields {
                    result = result.merge(type_obligations(field, rules));
                }
            }
        }
        _ => {}
    }
    result
}

fn value_obligations(ty: &Type, metadata: &FunctionMetadata, value: ValueId) -> Obligations {
    let mut obligations = type_obligations(ty, &metadata.type_obligations);
    if let Some(extra) = metadata.value_obligations.get(&value) {
        obligations = obligations.merge(*extra);
    }
    obligations
}

type ScanResult = (
    FxHashMap<ValueId, Uses>,
    FxHashMap<ValueId, Vec<ValueId>>,
    FxHashMap<ValueId, PendingDef>,
);

fn scan_function(f: &Function) -> ScanResult {
    let mut uses: FxHashMap<ValueId, Uses> = FxHashMap::default();
    let mut escape_imp: FxHashMap<ValueId, Vec<ValueId>> = FxHashMap::default();
    let mut defs: FxHashMap<ValueId, PendingDef> = FxHashMap::default();
    for (bid, block) in f.blocks.iter() {
        for inst in &block.insts {
            if let Some(result) = inst.result {
                defs.insert(
                    result,
                    PendingDef {
                        block: bid,
                        op: inst.op.clone(),
                    },
                );
            }
        }
    }

    let touch_read = |uses: &mut FxHashMap<ValueId, Uses>, block: BlockId, v: ValueId| {
        let u = uses.entry(v).or_default();
        u.reads = capped_add(u.reads, 1);
        u.touch_block(block);
    };
    let touch_field_read = |uses: &mut FxHashMap<ValueId, Uses>, block: BlockId, v: ValueId| {
        let u = uses.entry(v).or_default();
        u.field_reads = capped_add(u.field_reads, 1);
        u.touch_block(block);
    };
    let touch_mutation = |uses: &mut FxHashMap<ValueId, Uses>, block: BlockId, v: ValueId| {
        let u = uses.entry(v).or_default();
        u.mutations = capped_add(u.mutations, 1);
        u.touch_block(block);
    };
    let touch_store = |uses: &mut FxHashMap<ValueId, Uses>, block: BlockId, v: ValueId| {
        let u = uses.entry(v).or_default();
        u.stores = capped_add(u.stores, 1);
        u.touch_block(block);
    };

    for (bid, block) in f.blocks.iter() {
        for inst in &block.insts {
            match &inst.op {
                InstOp::Const(_) | InstOp::Observe(_) => {}
                InstOp::Binary { lhs, rhs, .. } | InstOp::FloatBinary { lhs, rhs, .. } => {
                    touch_read(&mut uses, bid, *lhs);
                    touch_read(&mut uses, bid, *rhs);
                }
                InstOp::Unary { operand, .. }
                | InstOp::FloatNeg { value: operand }
                | InstOp::Sqrt { value: operand } => {
                    touch_read(&mut uses, bid, *operand);
                }
                InstOp::ArrayLen { array } => touch_read(&mut uses, bid, *array),
                InstOp::ArrayGet {
                    array,
                    index,
                    guard,
                } => {
                    touch_read(&mut uses, bid, *array);
                    touch_read(&mut uses, bid, *index);
                    touch_read(&mut uses, bid, *guard);
                    if let Some(result) = inst.result
                        && f.values[result].facts.ty.holds_heap_reference()
                    {
                        escape_imp.entry(result).or_default().push(*array);
                    }
                }
                InstOp::ArrayGetProven { array, index } => {
                    touch_read(&mut uses, bid, *array);
                    touch_read(&mut uses, bid, *index);
                    if let Some(result) = inst.result
                        && f.values[result].facts.ty.holds_heap_reference()
                    {
                        escape_imp.entry(result).or_default().push(*array);
                    }
                }
                InstOp::ArraySetUnique {
                    array,
                    index,
                    value,
                    bounds_guard,
                    unique_guard,
                } => {
                    touch_mutation(&mut uses, bid, *array);
                    touch_read(&mut uses, bid, *index);
                    touch_store(&mut uses, bid, *value);
                    touch_read(&mut uses, bid, *bounds_guard);
                    if let Some(guard) = unique_guard {
                        touch_read(&mut uses, bid, *guard);
                    }
                    if let Some(result) = inst.result {
                        escape_imp.entry(result).or_default().push(*array);
                        escape_imp.entry(result).or_default().push(*value);
                    }
                }
                InstOp::ArraySetCopy {
                    array,
                    index,
                    value,
                    bounds_guard,
                } => {
                    touch_read(&mut uses, bid, *array);
                    touch_read(&mut uses, bid, *index);
                    touch_store(&mut uses, bid, *value);
                    touch_read(&mut uses, bid, *bounds_guard);
                    if let Some(result) = inst.result {
                        escape_imp.entry(result).or_default().push(*value);
                    }
                }
                InstOp::ArrayRepeat { value, len } => {
                    touch_store(&mut uses, bid, *value);
                    touch_read(&mut uses, bid, *len);
                    if let Some(result) = inst.result {
                        escape_imp.entry(result).or_default().push(*value);
                    }
                }
                InstOp::ArrayFromList { elems } => {
                    for elem in elems {
                        touch_store(&mut uses, bid, *elem);
                    }
                    if let Some(result) = inst.result {
                        for elem in elems {
                            escape_imp.entry(result).or_default().push(*elem);
                        }
                    }
                }
                InstOp::RecordNew { fields } => {
                    for field in fields {
                        touch_store(&mut uses, bid, *field);
                    }
                    if let Some(result) = inst.result {
                        for field in fields {
                            escape_imp.entry(result).or_default().push(*field);
                        }
                    }
                }
                InstOp::RecordGet { base, .. } => {
                    touch_field_read(&mut uses, bid, *base);
                    if let Some(result) = inst.result
                        && f.values[result].facts.ty.holds_heap_reference()
                    {
                        escape_imp.entry(result).or_default().push(*base);
                    }
                }
                InstOp::EnumNew { fields, .. } => {
                    for field in fields {
                        touch_store(&mut uses, bid, *field);
                    }
                    if let Some(result) = inst.result {
                        for field in fields {
                            escape_imp.entry(result).or_default().push(*field);
                        }
                    }
                }
                InstOp::EnumTag { value } => touch_read(&mut uses, bid, *value),
                InstOp::EnumField { value, .. } => {
                    touch_field_read(&mut uses, bid, *value);
                    if let Some(result) = inst.result
                        && f.values[result].facts.ty.holds_heap_reference()
                    {
                        escape_imp.entry(result).or_default().push(*value);
                    }
                }
                InstOp::OwnershipUnique { value } => {
                    touch_read(&mut uses, bid, *value);
                    uses.entry(*value).or_default().ownership_observable = true;
                }
                InstOp::StringAppend { lhs, rhs } => {
                    touch_read(&mut uses, bid, *lhs);
                    touch_read(&mut uses, bid, *rhs);
                }
                InstOp::Share { value } => {
                    let u = uses.entry(*value).or_default();
                    u.shares = capped_add(u.shares, 1);
                    u.touch_block(bid);
                    if let Some(result) = inst.result {
                        escape_imp.entry(result).or_default().push(*value);
                    }
                }
                InstOp::Drop { value } => {
                    let u = uses.entry(*value).or_default();
                    u.drops = capped_add(u.drops, 1);
                    u.touch_block(bid);
                }
                InstOp::Alias { value } | InstOp::CopyValue { value } => {
                    touch_read(&mut uses, bid, *value);
                    if let Some(result) = inst.result {
                        escape_imp.entry(result).or_default().push(*value);
                    }
                }
                InstOp::Move { value } => {
                    let u = uses.entry(*value).or_default();
                    u.mutations = capped_add(u.mutations, 1);
                    u.touch_block(bid);
                    if let Some(result) = inst.result {
                        escape_imp.entry(result).or_default().push(*value);
                    }
                }
                InstOp::RegionReset { .. } => {}
                InstOp::DirectCall { args, .. } => {
                    for arg in args {
                        let u = uses.entry(*arg).or_default();
                        u.passed_to_call = capped_add(u.passed_to_call, 1);
                        u.call_escape_unknown = true;
                        u.call_can_borrow = false;
                        u.touch_block(bid);
                    }
                }
                InstOp::ReprConvert { value, .. } => {
                    touch_read(&mut uses, bid, *value);
                    if let Some(result) = inst.result {
                        escape_imp.entry(result).or_default().push(*value);
                    }
                }
            }
        }
        if let Some(term) = &block.term {
            match term {
                Terminator::Br(branch) => {
                    record_branch_arg_uses(branch, bid, &mut uses);
                }
                Terminator::CondBr {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    touch_read(&mut uses, bid, *cond);
                    record_branch_arg_uses(then_branch, bid, &mut uses);
                    record_branch_arg_uses(else_branch, bid, &mut uses);
                }
                Terminator::Guard { cond, pass, fail } => {
                    touch_read(&mut uses, bid, *cond);
                    if let Some(branch) = pass {
                        record_branch_arg_uses(branch, bid, &mut uses);
                    }
                    if let Some(branch) = fail {
                        record_branch_arg_uses(branch, bid, &mut uses);
                    }
                }
                Terminator::Defect(defect) => match &defect.message {
                    DefectMessage::None | DefectMessage::Static(_) => {}
                    DefectMessage::Value(value) => {
                        let u = uses.entry(*value).or_default();
                        u.defect_reads = capped_add(u.defect_reads, 1);
                        u.touch_block(bid);
                    }
                    DefectMessage::ArraySetOutOfRange { index, size } => {
                        touch_read(&mut uses, bid, *index);
                        touch_read(&mut uses, bid, *size);
                    }
                },
                Terminator::Fail { error, .. } => {
                    let u = uses.entry(*error).or_default();
                    u.failures = capped_add(u.failures, 1);
                    u.touch_block(bid);
                }
                Terminator::Return { value } => {
                    let u = uses.entry(*value).or_default();
                    u.returns = capped_add(u.returns, 1);
                    u.touch_block(bid);
                }
                Terminator::Unreachable => {}
            }
        }
    }
    for u in uses.values_mut() {
        u.normalize();
    }
    (uses, escape_imp, defs)
}

fn record_branch_arg_uses(
    branch: &Branch,
    source_block: BlockId,
    uses: &mut FxHashMap<ValueId, Uses>,
) {
    for arg in &branch.args {
        let u = uses.entry(*arg).or_default();
        u.touch_block(source_block);
        u.branch_arg_targets.push((source_block, branch.target));
    }
}

fn branch_edges_of(
    functions: &[FunctionInput],
) -> Vec<(usize, ValueId, ValueId, BlockId, BlockId)> {
    let mut edges = Vec::new();
    for (fn_index, input) in functions.iter().enumerate() {
        let f = &input.function;
        for (source_block, block) in f.blocks.iter() {
            let Some(term) = &block.term else {
                continue;
            };
            for branch in term.branches() {
                let target_exists = (u32::from(branch.target.into_raw()) as usize) < f.blocks.len();
                if !target_exists {
                    continue;
                }
                let target = &f.blocks[branch.target];
                for (index, arg) in branch.args.iter().enumerate() {
                    if let Some(param) = target.params.get(index) {
                        edges.push((fn_index, *param, *arg, source_block, branch.target));
                    }
                }
            }
        }
    }
    edges.sort_by_key(|(function, param, arg, source, target)| {
        (
            *function,
            u32::from(param.into_raw()),
            u32::from(arg.into_raw()),
            u32::from(source.into_raw()),
            u32::from(target.into_raw()),
        )
    });
    edges.dedup();
    edges
}

fn alias_value_edges(functions: &[FunctionInput]) -> Vec<(usize, ValueId, ValueId)> {
    let mut edges = Vec::new();
    for (fn_index, input) in functions.iter().enumerate() {
        let f = &input.function;
        for (_, block) in f.blocks.iter() {
            for inst in &block.insts {
                let Some(result) = inst.result else {
                    continue;
                };
                let alias_operand = match &inst.op {
                    InstOp::Share { value }
                    | InstOp::Alias { value }
                    | InstOp::ReprConvert { value, .. } => Some(*value),
                    InstOp::ArraySetUnique { array, .. } => Some(*array),
                    InstOp::ArrayGet { array, .. } | InstOp::ArrayGetProven { array, .. }
                        if f.values[result].facts.ty.holds_heap_reference() =>
                    {
                        Some(*array)
                    }
                    InstOp::RecordGet { base, .. }
                        if f.values[result].facts.ty.holds_heap_reference() =>
                    {
                        Some(*base)
                    }
                    InstOp::EnumField { value, .. }
                        if f.values[result].facts.ty.holds_heap_reference() =>
                    {
                        Some(*value)
                    }
                    _ => None,
                };
                if let Some(operand) = alias_operand {
                    // Uses of an alias are uses of the operand storage. The propagation is
                    // transitive with branch parameters and other alias instructions.
                    edges.push((fn_index, result, operand));
                }
            }
        }
    }
    edges.sort_by_key(|(function, source, target)| {
        (
            *function,
            u32::from(source.into_raw()),
            u32::from(target.into_raw()),
        )
    });
    edges.dedup();
    edges
}

fn propagate_uses(uses: &mut [FxHashMap<ValueId, Uses>], edges: &[(usize, ValueId, ValueId)]) {
    let mut adjacency: FxHashMap<(usize, ValueId), Vec<(usize, ValueId)>> = FxHashMap::default();
    let mut nodes: Vec<(usize, ValueId)> = Vec::new();
    for (function, source, target) in edges {
        let key = (*function, *source);
        let target = (*function, *target);
        adjacency.entry(key).or_default().push(target);
        if !nodes.contains(&key) {
            nodes.push(key);
        }
    }
    nodes.sort_by_key(|(function, value)| (*function, u32::from(value.into_raw())));
    let mut queue: VecDeque<(usize, ValueId)> = VecDeque::new();
    let mut queued: FxHashSet<(usize, ValueId)> = FxHashSet::default();
    for node in nodes {
        queued.insert(node);
        queue.push_back(node);
    }
    while let Some(node) = queue.pop_front() {
        queued.remove(&node);
        let source = uses[node.0].get(&node.1).cloned().unwrap_or_default();
        if source.is_empty() {
            continue;
        }
        let Some(targets) = adjacency.get(&node).cloned() else {
            continue;
        };
        for target in targets {
            let changed = {
                let dst = uses[target.0].entry(target.1).or_default();
                merge_uses(dst, &source)
            };
            if changed && adjacency.contains_key(&target) && queued.insert(target) {
                queue.push_back(target);
            }
        }
    }
    for function_uses in uses.iter_mut() {
        for u in function_uses.values_mut() {
            u.normalize();
        }
    }
}

type ObservableNode = (usize, ValueId);
type ObservableEdge = (ObservableNode, ObservableNode);

fn propagate_observability(
    uses: &mut [FxHashMap<ValueId, Uses>],
    edges: &[ObservableEdge],
    seeds: &[ObservableNode],
) {
    let mut adjacency: FxHashMap<(usize, ValueId), Vec<(usize, ValueId)>> = FxHashMap::default();
    for (source, target) in edges {
        adjacency.entry(*source).or_default().push(*target);
    }
    let mut queue: VecDeque<(usize, ValueId)> = VecDeque::new();
    for seed in seeds {
        let entry = uses[seed.0].entry(seed.1).or_default();
        if !entry.ownership_observable {
            entry.ownership_observable = true;
            queue.push_back(*seed);
        } else if !queue.contains(seed) {
            queue.push_back(*seed);
        }
    }
    while let Some(node) = queue.pop_front() {
        if let Some(targets) = adjacency.get(&node) {
            for &target in targets {
                let entry = uses[target.0].entry(target.1).or_default();
                if !entry.ownership_observable {
                    entry.ownership_observable = true;
                    queue.push_back(target);
                }
            }
        }
    }
}

fn propagate_share_rc_required(
    uses: &mut [FxHashMap<ValueId, Uses>],
    edges: &[ObservableEdge],
    seeds: &[ObservableNode],
) {
    let mut adjacency: FxHashMap<ObservableNode, Vec<ObservableNode>> = FxHashMap::default();
    for (source, target) in edges {
        adjacency.entry(*source).or_default().push(*target);
    }
    let mut queue: VecDeque<ObservableNode> = VecDeque::new();
    for seed in seeds {
        let entry = uses[seed.0].entry(seed.1).or_default();
        if !entry.share_rc_required {
            entry.share_rc_required = true;
            queue.push_back(*seed);
        } else if !queue.contains(seed) {
            queue.push_back(*seed);
        }
    }
    while let Some(node) = queue.pop_front() {
        if let Some(targets) = adjacency.get(&node) {
            for &target in targets {
                let entry = uses[target.0].entry(target.1).or_default();
                if !entry.share_rc_required {
                    entry.share_rc_required = true;
                    queue.push_back(target);
                }
            }
        }
    }
}

pub(super) fn analyze_input(input: &PlanInput) -> Result<AnalysisResult, PlanError> {
    let function_count = input.functions.len();
    let mut base_uses = Vec::with_capacity(function_count);
    let mut escape_imp_by_fn = Vec::with_capacity(function_count);
    let mut defs_by_fn = Vec::with_capacity(function_count);
    let mut obligations_by_fn = Vec::with_capacity(function_count);
    let mut local_states = Vec::with_capacity(function_count);
    let mut metadata_with_release = Vec::with_capacity(function_count);
    for function_input in &input.functions {
        let f = &function_input.function;
        let (uses, escape_imp, defs) = scan_function(f);
        base_uses.push(uses);
        escape_imp_by_fn.push(escape_imp);
        defs_by_fn.push(defs);
        let local = local_constraints(f);
        local_states.push(local);
        let mut obligations = FxHashMap::default();
        for (value, data) in f.values.iter() {
            obligations.insert(
                value,
                value_obligations(&data.facts.ty, &function_input.metadata, value),
            );
        }
        metadata_with_release.push(
            obligations
                .values()
                .copied()
                .any(|obligation| obligation.with_release),
        );
        obligations_by_fn.push(obligations);
    }

    // Validate and normalize call sites.
    let mut normalized_inputs = Vec::with_capacity(input.calls.len());
    for (site, call) in input.calls.iter().enumerate() {
        let caller = call.caller;
        let callee = call.callee;
        if caller >= function_count {
            return Err(PlanError::new(
                None,
                format!("call site {site} has unknown caller index {caller}"),
            ));
        }
        if callee >= function_count {
            return Err(PlanError::new(
                None,
                format!("call site {site} has unknown callee index {callee}"),
            ));
        }
        let callee_fn = &input.functions[callee].function;
        if call.args.len() != callee_fn.params.len() {
            return Err(PlanError::new(
                Some(callee_fn.name.clone()),
                format!(
                    "call site {site} passes {} arguments, callee has {} parameters",
                    call.args.len(),
                    callee_fn.params.len()
                ),
            ));
        }
        if let Some(result) = call.result
            && !input.functions[caller].function.value_exists(result)
        {
            return Err(PlanError::new(
                Some(input.functions[caller].function.name.clone()),
                format!("call site {site} result value does not exist"),
            ));
        }
        for (index, arg) in call.args.iter().enumerate() {
            if !input.functions[caller].function.value_exists(*arg) {
                return Err(PlanError::new(
                    Some(input.functions[caller].function.name.clone()),
                    format!("call site {site} argument {index} value does not exist in caller"),
                ));
            }
        }
        let mut escape_overrides = Vec::with_capacity(call.args.len());
        for index in 0..call.args.len() {
            escape_overrides.push(call.escapes_args.get(index).and_then(|value| *value));
        }
        let mut normalized = call.clone();
        normalized.escapes_args = escape_overrides.clone();
        normalized_inputs.push(normalized);
    }

    // Fixed point over the call graph for function summaries. The join is order-independent.
    let mut constraints: Vec<FunctionConstraints> = (0..function_count)
        .map(|index| {
            let (local_fail, local_suspend, local_host, local_with) = local_states[index];
            let metadata_may_fail = input.functions[index].metadata.may_fail;
            let metadata_may_suspend = input.functions[index].metadata.may_suspend;
            let metadata_with = metadata_with_release[index];
            let effective_may_fail = combine_state(
                local_fail,
                metadata_may_fail.unwrap_or(ConstraintState::Known(false)),
            );
            let effective_may_suspend = combine_state(
                local_suspend,
                metadata_may_suspend.unwrap_or(ConstraintState::Known(false)),
            );
            FunctionConstraints {
                may_fail: effective_may_fail,
                may_suspend: effective_may_suspend,
                host_interaction: local_host,
                has_with_release: local_with || metadata_with,
                local_may_fail: local_fail,
                local_may_suspend: local_suspend,
                local_host_interaction: local_host,
                local_has_with_release: local_with,
                call_may_fail: ConstraintState::Known(false),
                call_may_suspend: ConstraintState::Known(false),
                call_host_interaction: false,
                call_has_with_release: false,
                metadata_may_fail,
                metadata_may_suspend,
                metadata_has_with_release: metadata_with,
            }
        })
        .collect();
    loop {
        let mut changed = false;
        for (fn_index, function_input) in input.functions.iter().enumerate() {
            let mut call_fail = ConstraintState::Known(false);
            let mut call_suspend = ConstraintState::Known(false);
            let mut call_host = false;
            let mut call_with = false;
            for call in &normalized_inputs {
                if call.caller != fn_index {
                    continue;
                }
                let callee = &constraints[call.callee];
                let effective_fail = call.may_fail.map_or(callee.may_fail, |override_state| {
                    combine_state(callee.may_fail, override_state)
                });
                let effective_suspend = call
                    .may_suspend
                    .map_or(callee.may_suspend, |override_state| {
                        combine_state(callee.may_suspend, override_state)
                    });
                call_fail = combine_state(call_fail, effective_fail);
                call_suspend = combine_state(call_suspend, effective_suspend);
                call_host |= callee.host_interaction;
                call_with |= callee.has_with_release;
            }
            let (local_fail, local_suspend, local_host, local_with) = local_states[fn_index];
            let meta_fail = constraints[fn_index].metadata_may_fail;
            let meta_suspend = constraints[fn_index].metadata_may_suspend;
            let meta_with = constraints[fn_index].metadata_has_with_release;
            let may_fail = combine_state(
                combine_state(local_fail, call_fail),
                meta_fail.unwrap_or(ConstraintState::Known(false)),
            );
            let may_suspend = combine_state(
                combine_state(local_suspend, call_suspend),
                meta_suspend.unwrap_or(ConstraintState::Known(false)),
            );
            let host_interaction = local_host || call_host;
            let has_with_release = local_with || call_with || meta_with;
            let next = FunctionConstraints {
                may_fail,
                may_suspend,
                host_interaction,
                has_with_release,
                local_may_fail: local_fail,
                local_may_suspend: local_suspend,
                local_host_interaction: local_host,
                local_has_with_release: local_with,
                call_may_fail: call_fail,
                call_may_suspend: call_suspend,
                call_host_interaction: call_host,
                call_has_with_release: call_with,
                metadata_may_fail: meta_fail,
                metadata_may_suspend: meta_suspend,
                metadata_has_with_release: meta_with,
            };
            if next != constraints[fn_index] {
                constraints[fn_index] = next;
                changed = true;
            }
            let _ = function_input;
        }
        if !changed {
            break;
        }
    }

    // Build branch and alias propagation edges over all functions.
    let branch_edges = branch_edges_of(&input.functions);
    let alias_edges = alias_value_edges(&input.functions);
    let mut use_edges: Vec<(usize, ValueId, ValueId)> = branch_edges
        .iter()
        .map(|(function, param, arg, _, _)| (*function, *param, *arg))
        .collect();
    use_edges.extend(alias_edges.iter().copied());
    use_edges.sort_by_key(|(function, source, target)| {
        (
            *function,
            u32::from(source.into_raw()),
            u32::from(target.into_raw()),
        )
    });
    use_edges.dedup();

    // Ownership-count observations propagate symmetrically over branch parameters, storage
    // aliases, direct-call instructions and explicit direct-call edges: a probe on any alias
    // observes owner counts of the shared storage and disqualifies non-owning Share elision.
    let mut name_to_function: FxHashMap<&str, Option<usize>> = FxHashMap::default();
    for (index, function_input) in input.functions.iter().enumerate() {
        let name = function_input.function.name.as_str();
        if let Some(existing) = name_to_function.get_mut(name) {
            *existing = None;
        } else {
            name_to_function.insert(name, Some(index));
        }
    }
    let mut observable_edges: Vec<ObservableEdge> = Vec::new();
    let mut observable_seeds: Vec<ObservableNode> = Vec::new();
    let push_pair = |edges: &mut Vec<ObservableEdge>, a: (usize, ValueId), b: (usize, ValueId)| {
        if a != b {
            edges.push((a, b));
            edges.push((b, a));
        } else {
            edges.push((a, b));
        }
    };
    for (function, param, arg, _, _) in &branch_edges {
        push_pair(
            &mut observable_edges,
            (*function, *param),
            (*function, *arg),
        );
    }
    for (function, result, source) in &alias_edges {
        push_pair(
            &mut observable_edges,
            (*function, *result),
            (*function, *source),
        );
    }
    for call in &normalized_inputs {
        let callee_params = &input.functions[call.callee].function.params;
        for (arg_index, arg) in call.args.iter().enumerate() {
            if let Some(param) = callee_params.get(arg_index) {
                push_pair(
                    &mut observable_edges,
                    (call.caller, *arg),
                    (call.callee, *param),
                );
            } else {
                observable_seeds.push((call.caller, *arg));
            }
        }
    }
    for (fn_index, function_input) in input.functions.iter().enumerate() {
        for (_, block) in function_input.function.blocks.iter() {
            for inst in &block.insts {
                if let InstOp::DirectCall { callee, args } = &inst.op {
                    match name_to_function.get(callee.as_str()) {
                        Some(Some(callee_index)) => {
                            let callee_params = &input.functions[*callee_index].function.params;
                            for (arg_index, arg) in args.iter().enumerate() {
                                if let Some(param) = callee_params.get(arg_index) {
                                    push_pair(
                                        &mut observable_edges,
                                        (fn_index, *arg),
                                        (*callee_index, *param),
                                    );
                                } else {
                                    observable_seeds.push((fn_index, *arg));
                                }
                            }
                        }
                        _ => {
                            for arg in args {
                                observable_seeds.push((fn_index, *arg));
                            }
                        }
                    }
                }
            }
        }
    }
    {
        let mut edges = observable_edges.clone();
        edges.sort_by_key(|((sf, source), (tf, target))| {
            (
                *sf,
                u32::from(source.into_raw()),
                *tf,
                u32::from(target.into_raw()),
            )
        });
        edges.dedup();
        observable_edges = edges;
    }
    for (fn_index, function_uses) in base_uses.iter().enumerate() {
        for (value, inject) in function_uses {
            if inject.ownership_observable {
                observable_seeds.push((fn_index, *value));
            }
        }
    }

    // Global escape graph: internal edges, branch parameter edges and call edges.
    type Node = (usize, ValueId);
    let mut adjacency: FxHashMap<Node, Vec<Node>> = FxHashMap::default();
    let mut escaping_seeds: Vec<Node> = Vec::new();
    let mut unknown_marks: FxHashSet<Node> = FxHashSet::default();
    for (fn_index, functions) in input.functions.iter().enumerate() {
        let f = &functions.function;
        for (value, _) in f.values.iter() {
            let node = (fn_index, value);
            if let Some(targets) = escape_imp_by_fn[fn_index].get(&value) {
                for target in targets {
                    adjacency.entry(node).or_default().push((fn_index, *target));
                }
            }
            if let Some(u) = base_uses[fn_index].get(&value)
                && (u.returns > 0 || u.failures > 0 || u.defect_reads > 0)
            {
                escaping_seeds.push(node);
            }
            if let Some(overrides) = functions.metadata.value_escape.get(&value) {
                match overrides {
                    EscapeState::Escaping => escaping_seeds.push(node),
                    EscapeState::Unknown => {
                        unknown_marks.insert(node);
                    }
                    EscapeState::NonEscaping => {}
                }
            }
        }
    }
    for (function, param, arg, _, _) in &branch_edges {
        adjacency
            .entry((*function, *param))
            .or_default()
            .push((*function, *arg));
    }
    for (call_index, call) in normalized_inputs.iter().enumerate() {
        let callee_params = input.functions[call.callee].function.params.clone();
        for (arg_index, arg) in call.args.iter().enumerate() {
            let escape_override = call.escapes_args.get(arg_index).and_then(|value| *value);
            let _site = call_index;
            let Some(callee_param) = callee_params.get(arg_index).copied() else {
                return Err(PlanError::new(
                    None,
                    format!("call site {call_index} argument {arg_index} has no callee parameter"),
                ));
            };
            adjacency
                .entry((call.callee, callee_param))
                .or_default()
                .push((call.caller, *arg));
            match escape_override {
                Some(EscapeState::Escaping) => {
                    escaping_seeds.push((call.caller, *arg));
                }
                Some(EscapeState::Unknown) => {
                    unknown_marks.insert((call.caller, *arg));
                }
                Some(EscapeState::NonEscaping) | None => {}
            }
        }
    }
    let mut escaping: FxHashSet<Node> = FxHashSet::default();
    let mut queue: VecDeque<Node> = VecDeque::new();
    for seed in escaping_seeds {
        if escaping.insert(seed) {
            queue.push_back(seed);
        }
    }
    while let Some(node) = queue.pop_front() {
        if let Some(targets) = adjacency.get(&node) {
            for &target in targets {
                if escaping.insert(target) {
                    queue.push_back(target);
                }
            }
        }
    }
    let mut unknown: FxHashSet<Node> = FxHashSet::default();
    let mut queue: VecDeque<Node> = VecDeque::new();
    for mark in unknown_marks {
        if unknown.insert(mark) {
            queue.push_back(mark);
        }
    }
    while let Some(node) = queue.pop_front() {
        if let Some(targets) = adjacency.get(&node) {
            for &target in targets {
                if unknown.insert(target) {
                    queue.push_back(target);
                }
            }
        }
    }
    let mut final_escape: Vec<FxHashMap<ValueId, EscapeState>> = Vec::with_capacity(function_count);
    for (fn_index, function_input) in input.functions.iter().enumerate() {
        let f = &function_input.function;
        let mut escape_map = FxHashMap::default();
        for (value, _) in f.values.iter() {
            let node = (fn_index, value);
            let metadata_escape = function_input.metadata.value_escape.get(&value).copied();
            let state =
                if escaping.contains(&node) || metadata_escape == Some(EscapeState::Escaping) {
                    EscapeState::Escaping
                } else if metadata_escape == Some(EscapeState::Unknown) || unknown.contains(&node) {
                    EscapeState::Unknown
                } else {
                    EscapeState::NonEscaping
                };
            escape_map.insert(value, state);
        }
        final_escape.push(escape_map);
    }

    for (site, call) in normalized_inputs.iter().enumerate() {
        let callee_params = &input.functions[call.callee].function.params;
        for (arg_index, _arg) in call.args.iter().enumerate() {
            let Some(override_state) = call.escapes_args.get(arg_index).and_then(|value| *value)
            else {
                continue;
            };
            let callee_param = callee_params[arg_index];
            let callee_escape = final_escape[call.callee]
                .get(&callee_param)
                .copied()
                .unwrap_or(EscapeState::Unknown);
            if escape_rank(override_state) < escape_rank(callee_escape) {
                return Err(PlanError::new(
                    Some(input.functions[call.callee].function.name.clone()),
                    format!(
                        "call site {site} argument {arg_index} escape override {override_state:?} weakens callee parameter escape {callee_escape:?}"
                    ),
                ));
            }
        }
    }

    // Effective constraints for each call site from the final summaries and overrides.
    let mut derived_calls = Vec::with_capacity(normalized_inputs.len());
    for (site, call) in normalized_inputs.iter().enumerate() {
        let callee_constraints = constraints[call.callee];
        let may_fail = call
            .may_fail
            .map_or(callee_constraints.may_fail, |override_state| {
                combine_state(callee_constraints.may_fail, override_state)
            });
        let may_suspend = call
            .may_suspend
            .map_or(callee_constraints.may_suspend, |override_state| {
                combine_state(callee_constraints.may_suspend, override_state)
            });
        let mut escapes = Vec::with_capacity(call.args.len());
        let mut escape_overrides = Vec::with_capacity(call.args.len());
        for (arg_index, _arg) in call.args.iter().enumerate() {
            let override_value = call.escapes_args.get(arg_index).and_then(|value| *value);
            let callee_param = input.functions[call.callee].function.params[arg_index];
            let state = override_value.unwrap_or_else(|| {
                final_escape[call.callee]
                    .get(&callee_param)
                    .copied()
                    .unwrap_or(EscapeState::Unknown)
            });
            escapes.push(state);
            escape_overrides.push(override_value);
        }
        derived_calls.push(DerivedCall {
            site: site as CallSiteId,
            caller: call.caller,
            callee: call.callee,
            input: call.clone(),
            may_fail,
            may_suspend,
            host_interaction: callee_constraints.host_interaction,
            escapes,
            escape_overrides,
        });
    }

    // Fixed point over use summaries: base uses plus call contributions and branch parameter
    // propagation. Counts are capped and merges are commutative, so the result does not depend
    // on the order of the call list.
    let mut uses: Vec<FxHashMap<ValueId, Uses>> = base_uses.clone();
    propagate_uses(&mut uses, &use_edges);
    propagate_observability(&mut uses, &observable_edges, &observable_seeds);
    loop {
        let mut next = base_uses.clone();
        for call in &derived_calls {
            let callee_params = &input.functions[call.callee].function.params;
            for (arg_index, arg) in call.input.args.iter().enumerate() {
                let callee_param = callee_params[arg_index];
                let callee_uses = uses[call.callee]
                    .get(&callee_param)
                    .cloned()
                    .unwrap_or_default();
                let body_uses_ownership = callee_uses.uses_ownership();
                let escape = call.escapes[arg_index];
                let safe_borrow = !body_uses_ownership
                    && call.may_fail.is_false()
                    && call.may_suspend.is_false()
                    && !call.host_interaction
                    && escape == EscapeState::NonEscaping
                    && constraints[call.callee].may_fail.is_false()
                    && constraints[call.callee].may_suspend.is_false()
                    && !constraints[call.callee].host_interaction;
                let mut contribution = Uses {
                    passed_to_call: 1,
                    call_mutates: body_uses_ownership,
                    call_escaping: escape == EscapeState::Escaping,
                    call_escape_unknown: escape == EscapeState::Unknown,
                    call_can_borrow: safe_borrow,
                    ..Uses::default()
                };
                if let Some(block) = call.input.block {
                    contribution.touch_block(block);
                }
                let dst = next[call.caller].entry(*arg).or_default();
                merge_uses(dst, &contribution);
            }
        }
        propagate_uses(&mut next, &use_edges);
        propagate_observability(&mut next, &observable_edges, &observable_seeds);
        if next == uses {
            break;
        }
        uses = next;
    }

    // A Share result can be elided to a non-owning Alias only when it can select the Borrowed
    // strategy: its read-only proof holds, it does not escape, and the function is safe. Any
    // other Share use keeps explicit reference counting and disqualifies Region reclamation of
    // the shared source; the flag propagates over the same storage/branch/call graph.
    let mut share_rc_seeds: Vec<ObservableNode> = Vec::new();
    for (fn_index, function_input) in input.functions.iter().enumerate() {
        let f = &function_input.function;
        let function_safe = constraints[fn_index].may_fail.is_false()
            && constraints[fn_index].may_suspend.is_false()
            && !constraints[fn_index].host_interaction;
        for (_, block) in f.blocks.iter() {
            for inst in &block.insts {
                if let InstOp::Share { value } = &inst.op
                    && let Some(result) = inst.result
                {
                    let result_uses = uses[fn_index].get(&result).cloned().unwrap_or_default();
                    let result_escape = final_escape[fn_index]
                        .get(&result)
                        .copied()
                        .unwrap_or(EscapeState::Unknown);
                    let result_obligations = obligations_by_fn[fn_index]
                        .get(&result)
                        .copied()
                        .unwrap_or_default();
                    let result_borrowable = function_safe
                        && result_obligations.is_pure_data()
                        && result_escape == EscapeState::NonEscaping
                        && result_uses.shares == 0
                        && result_uses.mutations == 0
                        && result_uses.drops == 0
                        && result_uses.stores == 0
                        && result_uses.returns == 0
                        && result_uses.failures == 0
                        && result_uses.defect_reads == 0
                        && !result_uses.call_mutates
                        && !result_uses.call_escaping
                        && !result_uses.call_escape_unknown
                        && !result_uses.ownership_observable
                        && result_uses.call_can_borrow;
                    if !result_borrowable {
                        share_rc_seeds.push((fn_index, *value));
                    }
                }
            }
        }
    }
    propagate_share_rc_required(&mut uses, &observable_edges, &share_rc_seeds);

    let mut proven_unique_by_fn = Vec::with_capacity(function_count);
    let mut ranges_by_fn = Vec::with_capacity(function_count);
    let mut sizes_by_fn = Vec::with_capacity(function_count);
    for (fn_index, use_map) in uses.iter().enumerate() {
        let f = &input.functions[fn_index].function;
        let share_counts: FxHashMap<ValueId, u32> = use_map
            .iter()
            .map(|(value, use_info)| (*value, use_info.shares))
            .collect();
        proven_unique_by_fn.push(super::proofs::compute_unique_proof(f, &share_counts));
        let (ranges, sizes) = super::proofs::infer_ranges_and_sizes(f);
        ranges_by_fn.push(ranges);
        sizes_by_fn.push(sizes);
    }
    let analyses = (0..function_count)
        .map(|fn_index| FunctionAnalysis {
            constraints: constraints[fn_index],
            obligations: obligations_by_fn[fn_index].clone(),
            uses: uses[fn_index].clone(),
            escape: final_escape[fn_index].clone(),
            proven_unique: proven_unique_by_fn[fn_index].clone(),
            ranges: ranges_by_fn[fn_index].clone(),
            sizes: sizes_by_fn[fn_index].clone(),
            defs: defs_by_fn[fn_index].clone(),
        })
        .collect();
    Ok(AnalysisResult {
        analyses,
        derived_calls,
    })
}

pub(super) fn value_constraints_for(
    input: &FunctionInput,
    analysis: &FunctionAnalysis,
    value: ValueId,
) -> ValueConstraints {
    let facts = &input.function.values[value].facts;
    let u = analysis.uses.get(&value).cloned().unwrap_or_default();
    let obligations = analysis
        .obligations
        .get(&value)
        .copied()
        .unwrap_or_default();
    let escape = analysis
        .escape
        .get(&value)
        .copied()
        .unwrap_or(EscapeState::Unknown);
    let fresh_allocation = analysis
        .defs
        .get(&value)
        .map(|def| {
            matches!(
                &def.op,
                InstOp::ArrayRepeat { .. }
                    | InstOp::ArrayFromList { .. }
                    | InstOp::StringAppend { .. }
                    | InstOp::ArraySetCopy { .. }
            )
        })
        .unwrap_or(false);
    let static_unique = facts.ownership == Some(Ownership::Unique);
    let proven_unique = analysis.proven_unique.get(&value).copied().unwrap_or(false);
    let range = analysis.ranges.get(&value).copied().flatten();
    let sizes = analysis.sizes.get(&value).cloned().unwrap_or_default();
    let read_only = u.mutations == 0
        && u.drops == 0
        && u.stores == 0
        && u.returns == 0
        && u.failures == 0
        && u.defect_reads == 0
        && !u.call_mutates
        && !u.call_escaping
        && !u.call_escape_unknown;
    let call_can_borrow = u.passed_to_call == 0 || u.call_can_borrow;
    ValueConstraints {
        obligations,
        escape,
        may_fail: analysis.constraints.may_fail,
        may_suspend: analysis.constraints.may_suspend,
        host_interaction: analysis.constraints.host_interaction,
        reads: u.reads,
        field_reads: u.field_reads,
        mutations: u.mutations,
        drops: u.drops,
        shares: u.shares,
        stores: u.stores,
        returns: u.returns,
        calls: u.passed_to_call,
        call_mutates: u.call_mutates,
        call_escaping: u.call_escaping,
        call_escape_unknown: u.call_escape_unknown,
        call_can_borrow,
        read_only,
        fresh_allocation,
        static_unique,
        proven_unique,
        ownership_observable: u.ownership_observable,
        share_rc_required: u.share_rc_required,
        stored_into_container: u.stores > 0,
        returned: u.returns > 0,
        range,
        sizes,
    }
}

fn natural_scalar_repr(ty: &Type) -> Option<Repr> {
    match ty {
        Type::Int | Type::Bool => Some(Repr::Scalar(Scalar::I32)),
        Type::Float => Some(Repr::Scalar(Scalar::F64)),
        _ => None,
    }
}

fn is_scalar_type(ty: &Type) -> bool {
    matches!(ty, Type::Int | Type::Bool | Type::Float)
}

fn type_contains_heap(ty: &Type) -> bool {
    match ty {
        Type::Array(_) | Type::String | Type::Sum(_) | Type::Error => true,
        Type::Record(fields) => fields.iter().any(type_contains_heap),
        Type::Int | Type::Bool | Type::Float => false,
    }
}

fn type_is_pure_inline_shell(ty: &Type) -> bool {
    match ty {
        Type::Int | Type::Bool | Type::Float => true,
        Type::Record(fields) => fields.iter().all(type_is_pure_inline_shell),
        Type::Sum(variants) => variants
            .iter()
            .all(|fields| fields.iter().all(type_is_pure_inline_shell)),
        Type::String | Type::Array(_) | Type::Error => false,
    }
}

fn natural_shape_repr(ty: &Type, obligations: Obligations) -> Repr {
    match ty {
        Type::Int | Type::Bool | Type::Float => {
            if obligations.is_pure_data() {
                natural_scalar_repr(ty).unwrap()
            } else {
                Repr::Ref
            }
        }
        Type::String | Type::Array(_) | Type::Sum(_) | Type::Error => Repr::Ref,
        Type::Record(_) => {
            if obligations.is_pure_data() {
                Repr::InlineAggregate
            } else {
                Repr::Ref
            }
        }
    }
}

type ArrayLayoutFacts = FxHashMap<Type, Option<ArrayElementLayout>>;

/// Collects an array element layout per array type from the source value facts. A type whose
/// values disagree on the layout fact has no unambiguous layout entry, so nested shapes of that
/// type keep their type-directed default.
fn collect_array_layout_facts(source: &Function) -> ArrayLayoutFacts {
    let mut layouts: ArrayLayoutFacts = FxHashMap::default();
    for (_, data) in source.values.iter() {
        let Type::Array(_) = &data.facts.ty else {
            continue;
        };
        match layouts.entry(data.facts.ty.clone()) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(data.facts.element_layout.clone());
            }
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                if *entry.get() != data.facts.element_layout {
                    entry.insert(None);
                }
            }
        }
    }
    layouts
}

fn build_shape(
    ty: &Type,
    rules: &[(Type, Obligations)],
    top_repr: Option<Repr>,
    top_release: Option<ShapeRelease>,
    array_layouts: &ArrayLayoutFacts,
) -> ShapePlan {
    let obligations = type_obligations(ty, rules);
    let repr = top_repr.unwrap_or_else(|| natural_shape_repr(ty, obligations));
    let non_pure_release = if obligations.requires_rc() {
        Some(ShapeRelease::ReferenceCounted)
    } else if obligations.has_boundary() {
        Some(ShapeRelease::Deopt)
    } else {
        None
    };
    match ty {
        Type::Int | Type::Bool | Type::Float => {
            let release = top_release
                .or(non_pure_release)
                .unwrap_or(ShapeRelease::NoDrop);
            ShapePlan::Scalar { repr, release }
        }
        Type::String => {
            let release = top_release
                .or(non_pure_release)
                .unwrap_or(ShapeRelease::ContainsRelease);
            ShapePlan::String { repr, release }
        }
        Type::Error => {
            let release = top_release
                .or(non_pure_release)
                .unwrap_or(ShapeRelease::Deopt);
            ShapePlan::Opaque { repr, release }
        }
        Type::Record(fields) => {
            let field_shapes: Vec<ShapePlan> = fields
                .iter()
                .map(|field| build_shape(field, rules, None, None, array_layouts))
                .collect();
            let child_release = field_shapes
                .iter()
                .any(|field| field.release() != ShapeRelease::NoDrop);
            let release = top_release.or(non_pure_release).unwrap_or({
                if child_release {
                    ShapeRelease::ContainsRelease
                } else {
                    ShapeRelease::NoDrop
                }
            });
            ShapePlan::Record {
                repr,
                fields: field_shapes,
                release,
            }
        }
        Type::Sum(variants) => {
            let variant_shapes: Vec<Vec<ShapePlan>> = variants
                .iter()
                .map(|fields| {
                    fields
                        .iter()
                        .map(|field| build_shape(field, rules, None, None, array_layouts))
                        .collect()
                })
                .collect();
            let child_release = variant_shapes.iter().any(|fields| {
                fields
                    .iter()
                    .any(|field| field.release() != ShapeRelease::NoDrop)
            });
            let release = top_release.or(non_pure_release).unwrap_or({
                if child_release {
                    ShapeRelease::ContainsRelease
                } else {
                    ShapeRelease::NoDrop
                }
            });
            ShapePlan::Sum {
                repr,
                variants: variant_shapes,
                release,
            }
        }
        Type::Array(elem) => {
            let elem_obligations = type_obligations(elem, rules);
            let elem_shape = build_shape(elem, rules, None, None, array_layouts);
            let default_layout = match &**elem {
                Type::Record(field_tys) if elem_obligations.is_pure_data() => {
                    let fields = match &elem_shape {
                        ShapePlan::Record { fields, .. } => {
                            fields.iter().map(ShapePlan::repr).collect()
                        }
                        _ => vec![Repr::Ref; field_tys.len()],
                    };
                    let layout = ArrayElementLayout::InlineAggregate { fields };
                    if array_layout_valid(elem, &layout) {
                        layout
                    } else {
                        ArrayElementLayout::Word
                    }
                }
                _ => ArrayElementLayout::Word,
            };
            let layout = array_layouts
                .get(ty)
                .and_then(|layout| layout.as_ref())
                .filter(|layout| array_layout_valid(elem, layout))
                .cloned()
                .unwrap_or(default_layout);
            let release = top_release
                .or(non_pure_release)
                .unwrap_or(ShapeRelease::ContainsRelease);
            ShapePlan::Array {
                repr,
                element: Box::new(elem_shape),
                layout,
                release,
            }
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum CandidateStrategy {
    Borrowed,
    Unique,
    RegionLoop(BlockId),
    RegionFunction,
}

impl CandidateStrategy {
    fn key(self) -> (u8, u8, u32) {
        match self {
            CandidateStrategy::Borrowed => (2, 3, 0),
            CandidateStrategy::Unique => (3, 3, 0),
            CandidateStrategy::RegionLoop(header) => (4, 0, u32::from(header.into_raw())),
            CandidateStrategy::RegionFunction => (4, 1, 0),
        }
    }
}

#[derive(Debug, Clone)]
struct Candidate {
    strategy: CandidateStrategy,
    cost: u32,
    rule: SmolStr,
    planned_repr: Repr,
}

fn inherited_regions(source: &Function) -> Vec<PlanRegion> {
    source
        .regions
        .iter()
        .map(|(id, region)| PlanRegion {
            id,
            name: region.name.clone(),
            kind: region.kind,
            scope_block: match region.kind {
                RegionKind::Function => Some(source.entry),
                _ => None,
            },
            parent: None,
            created_by_plan: false,
        })
        .collect()
}

fn unique_region_name(source: &Function, base: &str) -> SmolStr {
    let mut candidate = base.to_owned();
    let mut suffix = 1usize;
    while source
        .regions
        .iter()
        .any(|(_, region)| region.name == candidate)
    {
        candidate = format!("{base}_{suffix}");
        suffix += 1;
    }
    SmolStr::from(candidate)
}

fn ensure_region(
    source: &mut Function,
    regions: &mut Vec<PlanRegion>,
    kind: RegionKind,
    scope_block: Option<BlockId>,
    parent: Option<RegionId>,
    base_name: &str,
) -> RegionId {
    let name = unique_region_name(source, base_name);
    let id = source.add_region(name.clone(), kind);
    regions.push(PlanRegion {
        id,
        name,
        kind,
        scope_block,
        parent,
        created_by_plan: true,
    });
    id
}

fn ensure_function_region(source: &mut Function, regions: &mut Vec<PlanRegion>) -> RegionId {
    if let Some(existing) = regions.iter().find(|region| {
        region.kind == RegionKind::Function && region.scope_block == Some(source.entry)
    }) {
        return existing.id;
    }
    ensure_region(
        source,
        regions,
        RegionKind::Function,
        Some(source.entry),
        None,
        "plan_function_region",
    )
}

fn prune_unused_trailing_region(plan: &mut PlanFunction, region: RegionId) {
    let used_by_value = plan.values.iter().any(|value| {
        matches!(
            value.strategy,
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Region(used),
                ..
            } if used == region
        )
    });
    let used_by_param = plan
        .params
        .iter()
        .any(|decision| decision.convention == Convention::Region(region));
    if used_by_value || used_by_param {
        return;
    }
    let Some(last_region) = plan.regions.last() else {
        return;
    };
    if last_region.id != region || !last_region.created_by_plan {
        return;
    }
    if u32::from(region.into_raw()) as usize + 1 != plan.source.regions.len() {
        return;
    }
    let keep = plan.source.regions.len() - 1;
    let mut rebuilt = la_arena::Arena::new();
    for (_, source_region) in plan.source.regions.iter().take(keep) {
        rebuilt.alloc(source_region.clone());
    }
    plan.source.regions = rebuilt;
    plan.regions.pop();
}

fn ensure_loop_region(
    source: &mut Function,
    regions: &mut Vec<PlanRegion>,
    header: BlockId,
) -> RegionId {
    if let Some(existing) = regions.iter().find(|region| {
        region.kind == RegionKind::LoopIteration && region.scope_block == Some(header)
    }) {
        return existing.id;
    }
    ensure_region(
        source,
        regions,
        RegionKind::LoopIteration,
        Some(header),
        None,
        "plan_loop_region",
    )
}

fn loop_scope_for(
    cfg: &Cfg,
    uses: &Uses,
    constraints: &ValueConstraints,
    def_block: Option<BlockId>,
) -> Option<BlockId> {
    if !constraints.fresh_allocation
        || constraints.stored_into_container
        || constraints.returned
        || constraints.calls > 0
        || constraints.escape != EscapeState::NonEscaping
    {
        return None;
    }
    let def_block = def_block?;
    let loop_info = cfg.innermost_loop_of(def_block)?;
    if def_block == loop_info.header {
        return None;
    }
    if !loop_info.contains(def_block) {
        return None;
    }
    for block in uses.use_blocks.iter().copied() {
        if !loop_info.contains(block) {
            return None;
        }
    }
    for (source, target) in &uses.branch_arg_targets {
        if !loop_info.contains(*source) {
            return None;
        }
        if *target == loop_info.header || !loop_info.contains(*target) {
            return None;
        }
    }
    Some(loop_info.header)
}

/// Replaces the value's top-level shape array element layout with its source layout fact when one
/// is present. A same-representation strategy emits no conversion, and a representation-changing
/// conversion must preserve the source layout, so the planned shape can never choose a different
/// array layout than the value's own input fact carries. Nested array shapes use the common source
/// layout fact of their array type when unambiguous (see `collect_array_layout_facts`).
fn preserve_input_array_layout(mut shape: ShapePlan, input_facts: &Facts) -> ShapePlan {
    if let (ShapePlan::Array { layout, .. }, Some(input_layout)) =
        (&mut shape, input_facts.element_layout.as_ref())
    {
        *layout = input_layout.clone();
    }
    shape
}

fn build_decision_shape(
    ty: &Type,
    rules: &[(Type, Obligations)],
    top_repr: Option<Repr>,
    top_release: Option<ShapeRelease>,
    input_facts: &Facts,
    array_layouts: &ArrayLayoutFacts,
) -> ShapePlan {
    preserve_input_array_layout(
        build_shape(ty, rules, top_repr, top_release, array_layouts),
        input_facts,
    )
}

fn planned_repr_for_strategy(
    ty: &Type,
    strategy: &StrategyPlan,
    source_repr: Option<Repr>,
) -> Repr {
    match strategy {
        StrategyPlan::Deopt { .. } => {
            source_repr.unwrap_or_else(|| natural_shape_repr(ty, Obligations::pure_data()))
        }
        StrategyPlan::RcFallback { .. } => match source_repr {
            Some(repr @ (Repr::Ref | Repr::Box | Repr::Region)) => repr,
            _ => match ty {
                Type::Int | Type::Bool | Type::Float => Repr::Box,
                _ => Repr::Ref,
            },
        },
        StrategyPlan::Selected { strategy, .. } => match strategy {
            MemoryStrategy::Stack => natural_scalar_repr(ty).unwrap_or(Repr::Ref),
            MemoryStrategy::Inline => match ty {
                Type::Record(_) => Repr::InlineAggregate,
                Type::Sum(_) => source_repr.unwrap_or(Repr::Ref),
                _ => natural_shape_repr(ty, Obligations::pure_data()),
            },
            MemoryStrategy::Borrowed | MemoryStrategy::Unique => match ty {
                Type::Int | Type::Bool | Type::Float => {
                    natural_scalar_repr(ty).unwrap_or(Repr::Ref)
                }
                _ => Repr::Ref,
            },
            MemoryStrategy::Region(_) => Repr::Region,
            MemoryStrategy::StaticOwned => match ty {
                Type::Int | Type::Bool | Type::Float => {
                    natural_scalar_repr(ty).unwrap_or(Repr::Ref)
                }
                Type::Record(_) => Repr::InlineAggregate,
                _ => Repr::Ref,
            },
            MemoryStrategy::ReferenceCounted => Repr::Ref,
        },
    }
}

/// Checks that a representation change can be materialised as a `ReprConvert` with the planned
/// facts while preserving every fact a conversion must preserve. `introduces_region` marks a
/// planned scoped region introduced on the conversion result.
fn repr_conversion_feasible(
    input_facts: &Facts,
    planned_repr: Repr,
    planned_ownership: Option<Ownership>,
    planned_layout: Option<&ArrayElementLayout>,
    introduces_region: bool,
    fresh_allocation: bool,
) -> bool {
    // A same-representation plan emits no conversion, so the materialised value keeps its input
    // facts. It may not introduce a scoped region fact and may not change the array element
    // layout fact; ownership proofs such as Borrowed or derived Unique remain plan records.
    if planned_repr == input_facts.repr {
        return !introduces_region && planned_layout == input_facts.element_layout.as_ref();
    }
    if conversion_kind(input_facts.repr, planned_repr).is_none() {
        return false;
    }
    if planned_ownership != input_facts.ownership
        || planned_layout != input_facts.element_layout.as_ref()
    {
        return false;
    }
    if (introduces_region || input_facts.region.is_some())
        && planned_ownership != Some(Ownership::Unique)
    {
        return false;
    }
    if introduces_region
        && (input_facts.region.is_some()
            || input_facts.ownership != Some(Ownership::Unique)
            || !fresh_allocation)
    {
        return false;
    }
    true
}

fn planned_conversion_feasible(
    input_facts: &Facts,
    planned_facts: &Facts,
    fresh_allocation: bool,
) -> bool {
    if let (Some(old), Some(new)) = (input_facts.region, planned_facts.region)
        && old != new
    {
        return false;
    }
    let introduces_region = input_facts.region.is_none() && planned_facts.region.is_some();
    repr_conversion_feasible(
        input_facts,
        planned_facts.repr,
        planned_facts.ownership,
        planned_facts.element_layout.as_ref(),
        introduces_region,
        fresh_allocation,
    )
}

fn rc_cost(constraints: &ValueConstraints, model: &CostModel) -> u32 {
    model.rc_value
        + constraints.shares * model.rc_dup
        + constraints.drops * model.rc_drop
        + constraints.stores * model.rc_drop
}

fn cost_for_shape(shape: &ShapePlan) -> u32 {
    shape.leaf_count()
}

fn function_has_exit_in_loop(cfg: &Cfg, f: &Function) -> bool {
    f.blocks.iter().any(|(bid, block)| {
        matches!(
            block.term,
            Some(
                Terminator::Return { .. }
                    | Terminator::Fail { .. }
                    | Terminator::Defect(_)
                    | Terminator::Unreachable
            )
        ) && cfg
            .loops
            .iter()
            .any(|loop_info| loop_info.body.contains(&bid))
    })
}

#[allow(clippy::too_many_arguments)]
fn decide_strategy(
    ty: &Type,
    input_facts: &Facts,
    constraints: &ValueConstraints,
    function_constraints: &FunctionConstraints,
    metadata: &FunctionMetadata,
    def_block: Option<BlockId>,
    is_instruction_result: bool,
    uses: &Uses,
    cfg: &Cfg,
    source: &mut Function,
    regions: &mut Vec<PlanRegion>,
    model: &CostModel,
    array_layouts: &ArrayLayoutFacts,
) -> (StrategyPlan, ShapePlan, SmolStr) {
    let obligations = constraints.obligations;
    if obligations.unknown {
        let reason = FallbackReason::new(
            FallbackCode::UnknownConstraint,
            "release or boundary obligation is unknown",
        );
        let strategy = StrategyPlan::Deopt {
            reason: reason.clone(),
        };
        let shape = build_decision_shape(
            ty,
            &metadata.type_obligations,
            Some(input_facts.repr),
            Some(ShapeRelease::Deopt),
            input_facts,
            array_layouts,
        );
        return (strategy, shape, SmolStr::from("unknown-obligation-deopt"));
    }
    if obligations.host_boundary {
        let reason = FallbackReason::new(
            FallbackCode::HostBoundary,
            "value crosses or owns a host boundary",
        );
        let strategy = StrategyPlan::Deopt {
            reason: reason.clone(),
        };
        let shape = build_decision_shape(
            ty,
            &metadata.type_obligations,
            Some(input_facts.repr),
            Some(ShapeRelease::Deopt),
            input_facts,
            array_layouts,
        );
        return (strategy, shape, SmolStr::from("host-boundary-deopt"));
    }
    if obligations.untracked {
        let reason = FallbackReason::new(
            FallbackCode::UntrackedRepresentation,
            "value has an untracked representation",
        );
        let strategy = StrategyPlan::Deopt { reason };
        let shape = build_decision_shape(
            ty,
            &metadata.type_obligations,
            Some(input_facts.repr),
            Some(ShapeRelease::Deopt),
            input_facts,
            array_layouts,
        );
        return (strategy, shape, SmolStr::from("untracked-deopt"));
    }
    if obligations.finalizer || obligations.with_release {
        let code = if obligations.finalizer {
            FallbackCode::FinalizerObligation
        } else {
            FallbackCode::WithReleaseObligation
        };
        let detail = if obligations.finalizer {
            "value carries a finalizer whose release order is observable"
        } else {
            "value carries a with release obligation whose order is observable"
        };
        let reason = FallbackReason::new(code, detail);
        let planned_repr = planned_repr_for_strategy(
            ty,
            &StrategyPlan::RcFallback {
                reason: reason.clone(),
                cost: 0,
            },
            Some(input_facts.repr),
        );
        let shape = build_decision_shape(
            ty,
            &metadata.type_obligations,
            Some(planned_repr),
            Some(ShapeRelease::ReferenceCounted),
            input_facts,
            array_layouts,
        );
        let strategy = StrategyPlan::RcFallback {
            reason,
            cost: model.rc_value + cost_for_shape(&shape),
        };
        return (
            strategy,
            shape,
            SmolStr::from("release-obligation-rc-fallback"),
        );
    }

    // Pure scalar and pure inline aggregate values do not need ownership operations. An
    // explicit unknown escape state still forces a fallback consistent with metadata handling.
    if type_is_pure_inline_shell(ty) && obligations.is_pure_data() {
        if constraints.escape == EscapeState::Unknown {
            let reason = FallbackReason::new(
                FallbackCode::EscapeUnknown,
                "pure inline value escape constraint is unknown",
            );
            let strategy = StrategyPlan::Deopt {
                reason: reason.clone(),
            };
            let shape = build_decision_shape(
                ty,
                &metadata.type_obligations,
                Some(input_facts.repr),
                Some(ShapeRelease::Deopt),
                input_facts,
                array_layouts,
            );
            return (
                strategy,
                shape,
                SmolStr::from("pure-inline-unknown-escape-deopt"),
            );
        }
        if is_scalar_type(ty) {
            let planned_repr = natural_scalar_repr(ty).unwrap();
            let shape = build_decision_shape(
                ty,
                &metadata.type_obligations,
                Some(planned_repr),
                Some(ShapeRelease::NoDrop),
                input_facts,
                array_layouts,
            );
            let strategy = StrategyPlan::Selected {
                strategy: MemoryStrategy::Stack,
                cost: model.stack_value,
                rule: SmolStr::from("pure-scalar-stack"),
            };
            return (strategy, shape, SmolStr::from("pure-scalar-stack"));
        }
        // Pure Record/Sum shell. Record aggregates are inline; a sum keeps a compatible reference
        // representation while carrying its fields as inline values in the shape plan.
        let planned_repr = if matches!(ty, Type::Record(_)) {
            Repr::InlineAggregate
        } else {
            input_facts.repr
        };
        if matches!(planned_repr, Repr::Ref | Repr::Box) && matches!(ty, Type::Sum(_)) {
            // keep the source reference representation for a sum
        }
        let shape = build_decision_shape(
            ty,
            &metadata.type_obligations,
            Some(planned_repr),
            Some(ShapeRelease::NoDrop),
            input_facts,
            array_layouts,
        );
        let strategy = StrategyPlan::Selected {
            strategy: if matches!(ty, Type::Record(_)) || matches!(ty, Type::Sum(_)) {
                MemoryStrategy::Inline
            } else {
                MemoryStrategy::Stack
            },
            cost: model.inline_field * shape.leaf_count().max(1),
            rule: SmolStr::from("pure-inline-aggregate"),
        };
        return (strategy, shape, SmolStr::from("pure-inline-aggregate"));
    }

    // Ownership strategies for heap-carrying pure data are only selected when the function
    // constraints are known safe.
    let constraints_safe = function_constraints.may_fail.is_false()
        && function_constraints.may_suspend.is_false()
        && !function_constraints.host_interaction;
    if !constraints_safe {
        let mut unknown_reason: Option<FallbackReason> = None;
        let mut known_reason: Option<FallbackReason> = None;
        if function_constraints.may_fail.is_unknown() {
            unknown_reason = Some(FallbackReason::new(
                FallbackCode::UnknownConstraint,
                "function failure constraint is unknown",
            ));
        } else if function_constraints.may_fail.is_true() {
            known_reason = Some(FallbackReason::new(
                FallbackCode::MayFail,
                "value is live in a function that may fail",
            ));
        }
        if unknown_reason.is_none() && function_constraints.may_suspend.is_unknown() {
            unknown_reason = Some(FallbackReason::new(
                FallbackCode::UnknownConstraint,
                "function suspension constraint is unknown",
            ));
        } else if unknown_reason.is_none()
            && known_reason.is_none()
            && function_constraints.may_suspend.is_true()
        {
            known_reason = Some(FallbackReason::new(
                FallbackCode::MaySuspend,
                "value is live across a possible suspension point",
            ));
        }
        if unknown_reason.is_none()
            && known_reason.is_none()
            && function_constraints.host_interaction
        {
            known_reason = Some(FallbackReason::new(
                FallbackCode::HostInteraction,
                "value is live across a host interaction",
            ));
        }
        let strategy = if let Some(reason) = unknown_reason {
            StrategyPlan::Deopt { reason }
        } else {
            let reason = known_reason.unwrap_or_else(|| {
                FallbackReason::new(FallbackCode::UnknownConstraint, "constraint not proved")
            });
            StrategyPlan::RcFallback {
                reason: reason.clone(),
                cost: model.rc_value,
            }
        };
        let top_release = if strategy.is_deopt() {
            ShapeRelease::Deopt
        } else {
            ShapeRelease::ReferenceCounted
        };
        let shape = build_decision_shape(
            ty,
            &metadata.type_obligations,
            Some(planned_repr_for_strategy(
                ty,
                &strategy,
                Some(input_facts.repr),
            )),
            Some(top_release),
            input_facts,
            array_layouts,
        );
        return if strategy.is_deopt() {
            (strategy, shape, SmolStr::from("unsafe-constraint-deopt"))
        } else {
            (
                strategy,
                shape,
                SmolStr::from("unsafe-constraint-rc-fallback"),
            )
        };
    }

    // Pure heap-carrying values: evaluate all safe candidates and select by cost.
    let metadata_rules = &metadata.type_obligations;
    let mut candidates: Vec<Candidate> = Vec::new();
    let heap_shape_base = build_decision_shape(
        ty,
        metadata_rules,
        Some(natural_shape_repr(ty, obligations)),
        None,
        input_facts,
        array_layouts,
    );
    let leaf_cost = cost_for_shape(&heap_shape_base).max(1);

    let is_record_shell = matches!(ty, Type::Record(_)) && type_contains_heap(ty);
    if is_record_shell {
        // A record shell with nested heap fields stays inline only when it does not escape and
        // its nested release is shape-managed.
        if constraints.escape == EscapeState::NonEscaping
            && !constraints.stored_into_container
            && !constraints.returned
            && input_facts.repr == Repr::InlineAggregate
        {
            let planned_repr = Repr::InlineAggregate;
            let shape = build_decision_shape(
                ty,
                metadata_rules,
                Some(planned_repr),
                Some(ShapeRelease::ContainsRelease),
                input_facts,
                array_layouts,
            );
            let strategy = StrategyPlan::Selected {
                strategy: MemoryStrategy::Inline,
                cost: model.inline_field * shape.leaf_count().max(1),
                rule: SmolStr::from("pure-record-inline-container"),
            };
            return (
                strategy,
                shape,
                SmolStr::from("pure-record-inline-container"),
            );
        }
        let reason = if constraints.escape == EscapeState::Unknown {
            FallbackReason::new(
                FallbackCode::EscapeUnknown,
                "record escape constraint is unknown",
            )
        } else if constraints.obligations.has_boundary() {
            FallbackReason::new(
                FallbackCode::UnknownConstraint,
                "record boundary constraint",
            )
        } else {
            FallbackReason::new(
                FallbackCode::ProofUnavailable,
                "record with nested heap values escapes its inline proof scope",
            )
        };
        let strategy = StrategyPlan::Deopt {
            reason: reason.clone(),
        };
        let shape = build_decision_shape(
            ty,
            metadata_rules,
            Some(input_facts.repr),
            Some(ShapeRelease::Deopt),
            input_facts,
            array_layouts,
        );
        return (strategy, shape, SmolStr::from("record-heap-deopt"));
    }

    let borrowable_type = matches!(ty, Type::Array(_) | Type::String);
    if borrowable_type
        && constraints.read_only
        && constraints.escape == EscapeState::NonEscaping
        && !constraints.stored_into_container
        && !constraints.returned
        && !constraints.fresh_allocation
        && (!constraints.static_unique || !is_instruction_result)
        && constraints.call_can_borrow
    {
        candidates.push(Candidate {
            strategy: CandidateStrategy::Borrowed,
            cost: model.borrow_value,
            rule: SmolStr::from("pure-data-read-only-borrow"),
            planned_repr: Repr::Ref,
        });
    }

    let unique_shape_release = if matches!(ty, Type::Array(_) | Type::String) {
        ShapeRelease::UniqueRelease
    } else {
        ShapeRelease::ContainsRelease
    };
    let escape_allows_unique = constraints.escape == EscapeState::NonEscaping
        || (constraints.escape == EscapeState::Escaping
            && !constraints.call_escaping
            && !constraints.call_escape_unknown
            && (constraints.returned || constraints.mutations > 0));
    if constraints.proven_unique
        && constraints.shares == 0
        && !constraints.stored_into_container
        && escape_allows_unique
    {
        let planned_repr = planned_repr_for_strategy(
            ty,
            &StrategyPlan::Selected {
                strategy: MemoryStrategy::Unique,
                cost: 0,
                rule: SmolStr::from("unique"),
            },
            Some(input_facts.repr),
        );
        let cost = model.unique_value
            + if constraints.drops > 0 {
                model.release_point
            } else {
                0
            }
            + leaf_cost.saturating_sub(1).min(2);
        candidates.push(Candidate {
            strategy: CandidateStrategy::Unique,
            cost,
            rule: SmolStr::from(if constraints.static_unique {
                "static-unique-ownership"
            } else {
                "derived-unique-flow"
            }),
            planned_repr,
        });
    }

    if constraints.fresh_allocation
        && constraints.escape == EscapeState::NonEscaping
        && !constraints.returned
        && !constraints.call_mutates
        && constraints.call_can_borrow
        && !constraints.ownership_observable
        && !constraints.share_rc_required
        && !constraints.stored_into_container
        && matches!(ty, Type::Array(_) | Type::String)
    {
        if let Some(header) = loop_scope_for(cfg, uses, constraints, def_block) {
            candidates.push(Candidate {
                strategy: CandidateStrategy::RegionLoop(header),
                cost: model.region_alloc + model.region_loop_reset,
                rule: SmolStr::from("non-escaping-loop-iteration-region"),
                planned_repr: Repr::Region,
            });
        }
        if (constraints.calls == 0 || constraints.call_can_borrow)
            && !function_has_exit_in_loop(cfg, source)
        {
            candidates.push(Candidate {
                strategy: CandidateStrategy::RegionFunction,
                cost: model.region_alloc + model.region_function_reset,
                rule: SmolStr::from("non-escaping-function-region"),
                planned_repr: Repr::Region,
            });
        }
    }

    candidates.sort_by_key(|a| (a.cost, a.strategy.key()));
    while !candidates.is_empty() {
        let chosen = candidates.remove(0);
        let chosen_strategy = chosen.strategy;
        let introduces_region = matches!(
            chosen_strategy,
            CandidateStrategy::RegionLoop(_) | CandidateStrategy::RegionFunction
        );
        let planned_ownership = match chosen_strategy {
            CandidateStrategy::Borrowed => Some(Ownership::Borrowed),
            CandidateStrategy::Unique => Some(Ownership::Unique),
            CandidateStrategy::RegionLoop(_) | CandidateStrategy::RegionFunction => {
                input_facts.ownership
            }
        };
        let top_release = match chosen_strategy {
            CandidateStrategy::Borrowed => ShapeRelease::NoDrop,
            CandidateStrategy::Unique => unique_shape_release,
            CandidateStrategy::RegionLoop(_) | CandidateStrategy::RegionFunction => {
                ShapeRelease::RegionBulk
            }
        };
        if introduces_region
            && (input_facts.region.is_some()
                || input_facts.ownership != Some(Ownership::Unique)
                || !constraints.fresh_allocation)
        {
            continue;
        }
        let shape = build_decision_shape(
            ty,
            metadata_rules,
            Some(chosen.planned_repr),
            Some(top_release),
            input_facts,
            array_layouts,
        );
        if !repr_conversion_feasible(
            input_facts,
            chosen.planned_repr,
            planned_ownership,
            shape.array_layout().as_ref(),
            introduces_region,
            constraints.fresh_allocation,
        ) {
            continue;
        }
        let memory_strategy = match chosen_strategy {
            CandidateStrategy::Borrowed => MemoryStrategy::Borrowed,
            CandidateStrategy::Unique => MemoryStrategy::Unique,
            CandidateStrategy::RegionLoop(header) => {
                MemoryStrategy::Region(ensure_loop_region(source, regions, header))
            }
            CandidateStrategy::RegionFunction => {
                MemoryStrategy::Region(ensure_function_region(source, regions))
            }
        };
        let cost = chosen.cost + shape.leaf_count().saturating_sub(1).min(2);
        let strategy = StrategyPlan::Selected {
            strategy: memory_strategy,
            cost,
            rule: chosen.rule.clone(),
        };
        return (strategy, shape, chosen.rule);
    }

    // No safe non-RC strategy: keep explicit RC or deopt with a stated reason.
    let reason = if constraints.escape == EscapeState::Unknown {
        FallbackReason::new(FallbackCode::EscapeUnknown, "escape constraint is unknown")
    } else if constraints.escape == EscapeState::Escaping {
        if constraints.proven_unique {
            FallbackReason::new(
                FallbackCode::NotUnique,
                "unique ownership conflicts with shared or stored uses",
            )
        } else if input_facts.ownership.is_none() {
            FallbackReason::new(
                FallbackCode::OwnershipUnknown,
                "escaping value has no ownership fact",
            )
        } else {
            FallbackReason::new(
                FallbackCode::SharedAliasing,
                "escaping or shared value cannot use a unique or borrowed strategy",
            )
        }
    } else if input_facts.ownership.is_none() {
        FallbackReason::new(
            FallbackCode::OwnershipUnknown,
            "value has no ownership or allocation proof",
        )
    } else if constraints.shares > 0 {
        FallbackReason::new(
            FallbackCode::SharedAliasing,
            "value is shared through an explicit Share operation",
        )
    } else {
        FallbackReason::new(
            FallbackCode::ProofUnavailable,
            "no non-RC memory strategy is proved safe",
        )
    };
    let use_rc = !input_facts.ownership.is_none()
        && constraints.escape != EscapeState::Unknown
        && constraints.obligations.is_pure_data();
    if use_rc {
        let strategy = StrategyPlan::RcFallback {
            reason: reason.clone(),
            cost: rc_cost(constraints, model) + leaf_cost,
        };
        let shape = build_decision_shape(
            ty,
            metadata_rules,
            Some(planned_repr_for_strategy(
                ty,
                &strategy,
                Some(input_facts.repr),
            )),
            Some(ShapeRelease::ReferenceCounted),
            input_facts,
            array_layouts,
        );
        (strategy, shape, SmolStr::from("pure-data-rc-fallback"))
    } else {
        let strategy = StrategyPlan::Deopt { reason };
        let shape = build_decision_shape(
            ty,
            metadata_rules,
            Some(input_facts.repr),
            Some(ShapeRelease::Deopt),
            input_facts,
            array_layouts,
        );
        (strategy, shape, SmolStr::from("pure-data-deopt"))
    }
}

fn decide_aggregate(
    ty: &Type,
    constraints: &ValueConstraints,
    def: Option<&PendingDef>,
    model: &CostModel,
) -> AggregatePlan {
    let fallback_default = FallbackPlan::deopt(FallbackReason::new(
        FallbackCode::ProofUnavailable,
        "aggregate decision proof does not hold; keep the original operations",
    ));
    if !constraints.obligations.is_pure_data() {
        return AggregatePlan {
            usage: AggregateUsage::Deopt {
                reason: FallbackReason::new(
                    FallbackCode::ReleaseRequired,
                    "aggregate carries a release obligation",
                ),
            },
            proof: SmolStr::from("release-obligated aggregate is not destructured or reused"),
            cost: model.aggregate_deopt_cost(),
            fallback: fallback_default,
        };
    }
    let aggregate = matches!(ty, Type::Record(_) | Type::Sum(_) | Type::Array(_));
    if !aggregate {
        return AggregatePlan {
            usage: AggregateUsage::KeepValue,
            proof: SmolStr::from("scalar value"),
            cost: 0,
            fallback: fallback_default,
        };
    }
    if constraints.escape == EscapeState::Unknown {
        return AggregatePlan {
            usage: AggregateUsage::Deopt {
                reason: FallbackReason::new(
                    FallbackCode::EscapeUnknown,
                    "aggregate escape constraint is unknown",
                ),
            },
            proof: SmolStr::from("aggregate deopt on unknown escape"),
            cost: model.aggregate_deopt_cost(),
            fallback: fallback_default,
        };
    }
    let fresh_constructed = def
        .map(|definition| {
            matches!(
                definition.op,
                InstOp::RecordNew { .. }
                    | InstOp::EnumNew { .. }
                    | InstOp::ArrayRepeat { .. }
                    | InstOp::ArrayFromList { .. }
                    | InstOp::ArraySetUnique { .. }
                    | InstOp::ArraySetCopy { .. }
            )
        })
        .unwrap_or(false);
    if constraints.proven_unique
        && constraints.mutations > 0
        && constraints.shares == 0
        && constraints.escape == EscapeState::NonEscaping
        && !constraints.stored_into_container
        && fresh_constructed
    {
        return AggregatePlan {
            usage: AggregateUsage::ReuseInPlace {
                reason: SmolStr::from(
                    "unique aggregate is mutated in place without an escaping alias",
                ),
            },
            proof: SmolStr::from("static-unique-non-escaping-mutation"),
            cost: model.aggregate_reuse,
            fallback: fallback_default,
        };
    }
    if matches!(ty, Type::Record(_) | Type::Sum(_))
        && constraints.escape == EscapeState::NonEscaping
        && constraints.mutations == 0
        && constraints.drops == 0
        && constraints.shares == 0
        && constraints.stores == 0
        && constraints.returns == 0
        && constraints.field_reads > 0
        && !type_contains_heap(ty)
    {
        return AggregatePlan {
            usage: AggregateUsage::Destructure {
                reason: SmolStr::from(
                    "non-escaping pure-data aggregate is consumed only by field reads",
                ),
            },
            proof: SmolStr::from("non-escaping-field-only-record-or-sum"),
            cost: model.aggregate_destructure,
            fallback: fallback_default,
        };
    }
    AggregatePlan {
        usage: AggregateUsage::KeepValue,
        proof: SmolStr::from("aggregate kept as a value"),
        cost: 0,
        fallback: fallback_default,
    }
}

impl CostModel {
    fn aggregate_deopt_cost(&self) -> u32 {
        self.aggregate_destructure + self.aggregate_reuse
    }
}

fn build_transitions(
    old: &Facts,
    new: &Facts,
    rule: &str,
    value: ValueId,
) -> Vec<PlanFactTransition> {
    let mut transitions = Vec::new();
    for kind in FactKind::ALL {
        let old_fact = old.fact(kind);
        let new_fact = new.fact(kind);
        match (old_fact, new_fact) {
            (Some(of), Some(nf)) if of == nf => transitions.push(PlanFactTransition {
                kind,
                action: PlanFactAction::Keep,
            }),
            (Some(_), Some(nf)) => transitions.push(PlanFactTransition {
                kind,
                action: PlanFactAction::Derive {
                    fact: nf,
                    proof: SmolStr::from(format!("plan:{rule}:{kind}")),
                    sources: vec![value],
                },
            }),
            (Some(_), None) => transitions.push(PlanFactTransition {
                kind,
                action: PlanFactAction::Kill {
                    reason: SmolStr::from(format!("plan:{rule}:{kind} no longer applies")),
                },
            }),
            (None, Some(nf)) => transitions.push(PlanFactTransition {
                kind,
                action: PlanFactAction::Derive {
                    fact: nf,
                    proof: SmolStr::from(format!("plan:{rule}:{kind}")),
                    sources: vec![value],
                },
            }),
            (None, None) => {}
        }
    }
    transitions
}

fn planned_facts_for(
    input_facts: &Facts,
    ty: &Type,
    strategy: &StrategyPlan,
    shape: &ShapePlan,
) -> Facts {
    let mut planned = input_facts.clone();
    match strategy {
        StrategyPlan::Deopt { .. } => planned,
        StrategyPlan::RcFallback { .. } => {
            planned.repr = shape.repr();
            if matches!(ty, Type::Array(_)) {
                planned.element_layout = shape.array_layout();
            }
            planned
        }
        StrategyPlan::Selected { strategy, .. } => {
            planned.repr = shape.repr();
            if matches!(ty, Type::Array(_)) {
                planned.element_layout = shape.array_layout();
            }
            match strategy {
                MemoryStrategy::Borrowed => planned.ownership = Some(Ownership::Borrowed),
                MemoryStrategy::Unique => planned.ownership = Some(Ownership::Unique),
                MemoryStrategy::Region(region) => {
                    planned.region = Some(*region);
                }
                MemoryStrategy::Stack
                | MemoryStrategy::Inline
                | MemoryStrategy::StaticOwned
                | MemoryStrategy::ReferenceCounted => {}
            }
            planned
        }
    }
}

fn strategy_fallback(
    strategy: &StrategyPlan,
    guard: Option<&PlanGuard>,
    release_sites: Vec<ReleasePointId>,
) -> FallbackPlan {
    let base = match strategy {
        StrategyPlan::RcFallback { reason, .. } => FallbackPlan::rc(reason.clone(), release_sites),
        StrategyPlan::Deopt { reason } => FallbackPlan::deopt(reason.clone()),
        StrategyPlan::Selected { strategy, .. } => {
            let (code, detail) = match strategy {
                MemoryStrategy::Borrowed => (
                    FallbackCode::Escaping,
                    "if the read-only borrow proof does not hold, keep the original IR",
                ),
                MemoryStrategy::Unique => (
                    FallbackCode::NotUnique,
                    "if uniqueness proof does not hold, keep the original IR",
                ),
                MemoryStrategy::Region(_) => (
                    FallbackCode::RegionLifetime,
                    "if the region lifetime proof does not hold, keep the original IR",
                ),
                MemoryStrategy::Stack | MemoryStrategy::Inline => (
                    FallbackCode::ShapeNotInline,
                    "if the inline value shape proof does not hold, keep the original IR",
                ),
                MemoryStrategy::StaticOwned => (
                    FallbackCode::ProofUnavailable,
                    "if the static ownership proof does not hold, keep the original IR",
                ),
                MemoryStrategy::ReferenceCounted => (
                    FallbackCode::ReleaseRequired,
                    "if the release proof does not hold, keep reference counting",
                ),
            };
            FallbackPlan::deopt(FallbackReason::new(code, detail))
        }
    };
    if let Some(guard) = guard {
        FallbackPlan::guarded(
            guard.cond,
            guard.fail,
            base,
            "guard fail branch is the explicit fallback path",
        )
    } else {
        base
    }
}

fn detect_guard_purpose(cond: ValueId, defs: &FxHashMap<ValueId, PendingDef>) -> GuardPurpose {
    let mut stack = vec![cond];
    let mut seen = FxHashSet::default();
    let mut ownership = false;
    let mut bounds = false;
    while let Some(value) = stack.pop() {
        if !seen.insert(value) {
            continue;
        }
        if let Some(def) = defs.get(&value) {
            match &def.op {
                InstOp::OwnershipUnique { .. } => ownership = true,
                InstOp::ArrayLen { .. } => bounds = true,
                InstOp::Binary { lhs, rhs, .. } => {
                    stack.push(*lhs);
                    stack.push(*rhs);
                }
                InstOp::Unary { operand, .. } => stack.push(*operand),
                _ => {}
            }
        }
    }
    if ownership {
        GuardPurpose::Ownership
    } else if bounds {
        GuardPurpose::Bounds
    } else {
        GuardPurpose::Other
    }
}

fn type_has_managed_heap_static(ty: &Type) -> bool {
    match ty {
        Type::Array(_) => true,
        Type::Record(fields) => fields.iter().any(type_has_managed_heap_static),
        Type::Sum(variants) => variants
            .iter()
            .any(|fields| fields.iter().any(type_has_managed_heap_static)),
        Type::Int | Type::Bool | Type::Float | Type::String | Type::Error => false,
    }
}

fn plan_function_core(
    index: usize,
    input: &FunctionInput,
    analysis: &FunctionAnalysis,
    model: &CostModel,
    allow_static: bool,
) -> Result<PlanFunction, PlanError> {
    let source_input = &input.function;
    let cfg = Cfg::new(source_input);
    let mut source = source_input.clone();
    let mut regions = inherited_regions(&source);
    let static_analysis = if allow_static {
        super::ownership::plan_static_ownership(source_input, &input.metadata, analysis)
    } else {
        None
    };
    let defs = &analysis.defs;
    let array_layouts = collect_array_layout_facts(source_input);
    let mut pending_by_value: Vec<Option<PendingValue>> = vec![None; source_input.values.len()];
    for (value, data) in source_input.values.iter() {
        let ty = data.facts.ty.clone();
        let input_facts = data.facts.clone();
        let uses = analysis.uses.get(&value).cloned().unwrap_or_default();
        let constraints = value_constraints_for(input, analysis, value);
        let def = defs.get(&value);
        let def_block = def.map(|d| d.block);
        let is_instruction_result = def.is_some();
        let static_managed = static_analysis
            .as_ref()
            .is_some_and(|_analysis| type_has_managed_heap_static(&ty));
        let (strategy, shape, rule, mut planned_facts) = if static_managed {
            let static_analysis = static_analysis.as_ref().expect("static analysis present");
            let owned = static_analysis.plan.statically_owned.contains(&value);
            let shape = build_decision_shape(
                &ty,
                &input.metadata.type_obligations,
                Some(input_facts.repr),
                Some(ShapeRelease::NoDrop),
                &input_facts,
                &array_layouts,
            );
            let rule = if owned {
                SmolStr::from("static-pure-data-owned")
            } else {
                SmolStr::from("static-pure-data-view")
            };
            let strategy = StrategyPlan::Selected {
                strategy: MemoryStrategy::StaticOwned,
                cost: if owned {
                    model.unique_value
                } else {
                    model.borrow_value
                },
                rule: rule.clone(),
            };
            let mut planned_facts = input_facts.clone();
            if owned {
                planned_facts.ownership = Some(Ownership::Unique);
            }
            (strategy, shape, rule, planned_facts)
        } else {
            let (mut strategy, mut shape, mut rule) = decide_strategy(
                &ty,
                &input_facts,
                &constraints,
                &analysis.constraints,
                &input.metadata,
                def_block,
                is_instruction_result,
                &uses,
                &cfg,
                &mut source,
                &mut regions,
                model,
                &array_layouts,
            );
            let mut planned_facts = planned_facts_for(&input_facts, &ty, &strategy, &shape);
            if !matches!(strategy, StrategyPlan::Deopt { .. })
                && !planned_conversion_feasible(
                    &input_facts,
                    &planned_facts,
                    constraints.fresh_allocation,
                )
            {
                // A representation conversion cannot change ownership, region introduction
                // eligibility or the other preserved facts. Keep the source representation and
                // facts instead of selecting a strategy whose conversion would be rejected.
                let reason = FallbackReason::new(
                    FallbackCode::PreserveOriginal,
                    "source representation has no conversion preserving the planned facts",
                );
                strategy = StrategyPlan::Deopt { reason };
                shape = build_decision_shape(
                    &ty,
                    &input.metadata.type_obligations,
                    Some(input_facts.repr),
                    Some(ShapeRelease::Deopt),
                    &input_facts,
                    &array_layouts,
                );
                planned_facts = planned_facts_for(&input_facts, &ty, &strategy, &shape);
                rule = SmolStr::from("representation-preserve-deopt");
            }
            (strategy, shape, rule, planned_facts)
        };
        let _ = &mut planned_facts;
        let transitions = build_transitions(&input_facts, &planned_facts, &rule, value);
        let aggregate = decide_aggregate(&ty, &constraints, def, model);
        let release = match &strategy {
            StrategyPlan::Deopt { reason } => ReleasePlan::Deopt {
                reason: reason.clone(),
            },
            StrategyPlan::RcFallback { .. } => ReleasePlan::Explicit {
                sites: Vec::new(),
                reason: SmolStr::from("reference-counted fallback keeps explicit releases"),
            },
            StrategyPlan::Selected { strategy, .. } => match strategy {
                MemoryStrategy::Region(region) => ReleasePlan::RegionReclaimed {
                    region: *region,
                    reason: SmolStr::from("region storage is reclaimed at scope reset"),
                },
                MemoryStrategy::Stack | MemoryStrategy::Inline | MemoryStrategy::Borrowed => {
                    ReleasePlan::NoReleaseNeeded {
                        reason: SmolStr::from("pure-data value needs no per-value release"),
                    }
                }
                MemoryStrategy::Unique => ReleasePlan::NoReleaseNeeded {
                    reason: SmolStr::from(
                        "unique ownership transfers at the boundary or has no local drop",
                    ),
                },
                MemoryStrategy::StaticOwned => ReleasePlan::NoReleaseNeeded {
                    reason: SmolStr::from(
                        "static pure-data ownership needs no per-value reference-counted release",
                    ),
                },
                MemoryStrategy::ReferenceCounted => ReleasePlan::Explicit {
                    sites: Vec::new(),
                    reason: SmolStr::from("reference counting keeps explicit releases"),
                },
            },
        };
        pending_by_value[value_index(value)] = Some(PendingValue {
            value,
            ty,
            input_facts,
            planned_facts,
            strategy,
            shape,
            aggregate,
            release,
            constraints,
            guard: None,
            rule,
            transitions,
        });
    }

    // Build explicit release points in source order.
    let mut release_points = Vec::new();
    let mut release_at: FxHashMap<(BlockId, usize), ReleasePointId> = FxHashMap::default();
    for (bid, block) in source_input.blocks.iter() {
        for (inst_index, inst) in block.insts.iter().enumerate() {
            match &inst.op {
                InstOp::Drop { value } => {
                    let pending = pending_by_value[value_index(*value)].as_ref();
                    let (obligation, preserved, reason) = match pending {
                        Some(pv) => {
                            if pv.constraints.obligations.finalizer {
                                (
                                    ReleaseObligation::Finalizer,
                                    true,
                                    SmolStr::from("finalizer release point preserved"),
                                )
                            } else if pv.constraints.obligations.with_release {
                                (
                                    ReleaseObligation::WithRelease,
                                    true,
                                    SmolStr::from("with release drop point preserved"),
                                )
                            } else {
                                match &pv.strategy {
                                    StrategyPlan::RcFallback { .. } => (
                                        ReleaseObligation::ReferenceCounted,
                                        true,
                                        SmolStr::from("reference-counted fallback preserves drop"),
                                    ),
                                    StrategyPlan::Deopt { .. } => (
                                        ReleaseObligation::Deopt,
                                        true,
                                        SmolStr::from("deopt preserves the original drop"),
                                    ),
                                    StrategyPlan::Selected { strategy, .. } => match strategy {
                                        MemoryStrategy::Unique => (
                                            ReleaseObligation::UniqueStorage,
                                            true,
                                            SmolStr::from("unique owner release retained"),
                                        ),
                                        MemoryStrategy::StaticOwned => (
                                            ReleaseObligation::PureStorage,
                                            false,
                                            SmolStr::from(
                                                "static pure-data drop elided: storage is managed by the static ownership plan",
                                            ),
                                        ),
                                        MemoryStrategy::Region(_) => (
                                            ReleaseObligation::RegionBulk,
                                            false,
                                            SmolStr::from(
                                                "pure-data drop elided: region storage is reclaimed at scope reset",
                                            ),
                                        ),
                                        MemoryStrategy::ReferenceCounted => (
                                            ReleaseObligation::ReferenceCounted,
                                            true,
                                            SmolStr::from("reference-counted drop preserved"),
                                        ),
                                        MemoryStrategy::Stack
                                        | MemoryStrategy::Inline
                                        | MemoryStrategy::Borrowed => (
                                            ReleaseObligation::PureStorage,
                                            false,
                                            SmolStr::from(
                                                "pure-data drop elided: no per-value release is needed",
                                            ),
                                        ),
                                    },
                                }
                            }
                        }
                        None => (
                            ReleaseObligation::Deopt,
                            true,
                            SmolStr::from("unknown value keeps original drop"),
                        ),
                    };
                    let id = release_points.len() as ReleasePointId;
                    release_at.insert((bid, inst_index), id);
                    release_points.push(ReleasePoint {
                        id,
                        kind: ReleaseKind::Drop { value: *value },
                        block: bid,
                        inst_index,
                        obligation,
                        preserved,
                        reason,
                    });
                }
                InstOp::Observe(event) if event.kind == EventKind::WithRelease => {
                    let id = release_points.len() as ReleasePointId;
                    release_at.insert((bid, inst_index), id);
                    release_points.push(ReleasePoint {
                        id,
                        kind: ReleaseKind::WithRelease {
                            order: event.order,
                            detail: event.detail.clone(),
                        },
                        block: bid,
                        inst_index,
                        obligation: ReleaseObligation::WithRelease,
                        preserved: true,
                        reason: SmolStr::from("with release observation preserved in source order"),
                    });
                }
                _ => {}
            }
        }
    }

    // Build guards from source Guard terminators.
    let mut guards = Vec::new();
    let mut guard_by_cond: FxHashMap<ValueId, GuardId> = FxHashMap::default();
    for (bid, block) in source_input.blocks.iter() {
        if let Some(Terminator::Guard { cond, pass, fail }) = &block.term {
            let (Some(pass), Some(fail)) = (pass, fail) else {
                return Err(PlanError::new(
                    Some(source_input.name.clone()),
                    format!("guard in block {bid:?} is missing a branch"),
                ));
            };
            let id = guards.len() as GuardId;
            let purpose = detect_guard_purpose(*cond, defs);
            let fallback = FallbackPlan::deopt(FallbackReason::new(
                FallbackCode::GuardNotProven,
                "source guard fail branch is the explicit fallback path",
            ));
            let resolution = static_analysis
                .as_ref()
                .and_then(|analysis| {
                    analysis
                        .plan
                        .probe_decisions
                        .iter()
                        .find(|decision| decision.block == bid && decision.probe == *cond)
                })
                .map(|decision| match decision.resolution {
                    StaticProbeResolution::AlwaysPass => GuardResolution::AlwaysPass,
                    StaticProbeResolution::AlwaysFail => GuardResolution::AlwaysFail,
                })
                .unwrap_or(GuardResolution::Runtime);
            guards.push(PlanGuard {
                id,
                block: bid,
                cond: *cond,
                pass: pass.target,
                fail: fail.target,
                purpose,
                fallback: Some(fallback),
                reason: SmolStr::from("source guard with explicit pass and fail branches"),
                resolution,
            });
            guard_by_cond.insert(*cond, id);
        }
    }

    // Attach guard ids to values defined by guarded instructions.
    for (value, def) in defs.iter() {
        let guard = match &def.op {
            InstOp::ArrayGet { guard, .. } => guard_by_cond.get(guard).copied(),
            InstOp::ArrayGetProven { .. } => None,
            InstOp::ArraySetUnique {
                bounds_guard,
                unique_guard,
                ..
            } => unique_guard
                .and_then(|g| guard_by_cond.get(&g).copied())
                .or_else(|| guard_by_cond.get(bounds_guard).copied()),
            InstOp::ArraySetCopy { bounds_guard, .. } => guard_by_cond.get(bounds_guard).copied(),
            _ => None,
        };
        if guard.is_some()
            && let Some(pending) = pending_by_value[value_index(*value)].as_mut()
        {
            pending.guard = guard;
        }
    }

    // Update per-value release plans now that release points exist.
    for pending in pending_by_value.iter_mut().flatten() {
        let drop_sites: Vec<ReleasePointId> = release_points
            .iter()
            .filter_map(|point| match point.kind {
                ReleaseKind::Drop { value } if value == pending.value => Some(point.id),
                _ => None,
            })
            .collect();
        let with_sites: Vec<ReleasePointId> = if pending.constraints.obligations.with_release {
            release_points
                .iter()
                .filter(|point| matches!(point.kind, ReleaseKind::WithRelease { .. }))
                .map(|point| point.id)
                .collect()
        } else {
            Vec::new()
        };
        pending.release = match &pending.strategy {
            StrategyPlan::Deopt { reason } => ReleasePlan::Deopt {
                reason: reason.clone(),
            },
            StrategyPlan::RcFallback { .. } => {
                let mut sites = drop_sites.clone();
                sites.extend(with_sites);
                ReleasePlan::Explicit {
                    sites,
                    reason: SmolStr::from("reference-counted fallback preserves explicit releases"),
                }
            }
            StrategyPlan::Selected { strategy, .. } => match strategy {
                MemoryStrategy::Region(region) => ReleasePlan::RegionReclaimed {
                    region: *region,
                    reason: SmolStr::from("pure-data storage is reclaimed at region reset"),
                },
                MemoryStrategy::Stack | MemoryStrategy::Inline | MemoryStrategy::Borrowed => {
                    ReleasePlan::NoReleaseNeeded {
                        reason: SmolStr::from("pure-data value needs no per-value release"),
                    }
                }
                MemoryStrategy::StaticOwned => ReleasePlan::NoReleaseNeeded {
                    reason: SmolStr::from(
                        "static pure-data ownership elides every per-value release",
                    ),
                },
                MemoryStrategy::Unique => {
                    if drop_sites.is_empty() {
                        ReleasePlan::NoReleaseNeeded {
                            reason: SmolStr::from(
                                "unique ownership transfers out or has no local drop site",
                            ),
                        }
                    } else {
                        ReleasePlan::Explicit {
                            sites: drop_sites,
                            reason: SmolStr::from("unique owner release retained at its drop site"),
                        }
                    }
                }
                MemoryStrategy::ReferenceCounted => {
                    let mut sites = drop_sites;
                    sites.extend(with_sites);
                    ReleasePlan::Explicit {
                        sites,
                        reason: SmolStr::from("reference counting keeps explicit releases"),
                    }
                }
            },
        };
    }

    // Build plan blocks and operations. Loop regions reset at the start of their header scope;
    // function regions reset at every function exit block after all source operations.
    let used_regions: FxHashSet<RegionId> = pending_by_value
        .iter()
        .flatten()
        .filter_map(|pending| match pending.strategy {
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Region(region),
                ..
            } => Some(region),
            _ => None,
        })
        .collect();
    let mut function_exit_regions: Vec<RegionId> = regions
        .iter()
        .filter(|region| used_regions.contains(&region.id) && region.kind == RegionKind::Function)
        .map(|region| region.id)
        .collect();
    function_exit_regions.sort_by_key(|region| region_index(*region));
    let mut plan_blocks = Vec::new();
    for (bid, block) in source_input.blocks.iter() {
        let mut ops = Vec::new();
        if bid == source_input.entry
            && let Some(static_analysis) = static_analysis.as_ref()
        {
            for &param in &static_analysis.plan.entry_copies {
                ops.push(PlanOp::StaticEntryCopy { param });
            }
        }
        let mut loop_regions: Vec<RegionId> = regions
            .iter()
            .filter(|region| {
                used_regions.contains(&region.id)
                    && region.kind == RegionKind::LoopIteration
                    && region.scope_block == Some(bid)
            })
            .map(|region| region.id)
            .collect();
        loop_regions.sort_by_key(|region| region_index(*region));
        for region in loop_regions {
            ops.push(PlanOp::RegionReset {
                source_index: None,
                region,
            });
        }
        for (inst_index, inst) in block.insts.iter().enumerate() {
            match &inst.op {
                InstOp::Observe(event) => ops.push(PlanOp::Observe {
                    source_index: inst_index,
                    event: event.clone(),
                }),
                InstOp::Drop { value } => {
                    if let Some(id) = release_at.get(&(bid, inst_index)).copied() {
                        let point = &release_points[id as usize];
                        if point.preserved {
                            ops.push(PlanOp::Release {
                                source_index: inst_index,
                                release: id,
                                value: *value,
                            });
                        } else {
                            ops.push(PlanOp::ElideDrop {
                                source_index: inst_index,
                                value: *value,
                                reason: point.reason.clone(),
                            });
                        }
                    } else {
                        ops.push(PlanOp::Source {
                            source_index: inst_index,
                            result: inst.result,
                            op: inst.op.clone(),
                        });
                    }
                }
                InstOp::OwnershipUnique { value } => {
                    let resolved = static_analysis.as_ref().is_some_and(|analysis| {
                        analysis
                            .plan
                            .probe_decisions
                            .iter()
                            .any(|decision| decision.probe == inst.result.unwrap_or(*value))
                    });
                    if resolved && inst.result.is_some() {
                        ops.push(PlanOp::ElideOwnershipProbe {
                            source_index: inst_index,
                            result: inst.result,
                        });
                    } else {
                        ops.push(PlanOp::Source {
                            source_index: inst_index,
                            result: inst.result,
                            op: inst.op.clone(),
                        });
                    }
                }
                InstOp::ArraySetUnique {
                    array,
                    index,
                    value,
                    bounds_guard,
                    unique_guard: Some(guard),
                } if static_analysis.as_ref().is_some_and(|analysis| {
                    analysis.plan.probe_decisions.iter().any(|decision| {
                        decision.probe == *guard
                            && decision.resolution == StaticProbeResolution::AlwaysPass
                    })
                }) =>
                {
                    ops.push(PlanOp::StaticSetUnique {
                        source_index: inst_index,
                        result: inst.result,
                        array: *array,
                        index: *index,
                        value: *value,
                        bounds_guard: *bounds_guard,
                    });
                }
                InstOp::Share { value } => {
                    if let Some(decision) = static_analysis.as_ref().and_then(|analysis| {
                        analysis.plan.share_decisions.iter().find(|decision| {
                            decision.block == bid && decision.inst_index == inst_index
                        })
                    }) {
                        match decision.mode {
                            StaticShareMode::Move => ops.push(PlanOp::StaticShareMove {
                                source_index: inst_index,
                                result: inst.result,
                                value: *value,
                            }),
                            StaticShareMode::Copy => ops.push(PlanOp::StaticShareCopy {
                                source_index: inst_index,
                                result: inst.result,
                                value: *value,
                            }),
                        }
                    } else {
                        let result = inst.result;
                        let source_non_owning = pending_by_value[value_index(*value)]
                            .as_ref()
                            .map(|pv| {
                                matches!(
                                    pv.strategy,
                                    StrategyPlan::Selected {
                                        strategy: MemoryStrategy::Borrowed
                                            | MemoryStrategy::Region(_),
                                        ..
                                    }
                                ) && !pv.constraints.ownership_observable
                            })
                            .unwrap_or(false);
                        let result_borrowed = result
                            .and_then(|v| pending_by_value[value_index(v)].as_ref())
                            .map(|pv| {
                                matches!(
                                    pv.strategy,
                                    StrategyPlan::Selected {
                                        strategy: MemoryStrategy::Borrowed,
                                        ..
                                    }
                                ) && !pv.constraints.ownership_observable
                            })
                            .unwrap_or(false);
                        let alias_safe = source_non_owning && result_borrowed;
                        if !alias_safe {
                            ops.push(PlanOp::RcShare {
                                source_index: inst_index,
                                result,
                                value: *value,
                            });
                        } else {
                            ops.push(PlanOp::Alias {
                                source_index: inst_index,
                                result,
                                value: *value,
                            });
                        }
                    }
                }
                _ => ops.push(PlanOp::Source {
                    source_index: inst_index,
                    result: inst.result,
                    op: inst.op.clone(),
                }),
            }
        }
        let is_function_exit = matches!(
            block.term,
            Some(
                Terminator::Return { .. }
                    | Terminator::Fail { .. }
                    | Terminator::Defect(_)
                    | Terminator::Unreachable
            )
        );
        if is_function_exit {
            for region in &function_exit_regions {
                ops.push(PlanOp::RegionReset {
                    source_index: None,
                    region: *region,
                });
            }
        }
        plan_blocks.push(PlanBlock {
            block: bid,
            ops,
            terminator: block.term.clone(),
        });
    }

    // Build value decision records and final plan values.
    let mut decision_log = Vec::new();
    let mut plan_values = Vec::new();
    for pending in pending_by_value.into_iter().flatten() {
        let release_sites = match &pending.release {
            ReleasePlan::Explicit { sites, .. } => sites.clone(),
            _ => Vec::new(),
        };
        let guard = pending
            .guard
            .and_then(|id| guards.get(id as usize).cloned());
        let fallback = if pending.guard.is_some() {
            strategy_fallback(&pending.strategy, guard.as_ref(), release_sites)
        } else {
            strategy_fallback(&pending.strategy, None, release_sites)
        };
        let decision_id = decision_log.len() as DecisionId;
        let outcome = match &pending.strategy {
            StrategyPlan::Selected {
                strategy,
                cost,
                rule,
            } => {
                format!(
                    "{strategy} cost={cost} shape={:?} release={:?} aggregate={} rule={rule}",
                    pending.shape.release(),
                    pending.release,
                    aggregate_name_plan(&pending.aggregate.usage),
                )
            }
            StrategyPlan::RcFallback { reason, cost } => {
                format!(
                    "reference-counted fallback cost={cost} reason={reason} shape={:?}",
                    pending.shape.release()
                )
            }
            StrategyPlan::Deopt { reason } => format!("deopt reason={reason}"),
        };
        let record = DecisionRecord {
            id: decision_id,
            subject: DecisionSubject::Value(pending.value),
            kind: DecisionKind::ValuePlan,
            rule: pending.rule.clone(),
            outcome: SmolStr::from(outcome),
            detail: SmolStr::from(format!(
                "constraints escape={} obligations={:?} reads={} mutations={} drops={} shares={} stores={} calls={}",
                pending.constraints.escape,
                pending.constraints.obligations,
                pending.constraints.reads,
                pending.constraints.mutations,
                pending.constraints.drops,
                pending.constraints.shares,
                pending.constraints.stores,
                pending.constraints.calls,
            )),
            cost_units: pending.strategy.cost(),
            fallback: Some(fallback.clone()),
            fact_transitions: pending.transitions.clone(),
        };
        decision_log.push(record);
        plan_values.push(PlanValue {
            value: pending.value,
            ty: pending.ty,
            input_facts: pending.input_facts,
            planned_facts: pending.planned_facts,
            strategy: pending.strategy,
            shape: pending.shape,
            aggregate: pending.aggregate,
            release: pending.release,
            constraints: pending.constraints,
            guard: pending.guard,
            decision: decision_id,
            fact_transitions: pending.transitions,
        });
    }

    let function_constraints = analysis.constraints;
    let placeholder = ConventionDecision {
        convention: Convention::Deopt,
        reason: SmolStr::from("convention pending finalization"),
        rule: SmolStr::from("pending"),
        cost: 0,
        fallback: Some(FallbackPlan::deopt(FallbackReason::new(
            FallbackCode::PreserveOriginal,
            "convention pending",
        ))),
    };
    let mut plan = PlanFunction {
        name: source_input.name.clone(),
        function_metadata: input.metadata.clone(),
        source,
        values: plan_values,
        params: Vec::new(),
        result: placeholder,
        regions,
        guards,
        release_points,
        blocks: plan_blocks,
        decision_log,
        function_constraints,
        static_ownership: static_analysis.map(|analysis| analysis.plan),
        stats: PlanStats::default(),
    };
    recompute_function_stats(&mut plan);
    let _ = index;
    Ok(plan)
}

fn aggregate_name_plan(usage: &AggregateUsage) -> &'static str {
    match usage {
        AggregateUsage::KeepValue => "keep",
        AggregateUsage::Destructure { .. } => "destructure",
        AggregateUsage::ReuseInPlace { .. } => "reuse",
        AggregateUsage::Deopt { .. } => "deopt",
    }
}

fn release_sites_for(plan: &PlanFunction, value: ValueId) -> Vec<ReleasePointId> {
    plan.value(value)
        .and_then(|planned| match &planned.release {
            ReleasePlan::Explicit { sites, .. } => Some(sites.clone()),
            _ => None,
        })
        .unwrap_or_default()
}

fn release_values_sites(plan: &PlanFunction, values: &[ValueId]) -> Vec<ReleasePointId> {
    let mut sites: Vec<ReleasePointId> = values
        .iter()
        .flat_map(|value| release_sites_for(plan, *value))
        .collect();
    sites.sort_unstable();
    sites.dedup();
    sites
}

fn convention_fallback_for_strategy(
    value_plan: &PlanValue,
    kind: ConventionKind,
) -> Option<FallbackPlan> {
    match &value_plan.strategy {
        StrategyPlan::Deopt { reason } => Some(FallbackPlan::deopt(reason.clone())),
        StrategyPlan::RcFallback { reason, .. } => Some(FallbackPlan::rc(
            reason.clone(),
            match &value_plan.release {
                ReleasePlan::Explicit { sites, .. } => sites.clone(),
                _ => Vec::new(),
            },
        )),
        StrategyPlan::Selected { strategy, .. } => match strategy {
            MemoryStrategy::Unique => Some(FallbackPlan::deopt(FallbackReason::new(
                FallbackCode::NotUnique,
                match kind {
                    ConventionKind::Param => {
                        "if uniqueness proof does not hold, keep original convention"
                    }
                    ConventionKind::Result => {
                        "if unique result proof does not hold, keep original convention"
                    }
                },
            ))),
            MemoryStrategy::Borrowed => Some(FallbackPlan::deopt(FallbackReason::new(
                FallbackCode::Escaping,
                "if borrow proof does not hold, keep original convention",
            ))),
            MemoryStrategy::Region(_) => Some(FallbackPlan::deopt(FallbackReason::new(
                FallbackCode::RegionLifetime,
                "if region lifetime proof does not hold, keep original convention",
            ))),
            MemoryStrategy::Stack
            | MemoryStrategy::Inline
            | MemoryStrategy::StaticOwned
            | MemoryStrategy::ReferenceCounted => Some(FallbackPlan::deopt(FallbackReason::new(
                FallbackCode::ProofUnavailable,
                "if value convention proof does not hold, keep original convention",
            ))),
        },
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConventionKind {
    Param,
    Result,
}

fn own_value_for_param(plan: &PlanFunction, param_index: usize) -> Option<ValueId> {
    plan.source.params.get(param_index).copied()
}

fn plan_value_is_borrowed(plan_value: &PlanValue) -> bool {
    matches!(
        plan_value.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ) && plan_value.planned_facts.ownership == Some(Ownership::Borrowed)
}

fn plan_value_is_unique(plan_value: &PlanValue) -> bool {
    matches!(
        plan_value.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Unique,
            ..
        }
    ) && plan_value.planned_facts.ownership == Some(Ownership::Unique)
}

fn plan_value_is_region(plan_value: &PlanValue) -> bool {
    matches!(
        plan_value.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    )
}

fn plan_value_is_rc_or_deopt(plan_value: &PlanValue) -> bool {
    matches!(
        plan_value.strategy,
        StrategyPlan::RcFallback { .. } | StrategyPlan::Deopt { .. }
    )
}

fn caller_arg_plan<'a>(
    plans: &'a [PlanFunction],
    call: &DerivedCall,
    param_index: usize,
) -> Option<&'a PlanValue> {
    call.input
        .args
        .get(param_index)
        .and_then(|arg| plans[call.caller].value(*arg))
}

fn all_callers(
    plans: &[PlanFunction],
    call_indices: &[&DerivedCall],
    param_index: usize,
    predicate: impl Fn(&PlanValue) -> bool,
) -> bool {
    !call_indices.is_empty()
        && call_indices.iter().all(|call| {
            caller_arg_plan(plans, call, param_index)
                .map(&predicate)
                .unwrap_or(false)
        })
}

fn known_unsafe_reason(
    call_indices: &[&DerivedCall],
    param_index: usize,
    plan: &PlanFunction,
    detail: &str,
) -> FallbackReason {
    if call_indices
        .iter()
        .any(|call| call.escapes.get(param_index) == Some(&EscapeState::Escaping))
    {
        return FallbackReason::new(FallbackCode::Escaping, detail);
    }
    if call_indices.iter().any(|call| call.may_suspend.is_true())
        || plan.function_constraints.may_suspend.is_true()
    {
        return FallbackReason::new(FallbackCode::MaySuspend, detail);
    }
    if call_indices.iter().any(|call| call.may_fail.is_true())
        || plan.function_constraints.may_fail.is_true()
    {
        return FallbackReason::new(FallbackCode::MayFail, detail);
    }
    if call_indices.iter().any(|call| call.host_interaction)
        || plan.function_constraints.host_interaction
    {
        return FallbackReason::new(FallbackCode::HostInteraction, detail);
    }
    FallbackReason::new(FallbackCode::ProofUnavailable, detail)
}

fn decide_param_convention(
    fn_index: usize,
    param_index: usize,
    plans: &[PlanFunction],
    analyses: &[FunctionAnalysis],
    calls: &[DerivedCall],
    callee_indices: &[usize],
    model: &CostModel,
) -> ConventionDecision {
    let plan = &plans[fn_index];
    let Some(value) = own_value_for_param(plan, param_index) else {
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from("parameter is absent from the source function"),
            rule: SmolStr::from("missing-parameter-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(FallbackReason::new(
                FallbackCode::ProofUnavailable,
                "missing parameter",
            ))),
        };
    };
    let Some(value_plan) = plan.value(value) else {
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from("parameter has no value plan"),
            rule: SmolStr::from("missing-value-plan-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(FallbackReason::new(
                FallbackCode::ProofUnavailable,
                "missing value plan",
            ))),
        };
    };
    let constraints = &value_plan.constraints;
    let obligations = constraints.obligations;
    let all_callers_rc_compatible = callee_indices.iter().all(|&call_index| {
        let call = &calls[call_index];
        call.input
            .args
            .get(param_index)
            .and_then(|arg| plans[call.caller].value(*arg))
            .map(plan_value_is_rc_or_deopt)
            .unwrap_or(false)
    });
    if obligations.unknown || obligations.host_boundary || obligations.untracked {
        let (code, detail) = if obligations.unknown {
            (
                FallbackCode::UnknownConstraint,
                "parameter obligation is unknown",
            )
        } else if obligations.host_boundary {
            (
                FallbackCode::HostBoundary,
                "parameter crosses a host boundary",
            )
        } else {
            (
                FallbackCode::UntrackedRepresentation,
                "parameter has an untracked representation",
            )
        };
        let reason = FallbackReason::new(code, detail);
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from(detail),
            rule: SmolStr::from("obligation-boundary-param-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }
    if obligations.requires_rc() {
        let reason = FallbackReason::new(
            if obligations.finalizer {
                FallbackCode::FinalizerObligation
            } else {
                FallbackCode::WithReleaseObligation
            },
            if obligations.finalizer {
                "finalizer-bearing parameter keeps reference counting"
            } else {
                "with-obligated parameter keeps reference counting"
            },
        );
        if callee_indices.is_empty() || all_callers_rc_compatible {
            return ConventionDecision {
                convention: Convention::ReferenceCounted,
                reason: SmolStr::from("parameter carries an observable release obligation"),
                rule: SmolStr::from("release-obligation-param-rc"),
                cost: model.call_rc,
                fallback: Some(FallbackPlan::rc(
                    reason.clone(),
                    release_sites_for(plan, value),
                )),
            };
        }
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from(
                "release-obligated parameter deopts because caller argument plans are not RC-compatible",
            ),
            rule: SmolStr::from("release-obligation-param-caller-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }

    // Caller-side obligations are part of the call contract even when the callee does not repeat
    // the same per-value metadata.
    let caller_obligations: Vec<Obligations> = callee_indices
        .iter()
        .filter_map(|&call_index| {
            let call = &calls[call_index];
            let arg = *call.input.args.get(param_index)?;
            plans[call.caller]
                .value(arg)
                .map(|plan_value| plan_value.constraints.obligations)
        })
        .collect();
    let merged_caller = caller_obligations
        .iter()
        .copied()
        .fold(Obligations::pure_data(), Obligations::merge);
    if merged_caller.unknown || merged_caller.host_boundary || merged_caller.untracked {
        let reason = FallbackReason::new(
            if merged_caller.unknown {
                FallbackCode::UnknownConstraint
            } else if merged_caller.host_boundary {
                FallbackCode::HostBoundary
            } else {
                FallbackCode::UntrackedRepresentation
            },
            "caller argument carries a boundary or unknown obligation",
        );
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from("caller argument boundary obligation deopts"),
            rule: SmolStr::from("caller-boundary-param-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }
    if merged_caller.requires_rc() {
        let reason = FallbackReason::new(
            if merged_caller.finalizer {
                FallbackCode::FinalizerObligation
            } else {
                FallbackCode::WithReleaseObligation
            },
            "caller argument carries an observable release obligation",
        );
        if callee_indices.is_empty() || all_callers_rc_compatible {
            return ConventionDecision {
                convention: Convention::ReferenceCounted,
                reason: SmolStr::from(
                    "caller argument release obligation keeps reference counting",
                ),
                rule: SmolStr::from("caller-release-param-rc"),
                cost: model.call_rc,
                fallback: Some(FallbackPlan::rc(reason, release_sites_for(plan, value))),
            };
        }
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from(
                "caller-obligated parameter deopts because caller argument plans are not RC-compatible",
            ),
            rule: SmolStr::from("caller-release-param-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }

    let ty = &value_plan.ty;
    if type_is_pure_inline_shell(ty) && !type_contains_heap(ty) {
        return ConventionDecision {
            convention: Convention::Value,
            reason: SmolStr::from("pure scalar or inline aggregate parameter is passed by value"),
            rule: SmolStr::from("pure-value-param"),
            cost: model.call_value,
            fallback: convention_fallback_for_strategy(value_plan, ConventionKind::Param),
        };
    }

    let call_indices: Vec<&DerivedCall> = callee_indices
        .iter()
        .map(|&call_index| &calls[call_index])
        .collect();
    let all_calls_safe = call_indices.iter().all(|call| {
        call.escapes
            .get(param_index)
            .copied()
            .unwrap_or(EscapeState::Unknown)
            == EscapeState::NonEscaping
            && call.may_fail.is_false()
            && call.may_suspend.is_false()
            && !call.host_interaction
            && !analyses[call.callee].constraints.host_interaction
    });
    let all_calls_unknown = call_indices.iter().any(|call| {
        call.may_fail.is_unknown()
            || call.may_suspend.is_unknown()
            || call
                .escapes
                .get(param_index)
                .copied()
                .unwrap_or(EscapeState::Unknown)
                == EscapeState::Unknown
    });
    let function_safe = plan.function_constraints.may_fail.is_false()
        && plan.function_constraints.may_suspend.is_false()
        && !plan.function_constraints.host_interaction;
    let function_unknown = plan.function_constraints.may_fail.is_unknown()
        || plan.function_constraints.may_suspend.is_unknown();
    let all_callers_borrowed =
        all_callers(plans, &call_indices, param_index, plan_value_is_borrowed);
    let all_callers_region = all_callers(plans, &call_indices, param_index, plan_value_is_region);
    let all_callers_unique = all_callers(plans, &call_indices, param_index, plan_value_is_unique);
    let all_callers_rc = all_callers(plans, &call_indices, param_index, plan_value_is_rc_or_deopt);

    let body_borrowable = constraints.read_only
        && constraints.shares == 0
        && constraints.drops == 0
        && constraints.returns == 0
        && constraints.mutations == 0
        && constraints.stores == 0
        && plan_value_is_borrowed(value_plan);

    if body_borrowable {
        if all_calls_safe && function_safe {
            if all_callers_region
                && let Some(region) = plans[fn_index]
                    .regions
                    .iter()
                    .find(|region| region.kind == RegionKind::Function)
                    .map(|region| region.id)
            {
                return ConventionDecision {
                    convention: Convention::Region(region),
                    reason: SmolStr::from(
                        "read-only parameter receives region-stored arguments across a total, non-escaping call",
                    ),
                    rule: SmolStr::from("read-only-param-region"),
                    cost: model.call_region,
                    fallback: Some(FallbackPlan::deopt(FallbackReason::new(
                        FallbackCode::CallConvention,
                        "if the region call proof does not hold, keep the original convention",
                    ))),
                };
            }
            if call_indices.is_empty() || all_callers_borrowed {
                return ConventionDecision {
                    convention: Convention::Borrowed,
                    reason: SmolStr::from(
                        "read-only parameter is borrowed; every direct call is total and non-escaping",
                    ),
                    rule: SmolStr::from("read-only-param-borrow"),
                    cost: model.call_borrow,
                    fallback: Some(FallbackPlan::deopt(FallbackReason::new(
                        FallbackCode::CallConvention,
                        "if a call escapes, suspends or fails, keep the original convention",
                    ))),
                };
            }
            if all_callers_rc {
                let reason = FallbackReason::new(
                    FallbackCode::CallConvention,
                    "caller argument plan is reference-counted or deopt",
                );
                return ConventionDecision {
                    convention: Convention::ReferenceCounted,
                    reason: SmolStr::from(
                        "read-only parameter falls back to reference counting for the caller plan",
                    ),
                    rule: SmolStr::from("read-only-param-caller-rc"),
                    cost: model.call_rc,
                    fallback: Some(FallbackPlan::rc(reason, release_sites_for(plan, value))),
                };
            }
            let reason = FallbackReason::new(
                FallbackCode::CallConvention,
                "caller argument plan is not borrow-compatible",
            );
            return ConventionDecision {
                convention: Convention::Deopt,
                reason: SmolStr::from("borrow convention deopts for an incompatible caller plan"),
                rule: SmolStr::from("borrow-caller-incompatible-deopt"),
                cost: model.call_deopt,
                fallback: Some(FallbackPlan::deopt(reason)),
            };
        }
        if all_calls_unknown || function_unknown {
            let reason = FallbackReason::new(
                FallbackCode::UnknownConstraint,
                "call or function constraint for a borrowed parameter is unknown",
            );
            return ConventionDecision {
                convention: Convention::Deopt,
                reason: SmolStr::from("borrow convention deopts on an unknown constraint"),
                rule: SmolStr::from("borrow-unknown-deopt"),
                cost: model.call_deopt,
                fallback: Some(FallbackPlan::deopt(reason)),
            };
        }
        let reason = known_unsafe_reason(
            &call_indices,
            param_index,
            plan,
            "read-only parameter cannot be borrowed across this call",
        );
        if call_indices.is_empty() || all_callers_rc {
            return ConventionDecision {
                convention: Convention::ReferenceCounted,
                reason: SmolStr::from("borrow convention falls back to reference counting"),
                rule: SmolStr::from("borrow-fallback-rc"),
                cost: model.call_rc,
                fallback: Some(FallbackPlan::rc(reason, release_sites_for(plan, value))),
            };
        }
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from("borrow convention deopts for an incompatible caller plan"),
            rule: SmolStr::from("borrow-unsafe-caller-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }

    // The callee consumes, mutates, stores or returns the parameter.
    if all_calls_unknown || (call_indices.is_empty() && function_unknown) {
        let reason = FallbackReason::new(
            FallbackCode::UnknownConstraint,
            "ownership convention constraint is unknown",
        );
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from("ownership convention deopts on an unknown constraint"),
            rule: SmolStr::from("ownership-unknown-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }
    if call_indices.is_empty() {
        if function_safe && plan_value_is_unique(value_plan) {
            return ConventionDecision {
                convention: Convention::Unique,
                reason: SmolStr::from("unique parameter ownership is transferred to the callee"),
                rule: SmolStr::from("unique-param-transfer"),
                cost: model.call_unique,
                fallback: convention_fallback_for_strategy(value_plan, ConventionKind::Param),
            };
        }
        if !function_safe {
            let reason = known_unsafe_reason(
                &call_indices,
                param_index,
                plan,
                "consuming parameter crosses an unsafe function boundary",
            );
            let convention = if matches!(value_plan.strategy, StrategyPlan::Deopt { .. }) {
                Convention::Deopt
            } else {
                Convention::ReferenceCounted
            };
            return ConventionDecision {
                convention,
                reason: SmolStr::from("consuming parameter falls back on an unsafe function"),
                rule: SmolStr::from("ownership-unsafe-fallback"),
                cost: if convention == Convention::Deopt {
                    model.call_deopt
                } else {
                    model.call_rc
                },
                fallback: Some(if convention == Convention::Deopt {
                    FallbackPlan::deopt(reason)
                } else {
                    FallbackPlan::rc(reason, release_sites_for(plan, value))
                }),
            };
        }
        if matches!(value_plan.strategy, StrategyPlan::RcFallback { .. }) {
            return ConventionDecision {
                convention: Convention::ReferenceCounted,
                reason: SmolStr::from("parameter value strategy is reference-counted fallback"),
                rule: SmolStr::from("strategy-rc-convention"),
                cost: model.call_rc,
                fallback: convention_fallback_for_strategy(value_plan, ConventionKind::Param),
            };
        }
        if matches!(value_plan.strategy, StrategyPlan::Deopt { .. }) {
            return ConventionDecision {
                convention: Convention::Deopt,
                reason: SmolStr::from("parameter value strategy is deopt"),
                rule: SmolStr::from("strategy-deopt-convention"),
                cost: model.call_deopt,
                fallback: convention_fallback_for_strategy(value_plan, ConventionKind::Param),
            };
        }
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from("parameter has no proved ownership convention"),
            rule: SmolStr::from("ownership-unproved-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(FallbackReason::new(
                FallbackCode::OwnershipUnknown,
                "no ownership convention proof",
            ))),
        };
    }

    if all_calls_safe && function_safe {
        if all_callers_region
            && matches!(
                value_plan.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(_)
                        | MemoryStrategy::Unique
                        | MemoryStrategy::Borrowed,
                    ..
                }
            )
            && let Some(region) = plans[fn_index]
                .regions
                .iter()
                .find(|region| region.kind == RegionKind::Function)
                .map(|region| region.id)
        {
            return ConventionDecision {
                convention: Convention::Region(region),
                reason: SmolStr::from(
                    "region-stored arguments are passed to a total, non-escaping call",
                ),
                rule: SmolStr::from("region-transfer-param"),
                cost: model.call_region,
                fallback: Some(FallbackPlan::deopt(FallbackReason::new(
                    FallbackCode::CallConvention,
                    "if the region call proof does not hold, keep the original convention",
                ))),
            };
        }
        if all_callers_unique && plan_value_is_unique(value_plan) {
            return ConventionDecision {
                convention: Convention::Unique,
                reason: SmolStr::from(
                    "unique ownership is transferred across a total, non-escaping direct call",
                ),
                rule: SmolStr::from("direct-call-unique-transfer"),
                cost: model.call_unique,
                fallback: Some(FallbackPlan::rc(
                    FallbackReason::new(
                        FallbackCode::CallConvention,
                        "if the unique call proof does not hold, use reference counting",
                    ),
                    release_sites_for(plan, value),
                )),
            };
        }
        if all_callers_rc {
            let reason = FallbackReason::new(
                FallbackCode::CallConvention,
                "caller argument plan keeps reference counting or deopt",
            );
            return ConventionDecision {
                convention: Convention::ReferenceCounted,
                reason: SmolStr::from("ownership convention falls back to reference counting"),
                rule: SmolStr::from("ownership-caller-rc"),
                cost: model.call_rc,
                fallback: Some(FallbackPlan::rc(reason, release_sites_for(plan, value))),
            };
        }
        let reason = FallbackReason::new(
            FallbackCode::CallConvention,
            "caller argument plan is not unique/region/RC compatible",
        );
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from("ownership convention deopts for an incompatible caller plan"),
            rule: SmolStr::from("ownership-caller-incompatible-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }

    let reason = known_unsafe_reason(
        &call_indices,
        param_index,
        plan,
        "ownership cannot be transferred across this call",
    );
    if all_callers_rc {
        return ConventionDecision {
            convention: Convention::ReferenceCounted,
            reason: SmolStr::from("ownership convention falls back to reference counting"),
            rule: SmolStr::from("ownership-fallback-rc"),
            cost: model.call_rc,
            fallback: Some(FallbackPlan::rc(reason, release_sites_for(plan, value))),
        };
    }
    ConventionDecision {
        convention: Convention::Deopt,
        reason: SmolStr::from("ownership convention deopts for an incompatible caller plan"),
        rule: SmolStr::from("ownership-unsafe-caller-deopt"),
        cost: model.call_deopt,
        fallback: Some(FallbackPlan::deopt(reason)),
    }
}

fn decide_result_convention(
    fn_index: usize,
    plans: &[PlanFunction],
    metadata: &FunctionMetadata,
    model: &CostModel,
) -> ConventionDecision {
    let plan = &plans[fn_index];
    let return_values: Vec<ValueId> = plan
        .source
        .blocks
        .iter()
        .filter_map(|(_, block)| match &block.term {
            Some(Terminator::Return { value }) => Some(*value),
            _ => None,
        })
        .collect();
    let ty = &plan.source.ret_ty;
    let mut obligations = type_obligations(ty, &metadata.type_obligations);
    for value in &return_values {
        if let Some(value_plan) = plan.value(*value) {
            obligations = obligations.merge(value_plan.constraints.obligations);
        }
    }
    if obligations.unknown || obligations.host_boundary || obligations.untracked {
        let reason = FallbackReason::new(
            if obligations.unknown {
                FallbackCode::UnknownConstraint
            } else if obligations.host_boundary {
                FallbackCode::HostBoundary
            } else {
                FallbackCode::UntrackedRepresentation
            },
            "result type carries a boundary or unknown obligation",
        );
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from("result convention deopts on boundary obligation"),
            rule: SmolStr::from("result-boundary-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }
    if obligations.requires_rc() {
        let reason = FallbackReason::new(
            if obligations.finalizer {
                FallbackCode::FinalizerObligation
            } else {
                FallbackCode::WithReleaseObligation
            },
            "result type carries an observable release obligation",
        );
        return ConventionDecision {
            convention: Convention::ReferenceCounted,
            reason: SmolStr::from("result keeps reference counting for its release obligation"),
            rule: SmolStr::from("result-release-rc"),
            cost: model.call_rc,
            fallback: Some(FallbackPlan::rc(reason, Vec::new())),
        };
    }
    if type_is_pure_inline_shell(ty) && !type_contains_heap(ty) {
        let function_safe = function_constraints_safe(plan.function_constraints);
        let all_value_compatible = return_values.iter().all(|value| {
            plan.value(*value).is_some_and(|plan_value| {
                convention_value_plan_compatible(Convention::Value, plan_value, true, function_safe)
            })
        });
        if all_value_compatible {
            let fallback = return_values.first().and_then(|value| {
                plan.value(*value).and_then(|plan_value| {
                    convention_fallback_for_strategy(plan_value, ConventionKind::Result)
                })
            });
            return ConventionDecision {
                convention: Convention::Value,
                reason: SmolStr::from(
                    "pure scalar or inline aggregate result is returned by value",
                ),
                rule: SmolStr::from("pure-value-result"),
                cost: model.call_value,
                fallback: Some(fallback.unwrap_or_else(|| {
                    FallbackPlan::deopt(FallbackReason::new(
                        FallbackCode::ProofUnavailable,
                        "if the by-value result proof does not hold, keep the original convention",
                    ))
                })),
            };
        }
        let reason = FallbackReason::new(
            FallbackCode::CallConvention,
            "pure inline result deopts because a returned value plan is not by-value compatible",
        );
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from(
                "pure inline result deopts with a non-by-value returned value plan",
            ),
            rule: SmolStr::from("pure-value-result-plan-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }
    // Heap-carrying result: inspect returned value plans.
    let mut all_unique = !return_values.is_empty();
    let mut any_rc_fallback: Option<FallbackReason> = None;
    let mut any_deopt: Option<FallbackReason> = None;
    for value in &return_values {
        let Some(value_plan) = plan.value(*value) else {
            any_deopt = Some(FallbackReason::new(
                FallbackCode::ProofUnavailable,
                "returned value has no plan",
            ));
            all_unique = false;
            continue;
        };
        match &value_plan.strategy {
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Unique,
                ..
            } if value_plan.planned_facts.ownership == Some(Ownership::Unique) => {}
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Borrowed,
                ..
            } => {
                all_unique = false;
                any_deopt = Some(FallbackReason::new(
                    FallbackCode::Escaping,
                    "returned value cannot be a borrowed view",
                ));
            }
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Region(_),
                ..
            } => {
                all_unique = false;
                any_deopt = Some(FallbackReason::new(
                    FallbackCode::RegionLifetime,
                    "returned value cannot live in a function region",
                ));
            }
            StrategyPlan::RcFallback { reason, .. } => {
                all_unique = false;
                any_rc_fallback.get_or_insert_with(|| reason.clone());
            }
            StrategyPlan::Deopt { reason } => {
                all_unique = false;
                any_deopt.get_or_insert_with(|| reason.clone());
            }
            _ => {
                all_unique = false;
                any_deopt.get_or_insert_with(|| {
                    FallbackReason::new(
                        FallbackCode::ProofUnavailable,
                        "returned value plan has no matching result convention",
                    )
                });
            }
        }
    }
    if all_unique {
        return ConventionDecision {
            convention: Convention::Unique,
            reason: SmolStr::from("unique result ownership is transferred to the caller"),
            rule: SmolStr::from("direct-call-unique-result"),
            cost: model.call_unique,
            fallback: Some(FallbackPlan::rc(
                FallbackReason::new(
                    FallbackCode::CallConvention,
                    "if the unique result proof does not hold, use reference counting",
                ),
                release_values_sites(plan, &return_values),
            )),
        };
    }
    if let Some(reason) = any_deopt {
        return ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from("result convention deopts with the returned value plan"),
            rule: SmolStr::from("result-plan-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }
    if let Some(reason) = any_rc_fallback {
        return ConventionDecision {
            convention: Convention::ReferenceCounted,
            reason: SmolStr::from("result convention keeps reference counting"),
            rule: SmolStr::from("result-plan-rc"),
            cost: model.call_rc,
            fallback: Some(FallbackPlan::rc(
                reason,
                return_values
                    .first()
                    .map(|value| release_sites_for(plan, *value))
                    .unwrap_or_default(),
            )),
        };
    }
    ConventionDecision {
        convention: Convention::ReferenceCounted,
        reason: SmolStr::from("heap result has no proved unique proof; keep reference counting"),
        rule: SmolStr::from("result-unproved-rc"),
        cost: model.call_rc,
        fallback: Some(FallbackPlan::rc(
            FallbackReason::new(
                FallbackCode::NotUnique,
                "result is not proved uniquely owned",
            ),
            Vec::new(),
        )),
    }
}

fn convention_value_plan_compatible(
    convention: Convention,
    plan_value: &PlanValue,
    is_result: bool,
    function_safe: bool,
) -> bool {
    let obligations = plan_value.constraints.obligations;
    if matches!(
        convention,
        Convention::Borrowed | Convention::Unique | Convention::Region(_)
    ) && !function_safe
    {
        return false;
    }
    match convention {
        Convention::Value => {
            !plan_value.ty.holds_heap_reference()
                && obligations.is_pure_data()
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Stack | MemoryStrategy::Inline,
                        ..
                    }
                )
        }
        Convention::Borrowed => {
            !is_result
                && obligations.is_pure_data()
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Borrowed,
                        ..
                    }
                )
                && plan_value.planned_facts.ownership == Some(Ownership::Borrowed)
                && plan_value.constraints.read_only
                && plan_value.constraints.escape == EscapeState::NonEscaping
        }
        Convention::Unique => {
            obligations == Obligations::pure_data()
                && plan_value.input_facts.ownership == Some(Ownership::Unique)
                && plan_value.planned_facts.ownership == Some(Ownership::Unique)
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Unique,
                        ..
                    }
                )
        }
        Convention::Region(_) => {
            !is_result
                && obligations.is_pure_data()
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Borrowed
                            | MemoryStrategy::Unique
                            | MemoryStrategy::Region(_),
                        ..
                    }
                )
        }
        Convention::ReferenceCounted => {
            if is_result {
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
            }
        }
        Convention::Deopt => {
            !is_result
                || !matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Borrowed | MemoryStrategy::Region(_),
                        ..
                    }
                )
        }
    }
}

fn caller_arg_convention_compatible(
    convention: Convention,
    plan_value: &PlanValue,
    call: &DerivedCall,
    arg_index: usize,
) -> bool {
    let obligations = plan_value.constraints.obligations;
    let escape = call
        .escapes
        .get(arg_index)
        .copied()
        .unwrap_or(EscapeState::Unknown);
    if obligations.requires_rc()
        && !matches!(convention, Convention::ReferenceCounted | Convention::Deopt)
    {
        return false;
    }
    if (obligations.host_boundary || obligations.untracked || obligations.unknown)
        && convention != Convention::Deopt
    {
        return false;
    }
    let total_non_escaping = call.may_fail.is_false()
        && call.may_suspend.is_false()
        && !call.host_interaction
        && escape == EscapeState::NonEscaping;
    match convention {
        Convention::Value => {
            obligations.is_pure_data()
                && !plan_value.ty.holds_heap_reference()
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Stack | MemoryStrategy::Inline,
                        ..
                    }
                )
        }
        Convention::Borrowed => {
            obligations.is_pure_data()
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Borrowed,
                        ..
                    }
                )
                && plan_value.planned_facts.ownership == Some(Ownership::Borrowed)
                && plan_value.constraints.read_only
                && plan_value.constraints.escape == EscapeState::NonEscaping
                && total_non_escaping
        }
        Convention::Unique => {
            obligations == Obligations::pure_data()
                && total_non_escaping
                && plan_value.input_facts.ownership == Some(Ownership::Unique)
                && plan_value.planned_facts.ownership == Some(Ownership::Unique)
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Unique,
                        ..
                    }
                )
                && plan_value.constraints.escape != EscapeState::Unknown
        }
        Convention::Region(_) => {
            let arg_is_region = matches!(
                plan_value.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(plan_region),
                    ..
                } if plan_value.planned_facts.region == Some(plan_region)
            );
            obligations.is_pure_data() && total_non_escaping && arg_is_region
        }
        Convention::ReferenceCounted => matches!(
            plan_value.strategy,
            StrategyPlan::RcFallback { .. } | StrategyPlan::Deopt { .. }
        ),
        Convention::Deopt => {
            !(matches!(
                plan_value.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(_),
                    ..
                }
            ) && !total_non_escaping)
        }
    }
}

fn make_param_convention_compatible(
    decision: ConventionDecision,
    fn_index: usize,
    param_index: usize,
    plans: &[PlanFunction],
    calls: &[DerivedCall],
    callee_indices: &[usize],
    model: &CostModel,
) -> ConventionDecision {
    let mut decision = decision;
    let plan = &plans[fn_index];
    let Some(value) = own_value_for_param(plan, param_index) else {
        return decision;
    };
    let Some(value_plan) = plan.value(value) else {
        return decision;
    };
    let function_safe = function_constraints_safe(plan.function_constraints);
    if !convention_value_plan_compatible(decision.convention, value_plan, false, function_safe)
        && decision.convention != Convention::Deopt
    {
        let reason = FallbackReason::new(
            FallbackCode::CallConvention,
            "callee parameter value plan is incompatible with the selected convention",
        );
        decision = ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from(
                "parameter convention deopts because the callee value plan is incompatible",
            ),
            rule: SmolStr::from("param-callee-plan-incompatible-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }
    let mut caller_incompatible = false;
    for &call_index in callee_indices {
        let call = &calls[call_index];
        let Some(plan_value) = call
            .input
            .args
            .get(param_index)
            .and_then(|arg| plans[call.caller].value(*arg))
        else {
            caller_incompatible = true;
            break;
        };
        if !caller_arg_convention_compatible(decision.convention, plan_value, call, param_index) {
            caller_incompatible = true;
            break;
        }
    }
    if caller_incompatible && decision.convention != Convention::Deopt {
        let reason = FallbackReason::new(
            FallbackCode::CallConvention,
            "caller argument plan is incompatible with the selected parameter convention",
        );
        decision = ConventionDecision {
            convention: Convention::Deopt,
            reason: SmolStr::from(
                "parameter convention deopts because a caller argument plan is incompatible",
            ),
            rule: SmolStr::from("param-caller-plan-incompatible-deopt"),
            cost: model.call_deopt,
            fallback: Some(FallbackPlan::deopt(reason)),
        };
    }
    decision
}

fn function_constraints_safe(constraints: FunctionConstraints) -> bool {
    constraints.may_fail.is_false()
        && constraints.may_suspend.is_false()
        && !constraints.host_interaction
}

fn call_result_plan_compatible(convention: Convention, plan_value: &PlanValue) -> bool {
    let obligations = plan_value.constraints.obligations;
    match convention {
        Convention::Value => {
            !plan_value.ty.holds_heap_reference()
                && obligations.is_pure_data()
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Stack | MemoryStrategy::Inline,
                        ..
                    }
                )
        }
        Convention::Unique => {
            obligations == Obligations::pure_data()
                && plan_value.constraints.escape != EscapeState::Unknown
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Unique,
                        ..
                    }
                )
                && plan_value.planned_facts.ownership == Some(Ownership::Unique)
        }
        Convention::ReferenceCounted => matches!(
            plan_value.strategy,
            StrategyPlan::RcFallback { .. } | StrategyPlan::Deopt { .. }
        ),
        Convention::Deopt => true,
        Convention::Borrowed | Convention::Region(_) => false,
    }
}

fn make_result_convention_compatible(
    decision: ConventionDecision,
    fn_index: usize,
    plans: &[PlanFunction],
    calls: &[DerivedCall],
    model: &CostModel,
) -> ConventionDecision {
    if decision.convention == Convention::Deopt {
        return decision;
    }
    let plan = &plans[fn_index];
    let function_safe = function_constraints_safe(plan.function_constraints);
    let mut callee_incompatible = false;
    for (_, block) in plan.source.blocks.iter() {
        if let Some(Terminator::Return { value }) = &block.term {
            let compatible = plan.value(*value).is_some_and(|plan_value| {
                convention_value_plan_compatible(
                    decision.convention,
                    plan_value,
                    true,
                    function_safe,
                )
            });
            if !compatible {
                callee_incompatible = true;
                break;
            }
        }
    }
    let mut caller_incompatible = false;
    for call in calls.iter().filter(|call| call.callee == fn_index) {
        if let Some(result_value) = call.input.result {
            let compatible = plans[call.caller]
                .value(result_value)
                .is_some_and(|plan_value| {
                    call_result_plan_compatible(decision.convention, plan_value)
                });
            if !compatible {
                caller_incompatible = true;
                break;
            }
        }
    }
    if !callee_incompatible && !caller_incompatible {
        return decision;
    }
    let detail = if callee_incompatible && caller_incompatible {
        "callee result convention is incompatible with returned value plans and caller result value plans"
    } else if callee_incompatible {
        "callee result convention is incompatible with returned value plans"
    } else {
        "callee result convention is incompatible with caller result value plans"
    };
    let reason = FallbackReason::new(FallbackCode::CallConvention, detail);
    ConventionDecision {
        convention: Convention::Deopt,
        reason: SmolStr::from("result convention falls back to deopt for incompatible value plans"),
        rule: SmolStr::from("result-plan-incompatible-deopt"),
        cost: model.call_deopt,
        fallback: Some(FallbackPlan::deopt(reason)),
    }
}

fn validate_planning_conventions(
    plans: &[PlanFunction],
    calls: &[DerivedCall],
) -> Result<(), PlanError> {
    for call in calls {
        let callee_plan = &plans[call.callee];
        if call.input.result.is_none()
            && !matches!(
                callee_plan.result.convention,
                Convention::Value | Convention::Unique
            )
        {
            return Err(PlanError::new(
                Some(callee_plan.name.clone()),
                format!(
                    "input contract: call site {} has no caller result value, but the callee result convention {} requires a result slot to represent ownership and release semantics; set CallSiteInput.result to Some(value)",
                    call.site, callee_plan.result.convention
                ),
            ));
        }
        for (arg_index, arg) in call.input.args.iter().enumerate() {
            let Some(convention) = callee_plan.params.get(arg_index).map(|d| d.convention) else {
                continue;
            };
            let Some(plan_value) = plans[call.caller].value(*arg) else {
                return Err(PlanError::new(
                    Some(callee_plan.name.clone()),
                    format!(
                        "input contract: call site {} argument {arg_index} has no caller value plan",
                        call.site
                    ),
                ));
            };
            if !caller_arg_convention_compatible(convention, plan_value, call, arg_index) {
                return Err(PlanError::new(
                    Some(callee_plan.name.clone()),
                    format!(
                        "input contract: call site {} argument {arg_index} plan is incompatible with callee parameter convention {convention}",
                        call.site
                    ),
                ));
            }
        }
        if let Some(result_value) = call.input.result {
            let Some(plan_value) = plans[call.caller].value(result_value) else {
                return Err(PlanError::new(
                    Some(callee_plan.name.clone()),
                    format!(
                        "input contract: call site {} result value has no caller plan",
                        call.site
                    ),
                ));
            };
            if !call_result_plan_compatible(callee_plan.result.convention, plan_value) {
                return Err(PlanError::new(
                    Some(callee_plan.name.clone()),
                    format!(
                        "input contract: call site {} caller result plan is incompatible with callee result convention {}",
                        call.site, callee_plan.result.convention
                    ),
                ));
            }
        }
    }
    for plan in plans {
        let function_safe = function_constraints_safe(plan.function_constraints);
        for (param_index, param) in plan.source.params.iter().enumerate() {
            let Some(decision) = plan.params.get(param_index) else {
                continue;
            };
            let Some(plan_value) = plan.value(*param) else {
                continue;
            };
            if !convention_value_plan_compatible(
                decision.convention,
                plan_value,
                false,
                function_safe,
            ) {
                return Err(PlanError::new(
                    Some(plan.name.clone()),
                    format!(
                        "input contract: parameter {param_index} convention {} is incompatible with its callee value plan",
                        decision.convention
                    ),
                ));
            }
        }
        for (_, block) in plan.source.blocks.iter() {
            if let Some(Terminator::Return { value }) = &block.term {
                let Some(plan_value) = plan.value(*value) else {
                    continue;
                };
                if !convention_value_plan_compatible(
                    plan.result.convention,
                    plan_value,
                    true,
                    function_safe,
                ) {
                    return Err(PlanError::new(
                        Some(plan.name.clone()),
                        format!(
                            "input contract: result convention {} is incompatible with a returned value plan",
                            plan.result.convention
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}

fn apply_conventions(
    plan: &mut PlanFunction,
    params: Vec<ConventionDecision>,
    result: ConventionDecision,
) {
    plan.params = params.clone();
    plan.result = result.clone();
    let mut next_id = plan.decision_log.len() as DecisionId;
    for (index, decision) in params.into_iter().enumerate() {
        plan.decision_log.push(DecisionRecord {
            id: next_id,
            subject: DecisionSubject::Param(index),
            kind: DecisionKind::ParamConvention,
            rule: decision.rule.clone(),
            outcome: SmolStr::from(format!("{} cost={}", decision.convention, decision.cost)),
            detail: decision.reason.clone(),
            cost_units: Some(decision.cost),
            fallback: decision.fallback.clone(),
            fact_transitions: Vec::new(),
        });
        next_id += 1;
    }
    plan.decision_log.push(DecisionRecord {
        id: next_id,
        subject: DecisionSubject::Result,
        kind: DecisionKind::ResultConvention,
        rule: result.rule.clone(),
        outcome: SmolStr::from(format!("{} cost={}", result.convention, result.cost)),
        detail: result.reason.clone(),
        cost_units: Some(result.cost),
        fallback: result.fallback.clone(),
        fact_transitions: Vec::new(),
    });
}

fn recompute_function_stats(plan: &mut PlanFunction) {
    let mut stats = PlanStats {
        functions: 1,
        values: plan.values.len() as u32,
        decisions: plan.decision_log.len() as u32,
        guards: plan.guards.len() as u32,
        release_points: plan.release_points.len() as u32,
        preserved_release_points: plan
            .release_points
            .iter()
            .filter(|point| point.preserved)
            .count() as u32,
        ..PlanStats::default()
    };
    for block in &plan.blocks {
        for op in &block.ops {
            match op {
                PlanOp::Alias { .. } => stats.alias_ops += 1,
                PlanOp::RcShare { .. } => stats.rc_dup_ops += 1,
                PlanOp::Release { .. } => stats.rc_drop_ops += 1,
                PlanOp::ElideDrop { .. } => stats.elided_drops += 1,
                PlanOp::RegionReset { .. } => stats.region_reset_ops += 1,
                PlanOp::StaticEntryCopy { .. }
                | PlanOp::StaticShareMove { .. }
                | PlanOp::StaticShareCopy { .. }
                | PlanOp::ElideOwnershipProbe { .. }
                | PlanOp::StaticSetUnique { .. }
                | PlanOp::Source { .. }
                | PlanOp::Observe { .. } => {}
            }
        }
    }
    for value in &plan.values {
        match &value.strategy {
            StrategyPlan::Selected { strategy, .. } => match strategy {
                MemoryStrategy::Stack => stats.stack_values += 1,
                MemoryStrategy::Inline => stats.inline_values += 1,
                MemoryStrategy::Borrowed => stats.borrowed_values += 1,
                MemoryStrategy::Unique => stats.unique_values += 1,
                MemoryStrategy::Region(_) => stats.region_values += 1,
                MemoryStrategy::StaticOwned => stats.static_owned_values += 1,
                MemoryStrategy::ReferenceCounted => stats.reference_counted_values += 1,
            },
            StrategyPlan::RcFallback { .. } => {
                stats.rc_fallbacks += 1;
                stats.reference_counted_values += 1;
            }
            StrategyPlan::Deopt { .. } => {
                stats.deopts += 1;
                stats.deopt_values += 1;
            }
        }
        match &value.aggregate.usage {
            AggregateUsage::Destructure { .. } => stats.aggregate_destructures += 1,
            AggregateUsage::ReuseInPlace { .. } => stats.aggregate_reuses += 1,
            AggregateUsage::Deopt { .. } => stats.aggregate_deopts += 1,
            AggregateUsage::KeepValue => {}
        }
    }
    plan.stats = stats;
}

/// Plans one function with no direct call sites.
pub fn plan_function(
    function: &Function,
    metadata: &FunctionMetadata,
    model: &CostModel,
) -> Result<PlanFunction, PlanError> {
    let mut input = PlanInput::new();
    input.functions.push(FunctionInput::with_metadata(
        function.clone(),
        metadata.clone(),
    ));
    let module = plan_module(&input, model)?;
    Ok(module
        .functions
        .into_iter()
        .next()
        .expect("one function planned"))
}

/// Plans all functions and direct call sites in `input` under `model`.
pub fn plan_module(input: &PlanInput, model: &CostModel) -> Result<PlanModule, PlanError> {
    let analysis = analyze_input(input)?;
    let analyses = analysis.analyses;
    let derived_calls = analysis.derived_calls;
    let mut plans = Vec::with_capacity(input.functions.len());
    for (index, function_input) in input.functions.iter().enumerate() {
        let allow_static = input
            .calls
            .iter()
            .all(|call| call.caller != index && call.callee != index);
        plans.push(plan_function_core(
            index,
            function_input,
            &analyses[index],
            model,
            allow_static,
        )?);
    }
    // Give a callee a function region for region transfer when a direct caller can pass a
    // region-stored argument. If conventions later choose a non-Region convention, the trial
    // region is pruned as a trailing unused region.
    let mut needs_region = vec![false; plans.len()];
    for call in &derived_calls {
        for arg in &call.input.args {
            if let Some(plan_value) = plans[call.caller].value(*arg)
                && matches!(
                    plan_value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Region(_),
                        ..
                    }
                )
            {
                needs_region[call.callee] = true;
            }
        }
    }
    let mut trial_regions: Vec<(usize, RegionId)> = Vec::new();
    for (index, needed) in needs_region.into_iter().enumerate() {
        if needed {
            let plan = &mut plans[index];
            let before = plan.regions.len();
            let region = ensure_function_region(&mut plan.source, &mut plan.regions);
            if plan.regions.len() > before {
                trial_regions.push((index, region));
            }
        }
    }
    let mut callee_call_indices: Vec<Vec<usize>> = vec![Vec::new(); input.functions.len()];
    for (call_index, call) in derived_calls.iter().enumerate() {
        callee_call_indices[call.callee].push(call_index);
    }
    for fn_index in 0..plans.len() {
        let mut params = Vec::with_capacity(plans[fn_index].source.params.len());
        for param_index in 0..plans[fn_index].source.params.len() {
            let decision = decide_param_convention(
                fn_index,
                param_index,
                &plans,
                &analyses,
                &derived_calls,
                &callee_call_indices[fn_index],
                model,
            );
            params.push(make_param_convention_compatible(
                decision,
                fn_index,
                param_index,
                &plans,
                &derived_calls,
                &callee_call_indices[fn_index],
                model,
            ));
        }
        let result =
            decide_result_convention(fn_index, &plans, &input.functions[fn_index].metadata, model);
        let result =
            make_result_convention_compatible(result, fn_index, &plans, &derived_calls, model);
        let plan = &mut plans[fn_index];
        apply_conventions(plan, params, result);
        recompute_function_stats(plan);
    }
    validate_planning_conventions(&plans, &derived_calls)?;
    for (fn_index, region) in trial_regions {
        prune_unused_trailing_region(&mut plans[fn_index], region);
    }

    let mut call_plans = Vec::with_capacity(derived_calls.len());
    for call in &derived_calls {
        let callee_plan = &plans[call.callee];
        let caller_plan = &plans[call.caller];
        let arg_conventions = callee_plan.params.clone();
        let result_convention = Some(callee_plan.result.clone());
        let mut cost = 0u32;
        for decision in &arg_conventions {
            cost += decision.cost;
        }
        cost += callee_plan.result.cost;
        let mut release_sites = Vec::new();
        for arg in &call.input.args {
            release_sites.extend(release_sites_for(caller_plan, *arg));
        }
        release_sites.sort();
        release_sites.dedup();
        let any_deopt = arg_conventions
            .iter()
            .find(|decision| decision.convention == Convention::Deopt)
            .or_else(|| {
                (callee_plan.result.convention == Convention::Deopt).then_some(&callee_plan.result)
            });
        let any_rc = arg_conventions
            .iter()
            .find(|decision| decision.convention == Convention::ReferenceCounted)
            .or_else(|| {
                (callee_plan.result.convention == Convention::ReferenceCounted)
                    .then_some(&callee_plan.result)
            });
        let (specialization, fallback) = if let Some(decision) = any_deopt {
            let reason = decision
                .fallback
                .as_ref()
                .and_then(FallbackPlan::reason)
                .cloned()
                .unwrap_or_else(|| {
                    FallbackReason::new(FallbackCode::CallConvention, "callee convention is deopt")
                });
            (
                CallSpecialization::Deopt {
                    reason: reason.clone(),
                },
                FallbackPlan::deopt(reason),
            )
        } else if let Some(decision) = any_rc {
            let reason = decision
                .fallback
                .as_ref()
                .and_then(FallbackPlan::reason)
                .cloned()
                .unwrap_or_else(|| {
                    FallbackReason::new(
                        FallbackCode::CallConvention,
                        "callee convention keeps reference counting",
                    )
                });
            (
                CallSpecialization::RcFallback {
                    reason: reason.clone(),
                },
                FallbackPlan::rc(reason, release_sites),
            )
        } else {
            let region_params: Vec<usize> = arg_conventions
                .iter()
                .enumerate()
                .filter_map(|(index, decision)| {
                    matches!(decision.convention, Convention::Region(_)).then_some(index)
                })
                .collect();
            let unique_params: Vec<usize> = arg_conventions
                .iter()
                .enumerate()
                .filter_map(|(index, decision)| {
                    (decision.convention == Convention::Unique).then_some(index)
                })
                .collect();
            let borrowed_params: Vec<usize> = arg_conventions
                .iter()
                .enumerate()
                .filter_map(|(index, decision)| {
                    (decision.convention == Convention::Borrowed).then_some(index)
                })
                .collect();
            if !region_params.is_empty() {
                let reason = FallbackReason::new(
                    FallbackCode::CallConvention,
                    "if the region transfer call proof does not hold, use reference counting",
                );
                (
                    CallSpecialization::Region {
                        params: region_params,
                        proof: SmolStr::from(
                            "direct monomorphic call: region-stored arguments with total non-escaping call",
                        ),
                    },
                    FallbackPlan::rc(reason, release_sites),
                )
            } else if !unique_params.is_empty()
                || callee_plan.result.convention == Convention::Unique
            {
                let reason = FallbackReason::new(
                    FallbackCode::CallConvention,
                    "if the unique transfer call proof does not hold, use reference counting",
                );
                (
                    CallSpecialization::Unique {
                        params: unique_params,
                        result_unique: callee_plan.result.convention == Convention::Unique,
                        proof: SmolStr::from(
                            "direct monomorphic call: unique ownership transfer with total non-escaping call",
                        ),
                    },
                    FallbackPlan::rc(reason, release_sites),
                )
            } else if !borrowed_params.is_empty() {
                let reason = FallbackReason::new(
                    FallbackCode::CallConvention,
                    "if the borrow call proof does not hold, keep the original convention",
                );
                (
                    CallSpecialization::Borrowed {
                        params: borrowed_params,
                        proof: SmolStr::from(
                            "direct monomorphic call: read-only borrowed arguments with total non-escaping call",
                        ),
                    },
                    FallbackPlan::deopt(reason),
                )
            } else {
                (
                    CallSpecialization::None,
                    FallbackPlan::deopt(FallbackReason::new(
                        FallbackCode::PreserveOriginal,
                        "no specialization applied at this direct call",
                    )),
                )
            }
        };
        let mut decisions = Vec::new();
        for (arg_index, decision) in arg_conventions.iter().enumerate() {
            let record = DecisionRecord {
                id: decisions.len() as DecisionId,
                subject: DecisionSubject::CallArg {
                    call: call.site,
                    index: arg_index,
                },
                kind: DecisionKind::CallArgument,
                rule: decision.rule.clone(),
                outcome: SmolStr::from(format!("{} cost={}", decision.convention, decision.cost)),
                detail: decision.reason.clone(),
                cost_units: Some(decision.cost),
                fallback: decision.fallback.clone(),
                fact_transitions: Vec::new(),
            };
            decisions.push(record);
        }
        let result_decision = result_convention
            .as_ref()
            .expect("result convention present");
        decisions.push(DecisionRecord {
            id: decisions.len() as DecisionId,
            subject: DecisionSubject::CallResult { call: call.site },
            kind: DecisionKind::CallResult,
            rule: result_decision.rule.clone(),
            outcome: SmolStr::from(format!(
                "{} cost={}",
                result_decision.convention, result_decision.cost
            )),
            detail: result_decision.reason.clone(),
            cost_units: Some(result_decision.cost),
            fallback: result_decision.fallback.clone(),
            fact_transitions: Vec::new(),
        });
        call_plans.push(PlanCallPlan {
            site: call.site,
            caller: call.caller,
            callee: call.callee,
            block: call.input.block,
            args: call.input.args.clone(),
            arg_conventions,
            result: call.input.result,
            result_convention,
            may_fail: call.may_fail,
            may_suspend: call.may_suspend,
            host_interaction: call.host_interaction,
            escapes: call.escapes.clone(),
            callee_may_fail: callee_plan.function_constraints.may_fail,
            callee_may_suspend: callee_plan.function_constraints.may_suspend,
            callee_host_interaction: callee_plan.function_constraints.host_interaction,
            callee_has_with_release: callee_plan.function_constraints.has_with_release,
            may_fail_override: call.input.may_fail,
            may_suspend_override: call.input.may_suspend,
            escape_overrides: call.escape_overrides.clone(),
            specialization,
            cost,
            fallback: Some(fallback),
            decisions,
        });
    }

    let mut stats = PlanStats::default();
    for plan in &plans {
        stats.merge(plan.stats);
    }
    stats.call_sites = call_plans.len() as u32;
    stats.specialized_calls = call_plans
        .iter()
        .filter(|call| {
            matches!(
                call.specialization,
                CallSpecialization::Borrowed { .. }
                    | CallSpecialization::Unique { .. }
                    | CallSpecialization::Region { .. }
            )
        })
        .count() as u32;
    stats.call_fallbacks = call_plans
        .iter()
        .filter(|call| {
            matches!(
                call.specialization,
                CallSpecialization::RcFallback { .. } | CallSpecialization::Deopt { .. }
            )
        })
        .count() as u32;
    for call in &call_plans {
        stats.decisions += call.decisions.len() as u32;
    }
    Ok(PlanModule {
        functions: plans,
        calls: call_plans,
        stats,
    })
}

/// Builds a deterministic one-line summary of a plan for diagnostics and tests.
pub fn plan_summary(module: &PlanModule) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{}", module.stats.summary());
    out
}
