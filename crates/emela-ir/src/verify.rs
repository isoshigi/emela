//! The verifier of the fact-preserving SSA fragment.
//!
//! The verifier reports every violation it finds, not only the first. It checks:
//!
//! - the CFG: a defined entry block, defined branch targets, a terminator on every block, and
//!   no unreachable block;
//! - SSA: every value has one definition, and every use is dominated by its definition;
//! - branch arguments against the target block's parameters: equal types and representations,
//!   and argument facts that imply every parameter fact; the entry block has no parameters;
//! - types and representations: every instruction's operands and result (scalar operands must
//!   be scalar, array/string operands must be `Ref` or `Region`), and every fact's
//!   representation against its type;
//! - facts: ranges, size references, region references, row separation (effects and defects
//!   are different rows) and provenance (source availability and required derived provenance
//!   for representation conversions);
//! - guards: explicit pass and fail branches, Boolean scalar conditions, and a dominating
//!   guard proof for every partial read whose fail branch cannot reach the read;
//! - defect messages: message value operands are dominated and typed (a `String` value or the
//!   scalar `Int` pair of the structured `Array.set` message);
//! - observation order tokens: unique in a function, strictly increasing in a block, and
//!   strictly increasing from a block to every reachable block along non-back CFG edges;
//! - rewrite records: every fact of the replaced value has an explicit keep / kill / derive
//!   transition, keep requires an equal fact, kill requires a reason, derive requires a
//!   matching fact on the replacement and defined sources, the preserved-semantics claim must
//!   be complete, and the fallback must be stated.

use std::fmt;

use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::contracts::{contract, contract_for_op};
use crate::facts::*;
use crate::ir::*;

/// The category of a verifier error. Stable for tests and for future diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ErrorKind {
    /// The entry, a branch target or another block reference is not defined.
    UnknownBlock,
    /// A block has no terminator.
    MissingTerminator,
    /// A block is not reachable from the entry.
    UnreachableBlock,
    /// A value reference is not in the values arena.
    UnknownValue,
    /// A value in the values arena has no definition.
    UndefinedValue,
    /// A value is defined more than once.
    DuplicateDefinition,
    /// An instruction has a result where none is allowed or lacks a required result.
    InvalidInstruction,
    /// A constant is outside the domain of its type (an `Int` constant outside `i32`).
    InvalidConstant,
    /// A use is not dominated by the definition of its value.
    UseNotDominated,
    /// A branch passes the wrong number of arguments.
    BranchArity,
    /// A value has a type the operation or context does not accept.
    TypeMismatch,
    /// A representation disagrees with an instruction, conversion, fact or branch.
    ReprMismatch,
    /// A region fact names a region that is not in the function's region table.
    UnknownRegion,
    /// A range fact is on a value that is not `Int` or has invalid bounds.
    InvalidRange,
    /// A size fact is on a non-sized value, has a bad term or references an unavailable value.
    InvalidSizeFact,
    /// A branch argument's facts do not imply the facts claimed by the target block parameter.
    FactFlow,
    /// The entry block declares parameters although function entry supplies none.
    EntryBlockParameter,
    /// An instruction disagrees with its primitive contract's effects, ownership or result
    /// requirements.
    ContractViolation,
    /// A consumed value is used again on a path after its owner token was consumed.
    UseAfterConsume,
    /// An `ArrayGetProven` lacks an index range and array size fact proving the index in range.
    InvalidBoundsProof,
    /// Effects or defects facts violate type/repr consistency or another fact rule.
    FactIntegrity,
    /// A defect atom appears in an effects row, or an effect atom in a defects row.
    MixedFactRow,
    /// Provenance is wrong for the definition or has invalid sources or a missing rule.
    InvalidProvenance,
    /// An `ArrayGet` has no dominating guard terminator whose guard condition is on the pass
    /// branch and whose fail branch cannot reach the read.
    InvalidGuardProof,
    /// A guard terminator lacks its pass or fail branch.
    MissingGuardBranch,
    /// Two observation events or defect/fail points use the same order token.
    DuplicateOrderToken,
    /// Order tokens are not strictly increasing in execution order within a block.
    OrderTokenOrder,
    /// A rewrite record's values or old-fact snapshot do not match the function.
    StaleRewrite,
    /// A rewrite contract has an empty rule name.
    EmptyRuleName,
    /// A rewrite contract does not state its fallback.
    MissingFallback,
    /// A rewrite contract fails to preserve a required semantics obligation.
    UnsoundSemantics,
    /// A rewrite contract has two transitions for one fact kind.
    DuplicateFactTransition,
    /// A keep or kill transition names a fact that is not present on the replaced value.
    FactActionWithoutFact,
    /// A fact present on the replaced value has no keep / kill / derive transition.
    SilentFactLoss,
    /// A keep transition does not find the same fact on the replacement value.
    FactKeepMismatch,
    /// A value replacement tried to kill or derive its type or representation instead of
    /// keeping it; representation changes belong in an explicit conversion instruction.
    FactKeepRequired,
    /// A kill transition has an empty reason.
    FactKillWithoutReason,
    /// A derive transition has the wrong fact kind/value, an empty rule, or bad sources.
    FactDeriveInvalid,
    /// A non-owning alias instruction changes type/representation or invents an owning claim.
    InvalidAlias,
    /// A region reset names an invalid region or is placed outside its region scope.
    InvalidRegionReset,
    /// A direct call instruction has an invalid callee name or argument shape.
    InvalidDirectCall,
}

/// One violation reported by [`verify`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyError {
    pub function: SmolStr,
    pub block: Option<SmolStr>,
    pub kind: ErrorKind,
    pub message: String,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.block {
            Some(block) => write!(f, "fn {} [{}]: {}", self.function, block, self.message),
            None => write!(f, "fn {}: {}", self.function, self.message),
        }
    }
}

/// Checks a function and returns every error found.
pub fn verify(f: &Function) -> Result<(), Vec<VerifyError>> {
    let errors = verify_function(f);
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// Checks a function and returns all errors as a list.
pub fn verify_function(f: &Function) -> Vec<VerifyError> {
    Checker::new(f).run()
}

fn value_index(v: ValueId) -> usize {
    u32::from(v.into_raw()) as usize
}

fn block_index(b: BlockId) -> usize {
    u32::from(b.into_raw()) as usize
}

fn region_index(r: RegionId) -> usize {
    u32::from(r.into_raw()) as usize
}

fn value_exists_in(f: &Function, v: ValueId) -> bool {
    value_index(v) < f.values.len()
}

fn block_exists_in(f: &Function, b: BlockId) -> bool {
    block_index(b) < f.blocks.len()
}

fn region_exists_in(f: &Function, r: RegionId) -> bool {
    region_index(r) < f.regions.len()
}

fn value_name(f: &Function, v: ValueId) -> String {
    if value_exists_in(f, v) {
        format!("{}%{}", f.values[v].hint, value_index(v))
    } else {
        format!("%{}", value_index(v))
    }
}

fn block_name(f: &Function, b: BlockId) -> String {
    if block_exists_in(f, b) {
        format!("{}#{}", f.blocks[b].name, block_index(b))
    } else {
        format!("block#{}", block_index(b))
    }
}

fn repr_matches_type(ty: &Type, repr: Repr) -> bool {
    match repr {
        Repr::Scalar(Scalar::I32) => matches!(ty, Type::Int | Type::Bool),
        Repr::Scalar(Scalar::F64) => matches!(ty, Type::Float),
        Repr::InlineAggregate => matches!(ty, Type::Record(_)),
        Repr::Box | Repr::Ref | Repr::Region => true,
    }
}

fn natural_scalar_repr(ty: &Type) -> Option<Repr> {
    match ty {
        Type::Int | Type::Bool => Some(Repr::Scalar(Scalar::I32)),
        Type::Float => Some(Repr::Scalar(Scalar::F64)),
        _ => None,
    }
}

fn ownership_implies(arg: Ownership, param: Ownership) -> bool {
    arg == param
        || (matches!(arg, Ownership::Unique | Ownership::Shared) && param == Ownership::Owned)
}

fn ownership_owns_reference(ownership: Option<Ownership>) -> bool {
    matches!(
        ownership,
        Some(Ownership::Owned | Ownership::Unique | Ownership::Shared)
    )
}

fn is_fresh_allocation_op(op: &InstOp) -> bool {
    matches!(
        op,
        InstOp::ArrayRepeat { .. }
            | InstOp::ArrayFromList { .. }
            | InstOp::StringAppend { .. }
            | InstOp::ArraySetCopy { .. }
    )
}

fn row_contains(outer: &Row, inner: &Row) -> bool {
    inner
        .atoms()
        .iter()
        .all(|atom| outer.atoms().contains(atom))
}

fn map_size_term(term: &SizeTerm, target_params: &[ValueId], branch_args: &[ValueId]) -> SizeTerm {
    let map = |v: ValueId| {
        target_params
            .iter()
            .position(|p| *p == v)
            .and_then(|i| branch_args.get(i).copied())
            .unwrap_or(v)
    };
    match term {
        SizeTerm::Const(c) => SizeTerm::Const(*c),
        SizeTerm::Length(v) => SizeTerm::Length(map(*v)),
        SizeTerm::Int(v) => SizeTerm::Int(map(*v)),
    }
}

/// Facts a branch argument establishes must imply the facts the target block parameter
/// claims. Absence of a parameter fact is weakening to unknown; creating a fact the argument
/// does not establish, or changing it to a stronger or contradictory value, is rejected.
fn fact_flow_problems(
    arg: &Facts,
    param: &Facts,
    target_params: &[ValueId],
    branch_args: &[ValueId],
) -> Vec<(FactKind, String)> {
    let mut problems = Vec::new();
    if let Some(p) = param.ownership {
        match arg.ownership {
            Some(a) if ownership_implies(a, p) => {}
            Some(a) => problems.push((
                FactKind::Ownership,
                format!("argument ownership {a:?} does not imply parameter ownership {p:?}"),
            )),
            None => problems.push((
                FactKind::Ownership,
                format!("argument has no ownership fact but parameter claims {p:?}"),
            )),
        }
    }
    if let Some(p) = param.region {
        match arg.region {
            Some(a) if a == p => {}
            Some(a) => problems.push((
                FactKind::Region,
                format!("argument region #{a:?} differs from parameter region #{p:?}"),
            )),
            None => problems.push((
                FactKind::Region,
                format!("argument has no region fact but parameter claims #{p:?}"),
            )),
        }
    }
    if let Some(p) = param.range {
        match arg.range {
            Some(a) if p.lo <= a.lo && a.hi <= p.hi => {}
            Some(a) => problems.push((
                FactKind::Range,
                format!(
                    "argument range [{}..{}] is not contained in parameter range [{}..{}]",
                    a.lo, a.hi, p.lo, p.hi
                ),
            )),
            None => problems.push((
                FactKind::Range,
                format!(
                    "argument has no range fact but parameter claims [{}..{}]",
                    p.lo, p.hi
                ),
            )),
        }
    }
    for sf in &param.sizes {
        let mapped = SizeFact {
            relation: sf.relation,
            other: map_size_term(&sf.other, target_params, branch_args),
        };
        if !arg.sizes.contains(&mapped) {
            problems.push((
                FactKind::Size,
                format!(
                    "parameter size fact {sf:?} (mapped to {mapped:?} on this edge) is not established by the argument"
                ),
            ));
        }
    }
    if let Some(p) = &param.element_layout
        && arg.element_layout.as_ref() != Some(p)
    {
        problems.push((
            FactKind::ElementLayout,
            format!(
                "parameter element layout {p:?} is not established by the argument layout {:?}",
                arg.element_layout
            ),
        ));
    }
    if let Some(p) = &param.effects {
        match &arg.effects {
            Some(a) if row_contains(p, a) => {}
            Some(a) => problems.push((
                FactKind::Effects,
                format!(
                    "argument effects row {:?} is not a subset of parameter effects row {:?}",
                    a.atoms(),
                    p.atoms()
                ),
            )),
            None => problems.push((
                FactKind::Effects,
                "argument has no effects fact but parameter claims a known effects row".into(),
            )),
        }
    }
    if let Some(p) = &param.defects {
        match &arg.defects {
            Some(a) if row_contains(p, a) => {}
            Some(a) => problems.push((
                FactKind::Defects,
                format!(
                    "argument defects row {:?} is not a subset of parameter defects row {:?}",
                    a.atoms(),
                    p.atoms()
                ),
            )),
            None => problems.push((
                FactKind::Defects,
                "argument has no defects fact but parameter claims a known defects row".into(),
            )),
        }
    }
    problems
}

struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new(len: usize) -> Self {
        UnionFind {
            parent: (0..len).collect(),
        }
    }

    fn find(&mut self, mut node: usize) -> usize {
        while self.parent[node] != node {
            self.parent[node] = self.parent[self.parent[node]];
            node = self.parent[node];
        }
        node
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[rb] = ra;
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DefSite {
    Param,
    BlockParam(BlockId),
    Inst { block: BlockId, inst: usize },
}

#[derive(Debug, Clone, Copy)]
enum UsePoint {
    /// A fact on a function parameter; only other parameters are available.
    Params,
    /// A fact on a block parameter, evaluated at block entry.
    BlockEntry(BlockId),
    /// An instruction operand or result fact, evaluated just before the instruction.
    Inst { block: BlockId, inst: usize },
    /// A terminator operand or branch argument, evaluated at the end of the block.
    Term(BlockId),
}

struct Checker<'a> {
    f: &'a Function,
    errors: Vec<VerifyError>,
    defs: Vec<Option<DefSite>>,
    reachable: Vec<bool>,
    dom: Vec<FxHashSet<BlockId>>,
    /// Direct CFG successors indexed by block.
    succ: Vec<Vec<BlockId>>,
    /// Guard candidates: condition -> (guard block, pass target, fail target).
    guard_conds: FxHashMap<ValueId, Vec<(BlockId, BlockId, BlockId)>>,
    order_seen: FxHashMap<OrderToken, String>,
}

impl<'a> Checker<'a> {
    fn new(f: &'a Function) -> Self {
        Checker {
            f,
            errors: Vec::new(),
            defs: Vec::new(),
            reachable: Vec::new(),
            dom: Vec::new(),
            succ: Vec::new(),
            guard_conds: FxHashMap::default(),
            order_seen: FxHashMap::default(),
        }
    }

    fn error(&mut self, block: Option<BlockId>, kind: ErrorKind, message: String) {
        let block = block.map(|b| {
            if block_exists_in(self.f, b) {
                SmolStr::from(block_name(self.f, b))
            } else {
                SmolStr::from(format!("block#{}", block_index(b)))
            }
        });
        self.errors.push(VerifyError {
            function: self.f.name.clone(),
            block,
            kind,
            message,
        });
    }

    fn run(mut self) -> Vec<VerifyError> {
        let f = self.f;
        let nblocks = f.blocks.len();
        self.defs = vec![None; f.values.len()];

        if !block_exists_in(f, f.entry) {
            self.error(
                None,
                ErrorKind::UnknownBlock,
                format!("entry block {} is not defined", block_name(f, f.entry)),
            );
        } else if !f.blocks[f.entry].params.is_empty() {
            self.error(
                Some(f.entry),
                ErrorKind::EntryBlockParameter,
                format!(
                    "entry block {} declares {} parameter(s), but function entry supplies none",
                    block_name(f, f.entry),
                    f.blocks[f.entry].params.len()
                ),
            );
        }

        // 1. Collect definitions and check that every value has one.
        let mut params = f.params.clone();
        for (i, p) in params.drain(..).enumerate() {
            self.record_def(p, DefSite::Param, None, &format!("function parameter {i}"));
        }
        for (bid, block) in f.blocks.iter() {
            for (pi, &p) in block.params.iter().enumerate() {
                self.record_def(
                    p,
                    DefSite::BlockParam(bid),
                    Some(bid),
                    &format!("block parameter {pi}"),
                );
            }
            for (ii, inst) in block.insts.iter().enumerate() {
                if let Some(v) = inst.result {
                    self.record_def(
                        v,
                        DefSite::Inst {
                            block: bid,
                            inst: ii,
                        },
                        Some(bid),
                        &format!("instruction {ii} result"),
                    );
                }
            }
        }
        for (v, _) in f.values.iter() {
            if self.defs[value_index(v)].is_none() {
                self.error(
                    None,
                    ErrorKind::UndefinedValue,
                    format!(
                        "value {} is allocated in the values arena but is never defined",
                        value_name(f, v)
                    ),
                );
            }
        }

        // 2. Collect CFG edges and basic terminator structure.
        let mut succ: Vec<Vec<BlockId>> = vec![Vec::new(); nblocks];
        let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); nblocks];
        for (bid, block) in f.blocks.iter() {
            let Some(term) = &block.term else {
                self.error(
                    Some(bid),
                    ErrorKind::MissingTerminator,
                    "block has no terminator".into(),
                );
                continue;
            };
            match term {
                Terminator::Br(branch) => {
                    self.register_branch(bid, branch, &mut succ, &mut preds);
                }
                Terminator::CondBr {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    self.register_branch(bid, then_branch, &mut succ, &mut preds);
                    self.register_branch(bid, else_branch, &mut succ, &mut preds);
                }
                Terminator::Guard { cond, pass, fail } => {
                    if pass.is_none() {
                        self.error(
                            Some(bid),
                            ErrorKind::MissingGuardBranch,
                            format!("guard on {} has no pass branch", value_name(f, *cond)),
                        );
                    }
                    if fail.is_none() {
                        self.error(
                            Some(bid),
                            ErrorKind::MissingGuardBranch,
                            format!("guard on {} has no fail branch", value_name(f, *cond)),
                        );
                    }
                    if let Some(branch) = pass {
                        self.register_branch(bid, branch, &mut succ, &mut preds);
                    }
                    if let Some(branch) = fail {
                        self.register_branch(bid, branch, &mut succ, &mut preds);
                    }
                }
                Terminator::Defect(_)
                | Terminator::Fail { .. }
                | Terminator::Return { .. }
                | Terminator::Unreachable => {}
            }
        }

        self.succ = succ.clone();

        // 3. Reachability.
        let mut reachable = vec![false; nblocks];
        if block_exists_in(f, f.entry) {
            let mut stack = vec![f.entry];
            reachable[block_index(f.entry)] = true;
            while let Some(b) = stack.pop() {
                for &next in &succ[block_index(b)] {
                    let ni = block_index(next);
                    if !reachable[ni] {
                        reachable[ni] = true;
                        stack.push(next);
                    }
                }
            }
        }
        for (bid, _) in f.blocks.iter() {
            if !reachable[block_index(bid)] {
                self.error(
                    Some(bid),
                    ErrorKind::UnreachableBlock,
                    "block is not reachable from the entry block".into(),
                );
            }
        }
        self.reachable = reachable;

        // 4. Dominance on the reachable CFG.
        let all_reachable: FxHashSet<BlockId> = f
            .blocks
            .iter()
            .map(|(bid, _)| bid)
            .filter(|bid| self.reachable[block_index(*bid)])
            .collect();
        let mut dom: Vec<FxHashSet<BlockId>> = vec![FxHashSet::default(); nblocks];
        for (bid, _) in f.blocks.iter() {
            if !self.reachable[block_index(bid)] {
                continue;
            }
            if bid == f.entry {
                dom[block_index(bid)].insert(bid);
            } else {
                dom[block_index(bid)] = all_reachable.clone();
            }
        }
        loop {
            let mut changed = false;
            for (bid, _) in f.blocks.iter() {
                if bid == f.entry || !self.reachable[block_index(bid)] {
                    continue;
                }
                let live_preds: Vec<BlockId> = preds[block_index(bid)]
                    .iter()
                    .copied()
                    .filter(|p| self.reachable[block_index(*p)])
                    .collect();
                let mut next = if live_preds.is_empty() {
                    FxHashSet::default()
                } else {
                    let mut set = dom[block_index(live_preds[0])].clone();
                    for p in &live_preds[1..] {
                        let pd = &dom[block_index(*p)];
                        set.retain(|x| pd.contains(x));
                    }
                    set
                };
                next.insert(bid);
                if next != dom[block_index(bid)] {
                    dom[block_index(bid)] = next;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        self.dom = dom;

        // 5. Guard candidates for explicit guard proof checks.
        for (bid, block) in f.blocks.iter() {
            if let Some(Terminator::Guard {
                cond,
                pass: Some(pass),
                fail: Some(fail),
            }) = &block.term
                && block_exists_in(f, pass.target)
                && block_exists_in(f, fail.target)
            {
                self.guard_conds
                    .entry(*cond)
                    .or_default()
                    .push((bid, pass.target, fail.target));
            }
        }

        // 6. Fact, instruction, terminator, order and rewrite checks.
        self.check_all_value_facts();
        self.check_instructions();
        self.check_terminators();
        self.check_region_resets();
        self.check_order_tokens();
        self.check_consumption();
        self.check_static_pure_data();
        for record in &f.rewrites {
            self.errors.extend(check_rewrite_record(f, record));
        }

        self.errors
    }

    fn record_def(&mut self, v: ValueId, site: DefSite, block: Option<BlockId>, what: &str) {
        if !value_exists_in(self.f, v) {
            self.error(
                block,
                ErrorKind::UnknownValue,
                format!(
                    "{what} refers to {} which is not in the values arena",
                    value_name(self.f, v)
                ),
            );
            return;
        }
        let i = value_index(v);
        if self.defs[i].is_some() {
            self.error(
                block,
                ErrorKind::DuplicateDefinition,
                format!("value {} is defined more than once", value_name(self.f, v)),
            );
        } else {
            self.defs[i] = Some(site);
        }
    }

    fn register_branch(
        &mut self,
        from: BlockId,
        branch: &Branch,
        succ: &mut [Vec<BlockId>],
        preds: &mut [Vec<BlockId>],
    ) {
        if !block_exists_in(self.f, branch.target) {
            self.error(
                Some(from),
                ErrorKind::UnknownBlock,
                format!(
                    "branch targets {} which is not defined",
                    block_name(self.f, branch.target)
                ),
            );
            return;
        }
        succ[block_index(from)].push(branch.target);
        preds[block_index(branch.target)].push(from);
    }

    fn is_reachable(&self, b: BlockId) -> bool {
        block_exists_in(self.f, b) && self.reachable[block_index(b)]
    }

    fn dominates(&self, a: BlockId, b: BlockId) -> bool {
        a == b || (block_exists_in(self.f, b) && self.dom[block_index(b)].contains(&a))
    }

    /// Whether `to` is reachable from `from` without entering `avoid` on the way. Reaching
    /// `avoid` re-executes the guard block (for example a loop back edge that re-evaluates the
    /// guard), so it does not prove the read on the failed edge reaches it.
    fn can_reach_avoiding(&self, from: BlockId, to: BlockId, avoid: BlockId) -> bool {
        if !block_exists_in(self.f, from)
            || !block_exists_in(self.f, to)
            || !block_exists_in(self.f, avoid)
            || from == avoid
        {
            return false;
        }
        if from == to {
            return true;
        }
        let mut seen = vec![false; self.f.blocks.len()];
        let mut stack = vec![from];
        seen[block_index(from)] = true;
        while let Some(b) = stack.pop() {
            for &next in &self.succ[block_index(b)] {
                if next == avoid || !block_exists_in(self.f, next) {
                    continue;
                }
                if next == to {
                    return true;
                }
                let ni = block_index(next);
                if !seen[ni] {
                    seen[ni] = true;
                    stack.push(next);
                }
            }
        }
        false
    }

    fn available_at(&self, v: ValueId, point: UsePoint) -> bool {
        if !value_exists_in(self.f, v) {
            return false;
        }
        let Some(def) = self.defs.get(value_index(v)).copied().flatten() else {
            // An undefined value already has its own error; do not add dominance noise.
            return true;
        };
        match point {
            UsePoint::Params => matches!(def, DefSite::Param),
            UsePoint::BlockEntry(block) => {
                if !self.is_reachable(block) {
                    return true;
                }
                match def {
                    DefSite::Param => true,
                    DefSite::BlockParam(b) => b == block || self.dominates(b, block),
                    DefSite::Inst { block: b, .. } => b != block && self.dominates(b, block),
                }
            }
            UsePoint::Inst { block, inst } => {
                if !self.is_reachable(block) {
                    return true;
                }
                match def {
                    DefSite::Param => true,
                    DefSite::BlockParam(b) => b == block || self.dominates(b, block),
                    DefSite::Inst { block: b, inst: i } => {
                        if b == block {
                            i < inst
                        } else {
                            self.dominates(b, block)
                        }
                    }
                }
            }
            UsePoint::Term(block) => {
                if !self.is_reachable(block) {
                    return true;
                }
                match def {
                    DefSite::Param => true,
                    DefSite::BlockParam(b) => b == block || self.dominates(b, block),
                    DefSite::Inst { block: b, .. } => b == block || self.dominates(b, block),
                }
            }
        }
    }

    fn fact_use_point(&self, v: ValueId) -> UsePoint {
        match self.defs.get(value_index(v)).copied().flatten() {
            Some(DefSite::Param) => UsePoint::Params,
            Some(DefSite::BlockParam(b)) => UsePoint::BlockEntry(b),
            Some(DefSite::Inst { block, inst }) => UsePoint::Inst { block, inst },
            None => UsePoint::Params,
        }
    }

    fn use_value(
        &mut self,
        v: ValueId,
        point: UsePoint,
        block: Option<BlockId>,
        what: &str,
    ) -> Option<ValueId> {
        if !value_exists_in(self.f, v) {
            self.error(
                block,
                ErrorKind::UnknownValue,
                format!(
                    "{what} uses {} which is not in the values arena",
                    value_name(self.f, v)
                ),
            );
            return None;
        }
        if !self.available_at(v, point) {
            self.error(
                block,
                ErrorKind::UseNotDominated,
                format!(
                    "{what} uses {} before its definition or outside the scope where its definition dominates",
                    value_name(self.f, v)
                ),
            );
        }
        Some(v)
    }

    fn check_all_value_facts(&mut self) {
        let ids: Vec<ValueId> = self.f.values.iter().map(|(id, _)| id).collect();
        for id in ids {
            let facts = self.f.values[id].facts.clone();
            self.check_fact_integrity(id, &facts);
        }
    }

    fn check_fact_integrity(&mut self, vid: ValueId, facts: &Facts) {
        let f = self.f;
        let point = self.fact_use_point(vid);

        if !repr_matches_type(&facts.ty, facts.repr) {
            self.error(
                None,
                ErrorKind::FactIntegrity,
                format!(
                    "value {} has type {} incompatible with representation {}",
                    value_name(f, vid),
                    facts.ty,
                    facts.repr
                ),
            );
        }

        if let Some(region) = facts.region
            && !region_exists_in(f, region)
        {
            self.error(
                None,
                ErrorKind::UnknownRegion,
                format!(
                    "value {} refers to region #{} which is not in the region table",
                    value_name(f, vid),
                    region_index(region)
                ),
            );
        }

        if let Some(range) = facts.range {
            if !facts.ty.is_integer() {
                self.error(
                    None,
                    ErrorKind::InvalidRange,
                    format!(
                        "value {} has type {} but carries an integer range fact",
                        value_name(f, vid),
                        facts.ty
                    ),
                );
            } else if range.lo > range.hi
                || range.lo < i32::MIN as i128
                || range.hi > i32::MAX as i128
            {
                self.error(
                    None,
                    ErrorKind::InvalidRange,
                    format!(
                        "value {} has an invalid Int range [{} .. {}]",
                        value_name(f, vid),
                        range.lo,
                        range.hi
                    ),
                );
            }
        }

        if !facts.sizes.is_empty() {
            if !facts.ty.is_sized() {
                self.error(
                    None,
                    ErrorKind::InvalidSizeFact,
                    format!(
                        "value {} has type {} but carries a size fact",
                        value_name(f, vid),
                        facts.ty
                    ),
                );
            }
            for size in &facts.sizes {
                let _ok = match &size.other {
                    SizeTerm::Const(_) => true,
                    SizeTerm::Length(src) => {
                        if !value_exists_in(f, *src) {
                            self.error(
                                None,
                                ErrorKind::InvalidSizeFact,
                                format!(
                                    "size fact of {} refers to missing length source {}",
                                    value_name(f, vid),
                                    value_name(f, *src)
                                ),
                            );
                            false
                        } else if *src == vid {
                            self.error(
                                None,
                                ErrorKind::InvalidSizeFact,
                                format!(
                                    "size fact of {} refers to the value itself",
                                    value_name(f, vid)
                                ),
                            );
                            false
                        } else if !f.values[*src].facts.ty.is_sized() {
                            self.error(
                                None,
                                ErrorKind::InvalidSizeFact,
                                format!(
                                    "size fact of {} uses {} of non-sized type {} as a length",
                                    value_name(f, vid),
                                    value_name(f, *src),
                                    f.values[*src].facts.ty
                                ),
                            );
                            false
                        } else if !self.available_at(*src, point) {
                            self.error(
                                None,
                                ErrorKind::InvalidSizeFact,
                                format!(
                                    "size fact of {} uses length source {} which is not available at its definition",
                                    value_name(f, vid),
                                    value_name(f, *src)
                                ),
                            );
                            false
                        } else {
                            true
                        }
                    }
                    SizeTerm::Int(src) => {
                        if !value_exists_in(f, *src) {
                            self.error(
                                None,
                                ErrorKind::InvalidSizeFact,
                                format!(
                                    "size fact of {} refers to missing integer source {}",
                                    value_name(f, vid),
                                    value_name(f, *src)
                                ),
                            );
                            false
                        } else if *src == vid {
                            self.error(
                                None,
                                ErrorKind::InvalidSizeFact,
                                format!(
                                    "size fact of {} refers to the value itself",
                                    value_name(f, vid)
                                ),
                            );
                            false
                        } else if !f.values[*src].facts.ty.is_integer() {
                            self.error(
                                None,
                                ErrorKind::InvalidSizeFact,
                                format!(
                                    "size fact of {} uses {} of type {} as an integer term",
                                    value_name(f, vid),
                                    value_name(f, *src),
                                    f.values[*src].facts.ty
                                ),
                            );
                            false
                        } else if !self.available_at(*src, point) {
                            self.error(
                                None,
                                ErrorKind::InvalidSizeFact,
                                format!(
                                    "size fact of {} uses integer source {} which is not available at its definition",
                                    value_name(f, vid),
                                    value_name(f, *src)
                                ),
                            );
                            false
                        } else {
                            true
                        }
                    }
                };
            }
        }

        if let Some(layout) = &facts.element_layout {
            match &facts.ty {
                Type::Array(elem) => match layout {
                    ArrayElementLayout::Word => {}
                    ArrayElementLayout::InlineAggregate { fields } => match &**elem {
                        Type::Record(field_tys) => {
                            if fields.len() != field_tys.len() {
                                self.error(
                                    None,
                                    ErrorKind::FactIntegrity,
                                    format!(
                                        "value {} has inline aggregate layout with {} fields, but its element type has {} fields",
                                        value_name(f, vid),
                                        fields.len(),
                                        field_tys.len()
                                    ),
                                );
                            } else {
                                for (i, (repr, ty)) in fields.iter().zip(field_tys).enumerate() {
                                    if !repr_matches_type(ty, *repr) {
                                        self.error(
                                            None,
                                            ErrorKind::FactIntegrity,
                                            format!(
                                                "value {} inline aggregate field {i} has representation {repr} incompatible with field type {ty}",
                                                value_name(f, vid)
                                            ),
                                        );
                                    }
                                }
                            }
                        }
                        other => self.error(
                            None,
                            ErrorKind::FactIntegrity,
                            format!(
                                "value {} has inline aggregate element layout but its element type is {other}, not Record",
                                value_name(f, vid)
                            ),
                        ),
                    },
                },
                other => self.error(
                    None,
                    ErrorKind::FactIntegrity,
                    format!(
                        "value {} has an element layout fact but its type is {other}, not Array",
                        value_name(f, vid)
                    ),
                ),
            }
        }

        if let Some(row) = &facts.effects
            && let Some(defect) = row.first_defect()
        {
            self.error(
                None,
                ErrorKind::MixedFactRow,
                format!(
                    "effects row of {} contains defect {defect}; defects belong in the separate defects row",
                    value_name(f, vid)
                ),
            );
        }
        if let Some(row) = &facts.defects
            && let Some(effect) = row.first_effect()
        {
            self.error(
                None,
                ErrorKind::MixedFactRow,
                format!(
                    "defects row of {} contains effect {effect}; effects belong in the separate effects row",
                    value_name(f, vid)
                ),
            );
        }

        let site = self.defs.get(value_index(vid)).copied().flatten();
        match site {
            Some(DefSite::Param) | Some(DefSite::BlockParam(_)) => {
                if !matches!(facts.provenance, Provenance::Parameter) {
                    self.error(
                        None,
                        ErrorKind::InvalidProvenance,
                        format!(
                            "parameter value {} must have Parameter provenance",
                            value_name(f, vid)
                        ),
                    );
                }
            }
            Some(DefSite::Inst { .. }) => match &facts.provenance {
                Provenance::Parameter => self.error(
                    None,
                    ErrorKind::InvalidProvenance,
                    format!(
                        "instruction result {} cannot have Parameter provenance",
                        value_name(f, vid)
                    ),
                ),
                Provenance::Instruction => {}
                Provenance::Derived { rule, sources } => {
                    self.check_derived_provenance(vid, rule, sources, point);
                }
            },
            None => {}
        }
    }

    fn check_derived_provenance(
        &mut self,
        vid: ValueId,
        rule: &SmolStr,
        sources: &[ValueId],
        point: UsePoint,
    ) {
        let f = self.f;
        if rule.trim().is_empty() {
            self.error(
                None,
                ErrorKind::InvalidProvenance,
                format!(
                    "derived provenance of {} has an empty rule",
                    value_name(f, vid)
                ),
            );
        }
        if sources.is_empty() {
            self.error(
                None,
                ErrorKind::InvalidProvenance,
                format!(
                    "derived provenance of {} has no source values",
                    value_name(f, vid)
                ),
            );
        }
        for &src in sources {
            if !value_exists_in(f, src) {
                self.error(
                    None,
                    ErrorKind::InvalidProvenance,
                    format!(
                        "derived provenance of {} cites missing value {}",
                        value_name(f, vid),
                        value_name(f, src)
                    ),
                );
                continue;
            }
            if src == vid {
                self.error(
                    None,
                    ErrorKind::InvalidProvenance,
                    format!(
                        "derived provenance of {} cites the value itself",
                        value_name(f, vid)
                    ),
                );
                continue;
            }
            if !self.available_at(src, point) {
                self.error(
                    None,
                    ErrorKind::InvalidProvenance,
                    format!(
                        "derived provenance of {} cites {} which is not available at its definition",
                        value_name(f, vid),
                        value_name(f, src)
                    ),
                );
            }
        }
    }

    fn require_result(
        &mut self,
        result: Option<ValueId>,
        block: BlockId,
        what: &str,
    ) -> Option<ValueId> {
        if result.is_none() {
            self.error(
                Some(block),
                ErrorKind::InvalidInstruction,
                format!("{what} must define a result value"),
            );
        }
        result
    }

    fn check_result(
        &mut self,
        result: Option<ValueId>,
        block: BlockId,
        expected_ty: &Type,
        expected_repr: Option<Repr>,
    ) {
        let Some(v) = result else {
            return;
        };
        if !value_exists_in(self.f, v) {
            return;
        }
        let facts = self.f.values[v].facts.clone();
        if facts.ty != *expected_ty {
            self.error(
                Some(block),
                ErrorKind::TypeMismatch,
                format!(
                    "result {} has type {}, expected {expected_ty}",
                    value_name(self.f, v),
                    facts.ty
                ),
            );
        }
        if let Some(repr) = expected_repr
            && facts.repr != repr
        {
            self.error(
                Some(block),
                ErrorKind::ReprMismatch,
                format!(
                    "result {} has representation {}, expected {repr}",
                    value_name(self.f, v),
                    facts.repr
                ),
            );
        }
    }

    fn use_typed_repr(
        &mut self,
        v: ValueId,
        point: UsePoint,
        block: BlockId,
        what: &str,
        expected_ty: &Type,
        expected_repr: Repr,
    ) -> Option<ValueId> {
        let v = self.use_value(v, point, Some(block), what)?;
        let facts = self.f.values[v].facts.clone();
        if facts.ty != *expected_ty {
            self.error(
                Some(block),
                ErrorKind::TypeMismatch,
                format!(
                    "{what}: expected operand type {expected_ty}, found {} on {}",
                    facts.ty,
                    value_name(self.f, v)
                ),
            );
        }
        if facts.repr != expected_repr {
            self.error(
                Some(block),
                ErrorKind::ReprMismatch,
                format!(
                    "{what}: expected operand representation {expected_repr}, found {} on {}",
                    facts.repr,
                    value_name(self.f, v)
                ),
            );
        }
        Some(v)
    }

    fn result_facts(&self, result: Option<ValueId>) -> Option<Facts> {
        result
            .filter(|v| value_exists_in(self.f, *v))
            .map(|v| self.f.values[v].facts.clone())
    }

    fn use_value_typed(
        &mut self,
        v: ValueId,
        point: UsePoint,
        block: BlockId,
        what: &str,
        expected_ty: &Type,
    ) -> Option<(ValueId, Facts)> {
        let v = self.use_value(v, point, Some(block), what)?;
        let facts = self.f.values[v].facts.clone();
        if facts.ty != *expected_ty {
            self.error(
                Some(block),
                ErrorKind::TypeMismatch,
                format!(
                    "{what}: expected type {expected_ty}, found {} on {}",
                    facts.ty,
                    value_name(self.f, v)
                ),
            );
        }
        Some((v, facts))
    }

    fn use_array_operand(
        &mut self,
        v: ValueId,
        point: UsePoint,
        block: BlockId,
        what: &str,
    ) -> Option<(ValueId, Type, Facts)> {
        let v = self.use_value(v, point, Some(block), what)?;
        let facts = self.f.values[v].facts.clone();
        match &facts.ty {
            Type::Array(elem) => {
                if !matches!(facts.repr, Repr::Ref | Repr::Region) {
                    self.error(
                        Some(block),
                        ErrorKind::ReprMismatch,
                        format!(
                            "{what} must have representation Ref or Region, found {} on {}",
                            facts.repr,
                            value_name(self.f, v)
                        ),
                    );
                }
                Some((v, (**elem).clone(), facts))
            }
            other => {
                self.error(
                    Some(block),
                    ErrorKind::TypeMismatch,
                    format!(
                        "{what} requires an Array value, found {} of type {other}",
                        value_name(self.f, v)
                    ),
                );
                None
            }
        }
    }

    fn use_string_operand(
        &mut self,
        v: ValueId,
        point: UsePoint,
        block: BlockId,
        what: &str,
    ) -> Option<ValueId> {
        let v = self.use_value(v, point, Some(block), what)?;
        let facts = self.f.values[v].facts.clone();
        if facts.ty != Type::String {
            self.error(
                Some(block),
                ErrorKind::TypeMismatch,
                format!(
                    "{what} requires a String, found {} of type {}",
                    value_name(self.f, v),
                    facts.ty
                ),
            );
        } else if !matches!(facts.repr, Repr::Ref | Repr::Region) {
            self.error(
                Some(block),
                ErrorKind::ReprMismatch,
                format!(
                    "{what} must have representation Ref or Region, found {} on {}",
                    facts.repr,
                    value_name(self.f, v)
                ),
            );
        }
        Some(v)
    }

    fn check_guard_exists(&mut self, guard: ValueId, point: UsePoint, block: BlockId, what: &str) {
        self.use_typed_repr(
            guard,
            point,
            block,
            what,
            &Type::Bool,
            Repr::Scalar(Scalar::I32),
        );
    }

    fn check_guard_dominates(&mut self, guard: ValueId, block: BlockId, what: &str) {
        if value_exists_in(self.f, guard) && !self.has_dominating_guard(guard, block) {
            self.error(
                Some(block),
                ErrorKind::InvalidGuardProof,
                format!(
                    "{what} guard {} is not the condition of a dominating Guard terminator on its pass branch",
                    value_name(self.f, guard)
                ),
            );
        }
    }

    fn check_bounds_proof(&mut self, block: BlockId, array: ValueId, index: ValueId) {
        if !value_exists_in(self.f, array) || !value_exists_in(self.f, index) {
            return;
        }
        let index_facts = self.f.values[index].facts.clone();
        let array_facts = self.f.values[array].facts.clone();
        let Some(range) = index_facts.range else {
            self.error(
                Some(block),
                ErrorKind::InvalidBoundsProof,
                format!(
                    "ArrayGetProven index {} has no range fact",
                    value_name(self.f, index)
                ),
            );
            return;
        };
        if range.lo < 0 || range.lo > range.hi || range.hi > i32::MAX as i128 {
            self.error(
                Some(block),
                ErrorKind::InvalidBoundsProof,
                format!(
                    "ArrayGetProven index {} range [{}..{}] is not an in-domain non-negative interval",
                    value_name(self.f, index),
                    range.lo,
                    range.hi
                ),
            );
            return;
        }
        let Some(needed) = range.hi.checked_add(1) else {
            self.error(
                Some(block),
                ErrorKind::InvalidBoundsProof,
                format!(
                    "ArrayGetProven index {} range upper bound cannot be incremented",
                    value_name(self.f, index)
                ),
            );
            return;
        };
        let holds = array_facts.sizes.iter().any(|sf| {
            let lower = match (&sf.relation, &sf.other) {
                (SizeRelation::AtLeast | SizeRelation::Equal, SizeTerm::Const(k)) => {
                    Some(*k as i128)
                }
                (SizeRelation::AtLeast | SizeRelation::Equal, SizeTerm::Int(v)) => {
                    if value_exists_in(self.f, *v) {
                        self.f.values[*v].facts.range.map(|r| r.lo)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            lower.is_some_and(|lo| lo >= needed)
        });
        if !holds {
            self.error(
                Some(block),
                ErrorKind::InvalidBoundsProof,
                format!(
                    "ArrayGetProven index {} range [{}..{}] and array {} size facts {:?} do not prove index < length",
                    value_name(self.f, index),
                    range.lo,
                    range.hi,
                    value_name(self.f, array),
                    array_facts.sizes
                ),
            );
        }
    }

    fn check_layout_value(
        &mut self,
        block: BlockId,
        what: &str,
        array_facts: &Facts,
        value_facts: &Facts,
    ) {
        let Some(layout) = &array_facts.element_layout else {
            return;
        };
        let Type::Array(elem) = &array_facts.ty else {
            return;
        };
        let ok = match layout {
            ArrayElementLayout::Word => match natural_scalar_repr(elem) {
                Some(repr) => value_facts.repr == repr,
                None => matches!(value_facts.repr, Repr::Ref | Repr::Box | Repr::Region),
            },
            ArrayElementLayout::InlineAggregate { .. } => value_facts.repr == Repr::InlineAggregate,
        };
        if !ok {
            self.error(
                Some(block),
                ErrorKind::ReprMismatch,
                format!(
                    "{what} representation {} does not match the array element layout {layout:?}",
                    value_facts.repr
                ),
            );
        }
    }

    fn check_element_result_layout(
        &mut self,
        result: Option<ValueId>,
        block: BlockId,
        array_facts: &Facts,
    ) {
        let Some(result_facts) = self.result_facts(result) else {
            return;
        };
        self.check_layout_value(block, "array element result", array_facts, &result_facts);
    }

    fn check_mutated_array_result(
        &mut self,
        result: Option<ValueId>,
        block: BlockId,
        array_facts: &Facts,
    ) {
        let Some(result_facts) = self.result_facts(result) else {
            return;
        };
        if result_facts.element_layout != array_facts.element_layout
            || result_facts.sizes != array_facts.sizes
        {
            self.error(
                Some(block),
                ErrorKind::ContractViolation,
                format!(
                    "array store result must preserve source layout {:?} and size facts {:?}, found layout {:?} and size facts {:?}",
                    array_facts.element_layout,
                    array_facts.sizes,
                    result_facts.element_layout,
                    result_facts.sizes
                ),
            );
        }
    }

    /// Whether `value` is the result of a fresh allocation instruction with unique ownership.
    /// Such a value owns a newly created heap object with no other owner, so it is the only kind
    /// of value on which a scoped region fact may be established.
    fn is_exclusive_fresh_allocation(&self, value: ValueId) -> bool {
        if !value_exists_in(self.f, value)
            || self.f.values[value].facts.ownership != Some(Ownership::Unique)
        {
            return false;
        }
        matches!(
            self.defs.get(value_index(value)).copied().flatten(),
            Some(DefSite::Inst { block, inst })
                if block_exists_in(self.f, block)
                    && self.f.blocks[block]
                        .insts
                        .get(inst)
                        .is_some_and(|instruction| is_fresh_allocation_op(&instruction.op))
        )
    }

    fn guard_derives_from_ownership_unique(&self, guard: ValueId, array: ValueId) -> bool {
        let f = self.f;
        for (_, block) in f.blocks.iter() {
            for inst in &block.insts {
                if inst.result == Some(guard)
                    && matches!(
                        &inst.op,
                        InstOp::OwnershipUnique { value } if *value == array
                    )
                {
                    return true;
                }
            }
        }
        false
    }

    fn check_contract_guards(
        &mut self,
        block: BlockId,
        inst: &Instruction,
        point: UsePoint,
        spec: &crate::contracts::ContractSpec,
    ) {
        for &guard_kind in spec.guards {
            match guard_kind {
                crate::contracts::GuardKind::Bounds => match &inst.op {
                    InstOp::ArrayGet { guard, .. } => {
                        self.check_guard_exists(*guard, point, block, "array get bounds guard");
                        self.check_guard_dominates(*guard, block, "ArrayGet bounds");
                    }
                    InstOp::ArrayGetProven { array, index } => {
                        self.check_bounds_proof(block, *array, *index);
                    }
                    InstOp::ArraySetUnique { bounds_guard, .. } => {
                        self.check_guard_exists(
                            *bounds_guard,
                            point,
                            block,
                            "array set bounds guard",
                        );
                        self.check_guard_dominates(*bounds_guard, block, "array set bounds");
                    }
                    InstOp::ArraySetCopy { bounds_guard, .. } => {
                        self.check_guard_exists(
                            *bounds_guard,
                            point,
                            block,
                            "array set bounds guard",
                        );
                        self.check_guard_dominates(*bounds_guard, block, "array set bounds");
                    }
                    _ => self.error(
                        Some(block),
                        ErrorKind::ContractViolation,
                        format!(
                            "contract {} declares a bounds guard, but this instruction has no bounds guard or fact proof",
                            spec.name
                        ),
                    ),
                },
                crate::contracts::GuardKind::UniqueOwnership => match &inst.op {
                    InstOp::ArraySetUnique {
                        array,
                        unique_guard,
                        ..
                    } => {
                        if let Some(guard) = unique_guard {
                            self.check_guard_exists(
                                *guard,
                                point,
                                block,
                                "array set uniqueness guard",
                            );
                            self.check_guard_dominates(
                                *guard,
                                block,
                                "ArraySetUnique uniqueness",
                            );
                            if value_exists_in(self.f, *guard)
                                && value_exists_in(self.f, *array)
                                && !self.guard_derives_from_ownership_unique(*guard, *array)
                            {
                                self.error(
                                    Some(block),
                                    ErrorKind::ContractViolation,
                                    format!(
                                        "ArraySetUnique uniqueness guard {} must be the OwnershipUnique result for {}",
                                        value_name(self.f, *guard),
                                        value_name(self.f, *array)
                                    ),
                                );
                            }
                        } else if !(value_exists_in(self.f, *array)
                            && self.f.values[*array].facts.ownership == Some(Ownership::Unique))
                        {
                            self.error(
                                Some(block),
                                ErrorKind::ContractViolation,
                                format!(
                                    "ArraySetUnique consumes {} without a static Unique ownership fact or a uniqueness guard derived from OwnershipUnique",
                                    value_name(self.f, *array)
                                ),
                            );
                        }
                    }
                    _ => self.error(
                        Some(block),
                        ErrorKind::ContractViolation,
                        format!(
                            "contract {} declares unique ownership, but this instruction has no ownership guard field",
                            spec.name
                        ),
                    ),
                },
            }
        }
    }

    fn check_contract_compliance(&mut self, block: BlockId, inst: &Instruction, point: UsePoint) {
        let Some(cid) = contract_for_op(&inst.op) else {
            return;
        };
        let spec = contract(cid);
        if let Some(result) = inst.result
            && value_exists_in(self.f, result)
        {
            let facts = self.f.values[result].facts.clone();
            if let Some(expected) = spec.ownership.result_ownership
                && facts.ownership != Some(expected)
            {
                self.error(
                    Some(block),
                    ErrorKind::ContractViolation,
                    format!(
                        "contract {} requires result ownership {:?} on {}, found {:?}",
                        spec.name,
                        expected,
                        value_name(self.f, result),
                        facts.ownership
                    ),
                );
            }
            if let Some(row) = &facts.effects {
                for &effect in spec.effects {
                    let present = row
                        .atoms()
                        .iter()
                        .any(|a| matches!(a, RowAtom::Effect(e) if *e == effect));
                    if !present {
                        self.error(
                            Some(block),
                            ErrorKind::ContractViolation,
                            format!(
                                "contract {} may have effect {effect}, but the effects row of {} does not include it",
                                spec.name,
                                value_name(self.f, result)
                            ),
                        );
                    }
                }
            } else {
                self.error(
                    Some(block),
                    ErrorKind::ContractViolation,
                    format!(
                        "contract {} requires {} to carry an explicit effects row",
                        spec.name,
                        value_name(self.f, result)
                    ),
                );
            }
            if let Some(defects) = &facts.defects {
                for atom in defects.atoms() {
                    if let RowAtom::Defect(defect) = atom
                        && !spec.defects.contains(defect)
                    {
                        self.error(
                            Some(block),
                            ErrorKind::ContractViolation,
                            format!(
                                "contract {} does not list defect {defect}, but the defects row of {} contains it",
                                spec.name,
                                value_name(self.f, result)
                            ),
                        );
                    }
                }
            }
        }
        let operands = contract_operands(&inst.op);
        for &idx in spec.ownership.consumes {
            if let Some(&v) = operands.get(idx)
                && value_exists_in(self.f, v)
            {
                let facts = &self.f.values[v].facts;
                if !matches!(
                    facts.ownership,
                    Some(Ownership::Owned | Ownership::Unique | Ownership::Shared)
                ) {
                    self.error(
                        Some(block),
                        ErrorKind::ContractViolation,
                        format!(
                            "contract {} consumes argument {idx}, which needs an owning ownership fact, found {:?} on {}",
                            spec.name,
                            facts.ownership,
                            value_name(self.f, v)
                        ),
                    );
                }
            }
        }
        self.check_contract_guards(block, inst, point, spec);
    }

    fn check_instructions(&mut self) {
        let f = self.f;
        let blocks: Vec<(BlockId, Vec<Instruction>)> = f
            .blocks
            .iter()
            .map(|(bid, block)| (bid, block.insts.clone()))
            .collect();
        for (bid, insts) in blocks {
            for (ii, inst) in insts.iter().enumerate() {
                let point = UsePoint::Inst {
                    block: bid,
                    inst: ii,
                };
                match &inst.op {
                    InstOp::Const(c) => {
                        let result = self.require_result(inst.result, bid, "Const");
                        if let Const::Int(v) = c
                            && (*v < i64::from(i32::MIN) || *v > i64::from(i32::MAX))
                        {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidConstant,
                                format!(
                                    "Int constant {v} is outside the i32 domain {}..={}",
                                    i32::MIN,
                                    i32::MAX
                                ),
                            );
                        }
                        let (ty, repr) = match c {
                            Const::Int(_) => (Type::Int, Repr::Scalar(Scalar::I32)),
                            Const::Bool(_) => (Type::Bool, Repr::Scalar(Scalar::I32)),
                            Const::FloatBits(_) => (Type::Float, Repr::Scalar(Scalar::F64)),
                            Const::String(_) => (Type::String, Repr::Ref),
                        };
                        self.check_result(result, bid, &ty, Some(repr));
                    }
                    InstOp::Binary { op, lhs, rhs } => {
                        let result = self.require_result(inst.result, bid, "Binary");
                        let operand_ty = match op {
                            BinaryOp::Add
                            | BinaryOp::Sub
                            | BinaryOp::Mul
                            | BinaryOp::Rem
                            | BinaryOp::Lt
                            | BinaryOp::Le
                            | BinaryOp::Gt
                            | BinaryOp::Ge => Type::Int,
                            BinaryOp::And | BinaryOp::Or => Type::Bool,
                            BinaryOp::Eq | BinaryOp::Ne => {
                                if value_exists_in(self.f, *lhs)
                                    && self.f.values[*lhs].facts.ty == Type::Bool
                                {
                                    Type::Bool
                                } else {
                                    Type::Int
                                }
                            }
                        };
                        let operand_repr = natural_scalar_repr(&operand_ty).unwrap();
                        self.use_typed_repr(
                            *lhs,
                            point,
                            bid,
                            "binary lhs",
                            &operand_ty,
                            operand_repr,
                        );
                        self.use_typed_repr(
                            *rhs,
                            point,
                            bid,
                            "binary rhs",
                            &operand_ty,
                            operand_repr,
                        );
                        if *op == BinaryOp::Rem
                            && value_exists_in(self.f, *rhs)
                            && let Some(site) = self.defs[value_index(*rhs)]
                        {
                            let constant = match site {
                                DefSite::Inst { block, inst } => {
                                    match &self.f.blocks[block].insts[inst].op {
                                        InstOp::Const(Const::Int(n)) => Some(*n),
                                        _ => None,
                                    }
                                }
                                _ => None,
                            };
                            if !matches!(constant, Some(n) if n != 0 && n != -1) {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidInstruction,
                                    format!(
                                        "Binary Rem requires a nonzero constant divisor other than -1; rhs {} is not such a constant",
                                        value_name(self.f, *rhs)
                                    ),
                                );
                            }
                        }
                        let expected = match op {
                            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Rem => {
                                Type::Int
                            }
                            BinaryOp::And | BinaryOp::Or => Type::Bool,
                            BinaryOp::Eq
                            | BinaryOp::Ne
                            | BinaryOp::Lt
                            | BinaryOp::Le
                            | BinaryOp::Gt
                            | BinaryOp::Ge => Type::Bool,
                        };
                        let repr = natural_scalar_repr(&expected);
                        self.check_result(result, bid, &expected, repr);
                    }
                    InstOp::Unary { op, operand } => {
                        let result = self.require_result(inst.result, bid, "Unary");
                        let expected_operand = match op {
                            UnaryOp::Neg => Type::Int,
                            UnaryOp::Not => Type::Bool,
                        };
                        let operand_repr = natural_scalar_repr(&expected_operand).unwrap();
                        self.use_typed_repr(
                            *operand,
                            point,
                            bid,
                            "unary operand",
                            &expected_operand,
                            operand_repr,
                        );
                        let expected = expected_operand;
                        let repr = natural_scalar_repr(&expected);
                        self.check_result(result, bid, &expected, repr);
                    }
                    InstOp::FloatBinary { op, lhs, rhs } => {
                        let result = self.require_result(inst.result, bid, "FloatBinary");
                        self.use_typed_repr(
                            *lhs,
                            point,
                            bid,
                            "float lhs",
                            &Type::Float,
                            Repr::Scalar(Scalar::F64),
                        );
                        self.use_typed_repr(
                            *rhs,
                            point,
                            bid,
                            "float rhs",
                            &Type::Float,
                            Repr::Scalar(Scalar::F64),
                        );
                        if op.is_comparison() {
                            self.check_result(
                                result,
                                bid,
                                &Type::Bool,
                                Some(Repr::Scalar(Scalar::I32)),
                            );
                        } else {
                            self.check_result(
                                result,
                                bid,
                                &Type::Float,
                                Some(Repr::Scalar(Scalar::F64)),
                            );
                        }
                    }
                    InstOp::Sqrt { value } => {
                        let result = self.require_result(inst.result, bid, "Sqrt");
                        self.use_typed_repr(
                            *value,
                            point,
                            bid,
                            "sqrt operand",
                            &Type::Float,
                            Repr::Scalar(Scalar::F64),
                        );
                        self.check_result(
                            result,
                            bid,
                            &Type::Float,
                            Some(Repr::Scalar(Scalar::F64)),
                        );
                    }
                    InstOp::FloatNeg { value } => {
                        let result = self.require_result(inst.result, bid, "FloatNeg");
                        self.use_typed_repr(
                            *value,
                            point,
                            bid,
                            "float neg operand",
                            &Type::Float,
                            Repr::Scalar(Scalar::F64),
                        );
                        self.check_result(
                            result,
                            bid,
                            &Type::Float,
                            Some(Repr::Scalar(Scalar::F64)),
                        );
                    }
                    InstOp::ArrayLen { array } => {
                        let result = self.require_result(inst.result, bid, "ArrayLen");
                        if let Some(v) =
                            self.use_value(*array, point, Some(bid), "ArrayLen operand")
                        {
                            let facts = self.f.values[v].facts.clone();
                            match &facts.ty {
                                Type::Array(_) | Type::String => {
                                    if !matches!(facts.repr, Repr::Ref | Repr::Region) {
                                        self.error(
                                            Some(bid),
                                            ErrorKind::ReprMismatch,
                                            format!(
                                                "ArrayLen operand must have representation Ref or Region, found {} on {}",
                                                facts.repr,
                                                value_name(self.f, v)
                                            ),
                                        );
                                    }
                                }
                                other => self.error(
                                    Some(bid),
                                    ErrorKind::TypeMismatch,
                                    format!(
                                        "ArrayLen requires an array or string value, found {} of type {other}",
                                        value_name(self.f, v)
                                    ),
                                ),
                            }
                        }
                        self.check_result(result, bid, &Type::Int, Some(Repr::Scalar(Scalar::I32)));
                    }
                    InstOp::ArrayGet {
                        array,
                        index,
                        guard,
                    } => {
                        let result = self.require_result(inst.result, bid, "ArrayGet");
                        self.check_extraction_region_fact(bid, result, "ArrayGet");
                        let array_info =
                            self.use_array_operand(*array, point, bid, "ArrayGet array operand");
                        self.use_typed_repr(
                            *index,
                            point,
                            bid,
                            "array index",
                            &Type::Int,
                            Repr::Scalar(Scalar::I32),
                        );
                        self.use_typed_repr(
                            *guard,
                            point,
                            bid,
                            "array guard",
                            &Type::Bool,
                            Repr::Scalar(Scalar::I32),
                        );
                        if let Some((_, elem, array_facts)) = &array_info {
                            self.check_result(result, bid, elem, None);
                            self.check_element_result_layout(result, bid, array_facts);
                        }
                    }
                    InstOp::ArrayGetProven { array, index } => {
                        let result = self.require_result(inst.result, bid, "ArrayGetProven");
                        self.check_extraction_region_fact(bid, result, "ArrayGetProven");
                        let array_info =
                            self.use_array_operand(*array, point, bid, "ArrayGetProven array");
                        self.use_typed_repr(
                            *index,
                            point,
                            bid,
                            "array index",
                            &Type::Int,
                            Repr::Scalar(Scalar::I32),
                        );
                        if let Some((_, elem, array_facts)) = &array_info {
                            self.check_result(result, bid, elem, None);
                            self.check_element_result_layout(result, bid, array_facts);
                        }
                    }
                    InstOp::ArraySetUnique {
                        array,
                        index,
                        value,
                        ..
                    } => {
                        let result = self.require_result(inst.result, bid, "ArraySetUnique");
                        let array_info =
                            self.use_array_operand(*array, point, bid, "ArraySetUnique array");
                        self.use_typed_repr(
                            *index,
                            point,
                            bid,
                            "array index",
                            &Type::Int,
                            Repr::Scalar(Scalar::I32),
                        );
                        if let Some((array_value, elem, array_facts)) = &array_info {
                            if let Some((_, value_facts)) = self.use_value_typed(
                                *value,
                                point,
                                bid,
                                "ArraySetUnique value",
                                elem,
                            ) {
                                self.check_layout_value(
                                    bid,
                                    "ArraySetUnique value",
                                    array_facts,
                                    &value_facts,
                                );
                            }
                            self.check_result(
                                result,
                                bid,
                                &Type::Array(Box::new(elem.clone())),
                                Some(array_facts.repr),
                            );
                            self.check_mutated_array_result(result, bid, array_facts);
                            if let Some(result_value) = result
                                && value_exists_in(self.f, result_value)
                                && let Some(region) = self.f.values[result_value].facts.region
                                && region_exists_in(self.f, region)
                                && matches!(
                                    self.f.regions[region].kind,
                                    RegionKind::Function | RegionKind::LoopIteration
                                )
                                && array_facts.region != Some(region)
                                && (array_facts.region.is_some()
                                    || !self.is_exclusive_fresh_allocation(*array_value))
                            {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidRegionReset,
                                    format!(
                                        "array store result {} introduces scoped region #{} not carried by its array operand {}; only a uniquely owned fresh allocation or a value already in the region may have a scoped region fact",
                                        value_name(self.f, result_value),
                                        region_index(region),
                                        value_name(self.f, *array_value)
                                    ),
                                );
                            }
                        }
                    }
                    InstOp::ArraySetCopy {
                        array,
                        index,
                        value,
                        ..
                    } => {
                        let result = self.require_result(inst.result, bid, "ArraySetCopy");
                        let array_info =
                            self.use_array_operand(*array, point, bid, "ArraySetCopy array");
                        self.use_typed_repr(
                            *index,
                            point,
                            bid,
                            "array index",
                            &Type::Int,
                            Repr::Scalar(Scalar::I32),
                        );
                        if let Some((_, elem, array_facts)) = &array_info {
                            if let Some((_, value_facts)) =
                                self.use_value_typed(*value, point, bid, "ArraySetCopy value", elem)
                            {
                                self.check_layout_value(
                                    bid,
                                    "ArraySetCopy value",
                                    array_facts,
                                    &value_facts,
                                );
                            }
                            self.check_result(
                                result,
                                bid,
                                &Type::Array(Box::new(elem.clone())),
                                Some(array_facts.repr),
                            );
                            self.check_mutated_array_result(result, bid, array_facts);
                        }
                    }
                    InstOp::ArrayRepeat { value, len } => {
                        let result = self.require_result(inst.result, bid, "ArrayRepeat");
                        self.use_typed_repr(
                            *len,
                            point,
                            bid,
                            "ArrayRepeat length",
                            &Type::Int,
                            Repr::Scalar(Scalar::I32),
                        );
                        if let Some(rf) = self.result_facts(result) {
                            match &rf.ty {
                                Type::Array(elem) => {
                                    let elem = (**elem).clone();
                                    if !matches!(rf.repr, Repr::Ref | Repr::Region) {
                                        self.error(
                                            Some(bid),
                                            ErrorKind::ReprMismatch,
                                            format!(
                                                "ArrayRepeat result {} must have representation Ref or Region, found {}",
                                                value_name(self.f, result.unwrap()),
                                                rf.repr
                                            ),
                                        );
                                    }
                                    if rf.element_layout.is_none() {
                                        self.error(
                                            Some(bid),
                                            ErrorKind::ContractViolation,
                                            format!(
                                                "ArrayRepeat result {} must carry an element_layout fact",
                                                value_name(self.f, result.unwrap())
                                            ),
                                        );
                                    }
                                    let has_len_fact = rf.sizes.iter().any(|sf| {
                                        sf.relation == SizeRelation::Equal
                                            && matches!(sf.other, SizeTerm::Int(v) if v == *len)
                                    });
                                    if !has_len_fact {
                                        self.error(
                                            Some(bid),
                                            ErrorKind::ContractViolation,
                                            format!(
                                                "ArrayRepeat result {} must carry the size fact Equal Int(len)",
                                                value_name(self.f, result.unwrap())
                                            ),
                                        );
                                    }
                                    if let Some((_, vf)) = self.use_value_typed(
                                        *value,
                                        point,
                                        bid,
                                        "ArrayRepeat value",
                                        &elem,
                                    ) {
                                        self.check_layout_value(bid, "ArrayRepeat value", &rf, &vf);
                                    }
                                }
                                other => self.error(
                                    Some(bid),
                                    ErrorKind::TypeMismatch,
                                    format!(
                                        "ArrayRepeat result {} must be an Array, found {other}",
                                        value_name(self.f, result.unwrap())
                                    ),
                                ),
                            }
                        }
                    }
                    InstOp::ArrayFromList { elems } => {
                        let result = self.require_result(inst.result, bid, "ArrayFromList");
                        let result_facts = self.result_facts(result);
                        if let Some(rf) = result_facts {
                            match &rf.ty {
                                Type::Array(elem) => {
                                    let elem = (**elem).clone();
                                    if !matches!(rf.repr, Repr::Ref | Repr::Region) {
                                        self.error(
                                            Some(bid),
                                            ErrorKind::ReprMismatch,
                                            format!(
                                                "ArrayFromList result {} must have representation Ref or Region, found {}",
                                                value_name(self.f, result.unwrap()),
                                                rf.repr
                                            ),
                                        );
                                    }
                                    if rf.element_layout.is_none() {
                                        self.error(
                                            Some(bid),
                                            ErrorKind::ContractViolation,
                                            format!(
                                                "ArrayFromList result {} must carry an element_layout fact",
                                                value_name(self.f, result.unwrap())
                                            ),
                                        );
                                    }
                                    let has_len_fact = rf.sizes.iter().any(|sf| {
                                        sf.relation == SizeRelation::Equal
                                            && sf.other == SizeTerm::Const(elems.len() as u64)
                                    });
                                    if !has_len_fact {
                                        self.error(
                                            Some(bid),
                                            ErrorKind::ContractViolation,
                                            format!(
                                                "ArrayFromList result {} must carry the size fact Equal Const({})",
                                                value_name(self.f, result.unwrap()),
                                                elems.len()
                                            ),
                                        );
                                    }
                                    for (i, &elem_value) in elems.iter().enumerate() {
                                        if let Some((_, vf)) = self.use_value_typed(
                                            elem_value,
                                            point,
                                            bid,
                                            &format!("ArrayFromList element {i}"),
                                            &elem,
                                        ) {
                                            self.check_layout_value(
                                                bid,
                                                "ArrayFromList element",
                                                &rf,
                                                &vf,
                                            );
                                        }
                                    }
                                }
                                other => self.error(
                                    Some(bid),
                                    ErrorKind::TypeMismatch,
                                    format!(
                                        "ArrayFromList result {} must be an Array, found {other}",
                                        value_name(self.f, result.unwrap())
                                    ),
                                ),
                            }
                        }
                    }
                    InstOp::RecordNew { fields } => {
                        let result = self.require_result(inst.result, bid, "RecordNew");
                        if let Some(rf) = self.result_facts(result) {
                            match &rf.ty {
                                Type::Record(field_tys) => {
                                    if fields.len() != field_tys.len() {
                                        self.error(
                                            Some(bid),
                                            ErrorKind::TypeMismatch,
                                            format!(
                                                "RecordNew has {} fields, but result {} has type {} with {} fields",
                                                fields.len(),
                                                value_name(self.f, result.unwrap()),
                                                rf.ty,
                                                field_tys.len()
                                            ),
                                        );
                                    }
                                    for (i, (&field, field_ty)) in
                                        fields.iter().zip(field_tys).enumerate()
                                    {
                                        self.use_value_typed(
                                            field,
                                            point,
                                            bid,
                                            &format!("RecordNew field {i}"),
                                            field_ty,
                                        );
                                    }
                                }
                                other => self.error(
                                    Some(bid),
                                    ErrorKind::TypeMismatch,
                                    format!(
                                        "RecordNew result {} must be a Record, found {other}",
                                        value_name(self.f, result.unwrap())
                                    ),
                                ),
                            }
                        }
                    }
                    InstOp::RecordGet { base, index } => {
                        let result = self.require_result(inst.result, bid, "RecordGet");
                        self.check_extraction_region_fact(bid, result, "RecordGet");
                        if let Some(base_v) =
                            self.use_value(*base, point, Some(bid), "RecordGet base")
                        {
                            let base_facts = self.f.values[base_v].facts.clone();
                            match &base_facts.ty {
                                Type::Record(field_tys) => match field_tys.get(*index) {
                                    Some(field_ty) => {
                                        self.check_result(result, bid, field_ty, None);
                                    }
                                    None => self.error(
                                        Some(bid),
                                        ErrorKind::InvalidInstruction,
                                        format!(
                                            "RecordGet index {index} out of range for {} fields on {}",
                                            field_tys.len(),
                                            value_name(self.f, base_v)
                                        ),
                                    ),
                                },
                                other => self.error(
                                    Some(bid),
                                    ErrorKind::TypeMismatch,
                                    format!(
                                        "RecordGet requires a record value, found {} of type {other}",
                                        value_name(self.f, base_v)
                                    ),
                                ),
                            }
                        }
                    }
                    InstOp::Share { value } => {
                        let result = self.require_result(inst.result, bid, "Share");
                        let input = self.use_array_operand(*value, point, bid, "Share operand");
                        if let (Some((_, _, src)), Some(rf)) = (input, self.result_facts(result)) {
                            if rf.ty != src.ty {
                                self.error(
                                    Some(bid),
                                    ErrorKind::TypeMismatch,
                                    format!(
                                        "Share result {} has type {}, expected {}",
                                        value_name(self.f, result.unwrap()),
                                        rf.ty,
                                        src.ty
                                    ),
                                );
                            }
                            if rf.repr != src.repr {
                                self.error(
                                    Some(bid),
                                    ErrorKind::ReprMismatch,
                                    format!(
                                        "Share result {} has representation {}, expected {}",
                                        value_name(self.f, result.unwrap()),
                                        rf.repr,
                                        src.repr
                                    ),
                                );
                            }
                            if !matches!(
                                src.ownership,
                                Some(Ownership::Owned | Ownership::Unique | Ownership::Shared)
                            ) {
                                self.error(
                                    Some(bid),
                                    ErrorKind::ContractViolation,
                                    format!(
                                        "Share operand {} must carry an owning ownership fact (Owned, Unique or Shared), found {:?}",
                                        value_name(self.f, *value),
                                        src.ownership
                                    ),
                                );
                            }
                            if rf.element_layout != src.element_layout {
                                self.error(
                                    Some(bid),
                                    ErrorKind::ContractViolation,
                                    format!(
                                        "Share result {} must preserve element layout {:?}",
                                        value_name(self.f, result.unwrap()),
                                        src.element_layout
                                    ),
                                );
                            }
                            if rf.sizes != src.sizes {
                                self.error(
                                    Some(bid),
                                    ErrorKind::ContractViolation,
                                    format!(
                                        "Share result {} must preserve size facts {:?}, found {:?}",
                                        value_name(self.f, result.unwrap()),
                                        src.sizes,
                                        rf.sizes
                                    ),
                                );
                            }
                        }
                    }
                    InstOp::EnumNew { variant, fields } => {
                        let result = self.require_result(inst.result, bid, "EnumNew");
                        if let Some(rf) = self.result_facts(result) {
                            match &rf.ty {
                                Type::Sum(variants) => match variants.get(*variant) {
                                    Some(field_tys) => {
                                        if fields.len() != field_tys.len() {
                                            self.error(
                                                Some(bid),
                                                ErrorKind::TypeMismatch,
                                                format!(
                                                    "EnumNew variant {variant} has {} fields, but result {} has {}",
                                                    field_tys.len(),
                                                    value_name(self.f, result.unwrap()),
                                                    fields.len()
                                                ),
                                            );
                                        }
                                        for (i, (&field, field_ty)) in
                                            fields.iter().zip(field_tys).enumerate()
                                        {
                                            self.use_value_typed(
                                                field,
                                                point,
                                                bid,
                                                &format!("EnumNew field {i}"),
                                                field_ty,
                                            );
                                        }
                                    }
                                    None => self.error(
                                        Some(bid),
                                        ErrorKind::InvalidInstruction,
                                        format!(
                                            "EnumNew variant {variant} is out of range for {} variants on {}",
                                            variants.len(),
                                            value_name(self.f, result.unwrap())
                                        ),
                                    ),
                                },
                                other => self.error(
                                    Some(bid),
                                    ErrorKind::TypeMismatch,
                                    format!(
                                        "EnumNew result {} must be a Sum type, found {other}",
                                        value_name(self.f, result.unwrap())
                                    ),
                                ),
                            }
                        }
                    }
                    InstOp::EnumTag { value } => {
                        let result = self.require_result(inst.result, bid, "EnumTag");
                        if let Some(v) = self.use_value(*value, point, Some(bid), "EnumTag value")
                            && !matches!(self.f.values[v].facts.ty, Type::Sum(_))
                        {
                            self.error(
                                Some(bid),
                                ErrorKind::TypeMismatch,
                                format!(
                                    "EnumTag requires a Sum value, found {} of type {}",
                                    value_name(self.f, v),
                                    self.f.values[v].facts.ty
                                ),
                            );
                        }
                        self.check_result(result, bid, &Type::Int, Some(Repr::Scalar(Scalar::I32)));
                    }
                    InstOp::EnumField {
                        value,
                        variant,
                        index,
                    } => {
                        let result = self.require_result(inst.result, bid, "EnumField");
                        self.check_extraction_region_fact(bid, result, "EnumField");
                        if let Some(v) = self.use_value(*value, point, Some(bid), "EnumField value")
                            && let Type::Sum(variants) = &self.f.values[v].facts.ty
                        {
                            match variants
                                .get(*variant)
                                .and_then(|fields| fields.get(*index))
                            {
                                Some(field_ty) => {
                                    self.check_result(result, bid, field_ty, None);
                                }
                                None => self.error(
                                    Some(bid),
                                    ErrorKind::InvalidInstruction,
                                    format!(
                                        "EnumField variant {variant} field {index} is out of range on {}",
                                        value_name(self.f, v)
                                    ),
                                ),
                            }
                        } else if value_exists_in(self.f, *value)
                            && !matches!(self.f.values[*value].facts.ty, Type::Sum(_))
                        {
                            self.error(
                                Some(bid),
                                ErrorKind::TypeMismatch,
                                format!(
                                    "EnumField requires a Sum value, found {} of type {}",
                                    value_name(self.f, *value),
                                    self.f.values[*value].facts.ty
                                ),
                            );
                        }
                    }
                    InstOp::OwnershipUnique { value } => {
                        let result = self.require_result(inst.result, bid, "OwnershipUnique");
                        self.use_array_operand(*value, point, bid, "OwnershipUnique operand");
                        self.check_result(
                            result,
                            bid,
                            &Type::Bool,
                            Some(Repr::Scalar(Scalar::I32)),
                        );
                    }
                    InstOp::StringAppend { lhs, rhs } => {
                        let result = self.require_result(inst.result, bid, "StringAppend");
                        self.use_string_operand(*lhs, point, bid, "StringAppend lhs");
                        self.use_string_operand(*rhs, point, bid, "StringAppend rhs");
                        self.check_result(result, bid, &Type::String, Some(Repr::Ref));
                    }
                    InstOp::Drop { value } => {
                        if let Some(v) = inst.result {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidInstruction,
                                format!(
                                    "Drop does not define a result, found {}",
                                    value_name(self.f, v)
                                ),
                            );
                        }
                        if let Some(v) = self.use_value(*value, point, Some(bid), "Drop operand") {
                            let facts = self.f.values[v].facts.clone();
                            if !matches!(
                                facts.ty,
                                Type::Array(_) | Type::String | Type::Record(_) | Type::Error
                            ) {
                                self.error(
                                    Some(bid),
                                    ErrorKind::TypeMismatch,
                                    format!(
                                        "Drop requires a heap-owned value, found {} of type {}",
                                        value_name(self.f, v),
                                        facts.ty
                                    ),
                                );
                            }
                        }
                    }
                    InstOp::Alias { value } => {
                        let result = self.require_result(inst.result, bid, "Alias");
                        if let Some(v) = self.use_value(*value, point, Some(bid), "Alias operand")
                            && let Some(rv) = result
                            && value_exists_in(self.f, rv)
                        {
                            let src = self.f.values[v].facts.clone();
                            let dst = self.f.values[rv].facts.clone();
                            if src.ty != dst.ty || src.repr != dst.repr {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "alias result {} must keep type {} and representation {}, found {} / {}",
                                        value_name(self.f, rv),
                                        src.ty,
                                        src.repr,
                                        dst.ty,
                                        dst.repr
                                    ),
                                );
                            }
                            if let Some(ownership) = dst.ownership
                                && ownership != Ownership::Borrowed
                            {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "alias result {} must be non-owning (Borrowed or absent ownership), found {ownership:?}",
                                        value_name(self.f, rv)
                                    ),
                                );
                            }
                            if dst.region != src.region {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "alias result {} region {:?} differs from source {} region {:?}",
                                        value_name(self.f, rv),
                                        dst.region,
                                        value_name(self.f, v),
                                        src.region
                                    ),
                                );
                            }
                            if dst.range != src.range {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "alias result {} must preserve the integer range of {}",
                                        value_name(self.f, rv),
                                        value_name(self.f, v)
                                    ),
                                );
                            }
                            if dst.element_layout != src.element_layout {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "alias result {} must preserve the element layout of {}",
                                        value_name(self.f, rv),
                                        value_name(self.f, v)
                                    ),
                                );
                            }
                            if dst.sizes != src.sizes {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "alias result {} must preserve the size facts of {}",
                                        value_name(self.f, rv),
                                        value_name(self.f, v)
                                    ),
                                );
                            }
                            if let Provenance::Derived { sources, .. } = &dst.provenance
                                && !sources.contains(value)
                            {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "derived alias result {} must name its source {} in provenance",
                                        value_name(self.f, rv),
                                        value_name(self.f, v)
                                    ),
                                );
                            }
                            if let Some(row) = &dst.effects
                                && !row.is_empty()
                            {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "alias result {} cannot claim effects {:?}",
                                        value_name(self.f, rv),
                                        row.atoms()
                                    ),
                                );
                            }
                            if let Some(row) = &dst.defects
                                && !row.is_empty()
                            {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "alias result {} cannot claim defects {:?}",
                                        value_name(self.f, rv),
                                        row.atoms()
                                    ),
                                );
                            }
                        }
                    }
                    InstOp::Move { value } => {
                        let result = self.require_result(inst.result, bid, "Move");
                        let input = self.use_value(*value, point, Some(bid), "Move operand");
                        if let (Some(v), Some(rv)) = (input, result)
                            && value_exists_in(self.f, v)
                            && value_exists_in(self.f, rv)
                        {
                            let src = self.f.values[v].facts.clone();
                            let dst = self.f.values[rv].facts.clone();
                            if src.ty != dst.ty || src.repr != dst.repr {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "move result {} must keep type {} and representation {}, found {} / {}",
                                        value_name(self.f, rv),
                                        src.ty,
                                        src.repr,
                                        dst.ty,
                                        dst.repr
                                    ),
                                );
                            }
                            if !matches!(
                                src.ownership,
                                Some(Ownership::Owned | Ownership::Unique | Ownership::Shared)
                            ) {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "move operand {} must carry an owning ownership fact, found {:?}",
                                        value_name(self.f, v),
                                        src.ownership
                                    ),
                                );
                            }
                            if dst.ownership != src.ownership {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "move result {} must preserve the ownership fact {:?} of operand {}, found {:?}",
                                        value_name(self.f, rv),
                                        src.ownership,
                                        value_name(self.f, v),
                                        dst.ownership
                                    ),
                                );
                            }
                            if dst.region != src.region
                                || dst.range != src.range
                                || dst.element_layout != src.element_layout
                                || dst.sizes != src.sizes
                            {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "move result {} must preserve the region, range, element layout and sizes of {}",
                                        value_name(self.f, rv),
                                        value_name(self.f, v)
                                    ),
                                );
                            }
                            if dst.effects != src.effects || dst.defects != src.defects {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "move result {} must preserve the effects and defects facts of {}",
                                        value_name(self.f, rv),
                                        value_name(self.f, v)
                                    ),
                                );
                            }
                            if let Provenance::Derived { sources, .. } = &dst.provenance
                                && !sources.contains(value)
                            {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "derived move result {} must name its source {} in provenance",
                                        value_name(self.f, rv),
                                        value_name(self.f, v)
                                    ),
                                );
                            }
                        }
                    }
                    InstOp::CopyValue { value } => {
                        let result = self.require_result(inst.result, bid, "CopyValue");
                        let input = self.use_value(*value, point, Some(bid), "CopyValue operand");
                        if let (Some(v), Some(rv)) = (input, result)
                            && value_exists_in(self.f, v)
                            && value_exists_in(self.f, rv)
                        {
                            let src = self.f.values[v].facts.clone();
                            let dst = self.f.values[rv].facts.clone();
                            if src.ty != dst.ty || src.repr != dst.repr {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "copy result {} must keep type {} and representation {}, found {} / {}",
                                        value_name(self.f, rv),
                                        src.ty,
                                        src.repr,
                                        dst.ty,
                                        dst.repr
                                    ),
                                );
                            }
                            if dst.element_layout != src.element_layout || dst.sizes != src.sizes {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "copy result {} must preserve the element layout and sizes of {}",
                                        value_name(self.f, rv),
                                        value_name(self.f, v)
                                    ),
                                );
                            }
                            if matches!(src.ty, Type::Array(_))
                                && dst.ownership != Some(Ownership::Unique)
                            {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "copy of an array must produce Unique ownership, found {:?} on {}",
                                        dst.ownership,
                                        value_name(self.f, rv)
                                    ),
                                );
                            }
                            if let Provenance::Derived { sources, .. } = &dst.provenance
                                && !sources.contains(value)
                            {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidAlias,
                                    format!(
                                        "derived copy result {} must name its source {} in provenance",
                                        value_name(self.f, rv),
                                        value_name(self.f, v)
                                    ),
                                );
                            }
                        }
                    }
                    InstOp::RegionReset { region } => {
                        if let Some(v) = inst.result {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "RegionReset defines {}, but a region reset has no result",
                                    value_name(self.f, v)
                                ),
                            );
                        }
                        if !region_exists_in(self.f, *region) {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "RegionReset names region #{} which is not in the region table",
                                    region_index(*region)
                                ),
                            );
                        }
                    }
                    InstOp::DirectCall { callee, args } => {
                        if callee.trim().is_empty() {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidDirectCall,
                                "DirectCall has an empty callee name".to_string(),
                            );
                        }
                        for (i, arg) in args.iter().enumerate() {
                            self.use_value(
                                *arg,
                                point,
                                Some(bid),
                                &format!("direct call argument {i}"),
                            );
                        }
                    }
                    InstOp::ReprConvert { value, to, kind } => {
                        let result = self.require_result(inst.result, bid, "ReprConvert");
                        let input = self.use_value(*value, point, Some(bid), "conversion input");
                        let input_ty = input.map(|v| self.f.values[v].facts.ty.clone());
                        let input_repr = input.map(|v| self.f.values[v].facts.repr);
                        if let (Some(it), Some(rv)) = (&input_ty, result)
                            && value_exists_in(self.f, rv)
                        {
                            if let Some(input_value) = input {
                                let input_region = self.f.values[input_value].facts.region;
                                let output_region = self.f.values[rv].facts.region;
                                if let (Some(r1), Some(r2)) = (input_region, output_region)
                                    && r1 != r2
                                {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidRegionReset,
                                        format!(
                                            "representation conversion changes region #{} to region #{} on {}",
                                            region_index(r1),
                                            region_index(r2),
                                            value_name(self.f, rv)
                                        ),
                                    );
                                }
                                if input_region.is_none()
                                    && let Some(region) = output_region
                                    && region_exists_in(self.f, region)
                                    && matches!(
                                        self.f.regions[region].kind,
                                        RegionKind::Function | RegionKind::LoopIteration
                                    )
                                    && !self.is_exclusive_fresh_allocation(input_value)
                                {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidRegionReset,
                                        format!(
                                            "representation conversion introduces scoped region #{} on {} from {}; only a uniquely owned fresh allocation result may establish a scoped region fact, and extracted, shared, aliased or converted values cannot be placed in a scoped region",
                                            region_index(region),
                                            value_name(self.f, rv),
                                            value_name(self.f, input_value)
                                        ),
                                    );
                                }
                            }
                            let rt = &self.f.values[rv].facts.ty;
                            if rt != it {
                                self.error(
                                    Some(bid),
                                    ErrorKind::TypeMismatch,
                                    format!(
                                        "representation conversion changes type from {it} to {rt}"
                                    ),
                                );
                            }
                            let rr = self.f.values[rv].facts.repr;
                            if rr != *to {
                                self.error(
                                    Some(bid),
                                    ErrorKind::ReprMismatch,
                                    format!(
                                        "conversion result {} has representation {}, but the conversion targets {to}",
                                        value_name(self.f, rv),
                                        rr
                                    ),
                                );
                            }
                            match &self.f.values[rv].facts.provenance {
                                Provenance::Derived { rule, sources }
                                    if rule.trim().is_empty() || !sources.contains(value) =>
                                {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidProvenance,
                                        format!(
                                            "conversion result {} must have Derived provenance with a rule and its input {} as a source",
                                            value_name(self.f, rv),
                                            value_name(self.f, *value)
                                        ),
                                    );
                                }
                                Provenance::Derived { .. } => {}
                                _ => {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidProvenance,
                                        format!(
                                            "conversion result {} must have Derived provenance citing its input {}",
                                            value_name(self.f, rv),
                                            value_name(self.f, *value)
                                        ),
                                    );
                                }
                            }
                            if let Some(input_value) = input {
                                let src = self.f.values[input_value].facts.clone();
                                let dst = self.f.values[rv].facts.clone();
                                if dst.ownership != src.ownership {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidAlias,
                                        format!(
                                            "conversion result {} must preserve the ownership fact {:?} of input {}, found {:?}",
                                            value_name(self.f, rv),
                                            src.ownership,
                                            value_name(self.f, input_value),
                                            dst.ownership
                                        ),
                                    );
                                }
                                if dst.range != src.range {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidAlias,
                                        format!(
                                            "conversion result {} must preserve the integer range of input {}",
                                            value_name(self.f, rv),
                                            value_name(self.f, input_value)
                                        ),
                                    );
                                }
                                if dst.sizes != src.sizes {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidAlias,
                                        format!(
                                            "conversion result {} must preserve the size facts of input {}",
                                            value_name(self.f, rv),
                                            value_name(self.f, input_value)
                                        ),
                                    );
                                }
                                if dst.element_layout != src.element_layout {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidAlias,
                                        format!(
                                            "conversion result {} must preserve the element layout of input {}",
                                            value_name(self.f, rv),
                                            value_name(self.f, input_value)
                                        ),
                                    );
                                }
                                if dst.effects != src.effects {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidAlias,
                                        format!(
                                            "conversion result {} must preserve the effects row of input {}",
                                            value_name(self.f, rv),
                                            value_name(self.f, input_value)
                                        ),
                                    );
                                }
                                if dst.defects != src.defects {
                                    self.error(
                                        Some(bid),
                                        ErrorKind::InvalidAlias,
                                        format!(
                                            "conversion result {} must preserve the defects row of input {}",
                                            value_name(self.f, rv),
                                            value_name(self.f, input_value)
                                        ),
                                    );
                                }
                            }
                        }
                        if input_repr == Some(*to) {
                            self.error(
                                Some(bid),
                                ErrorKind::ReprMismatch,
                                format!(
                                    "representation conversion of {} to its existing representation {to}",
                                    value_name(self.f, *value)
                                ),
                            );
                        }
                        if let Some(from_repr) = input_repr {
                            let mismatch = match kind {
                                ConversionKind::Box => *to != Repr::Box,
                                ConversionKind::Unbox => from_repr != Repr::Box || *to == Repr::Box,
                                ConversionKind::Inline => *to != Repr::InlineAggregate,
                                ConversionKind::ToRef => *to != Repr::Ref,
                                ConversionKind::ToRegion => *to != Repr::Region,
                            };
                            if mismatch {
                                self.error(
                                    Some(bid),
                                    ErrorKind::ReprMismatch,
                                    format!(
                                        "{kind:?} conversion of {} from {from_repr} to {to} does not match the conversion kind",
                                        value_name(self.f, *value)
                                    ),
                                );
                            }
                        }
                    }
                    InstOp::Observe(_) => {
                        if let Some(v) = inst.result {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidInstruction,
                                format!(
                                    "observation event defines {}, but an event has no result",
                                    value_name(self.f, v)
                                ),
                            );
                        }
                    }
                }
                self.check_contract_compliance(bid, inst, point);
            }
        }
    }

    fn check_region_resets(&mut self) {
        let f = self.f;
        let mut direct_region_values: FxHashMap<RegionId, Vec<ValueId>> = FxHashMap::default();
        for (vid, data) in f.values.iter() {
            if let Some(region) = data.facts.region {
                direct_region_values.entry(region).or_default().push(vid);
            }
        }
        let exit_blocks: FxHashSet<BlockId> = f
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
        let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); f.blocks.len()];
        for (bid, _) in f.blocks.iter() {
            let bi = block_index(bid);
            for &target in &self.succ[bi] {
                preds[block_index(target)].push(bid);
            }
        }
        let mut loops: FxHashMap<BlockId, FxHashSet<BlockId>> = FxHashMap::default();
        for (bid, _) in f.blocks.iter() {
            if !self.reachable[block_index(bid)] {
                continue;
            }
            let bi = block_index(bid);
            for &target in &self.succ[bi] {
                if !self.reachable[block_index(target)] {
                    continue;
                }
                if self.dom[bi].contains(&target) {
                    let body = loops.entry(target).or_default();
                    body.insert(target);
                    if body.insert(bid) {
                        let mut stack = vec![bid];
                        while let Some(node) = stack.pop() {
                            for &pred in &preds[block_index(node)] {
                                if self.reachable[block_index(pred)] && body.insert(pred) {
                                    stack.push(pred);
                                }
                            }
                        }
                    }
                }
            }
        }
        let in_any_loop = |block: BlockId| loops.values().any(|body| body.contains(&block));
        let mut function_reset_counts: FxHashMap<RegionId, FxHashMap<BlockId, usize>> =
            FxHashMap::default();
        let mut loop_reset_locations: FxHashMap<RegionId, Vec<(BlockId, usize)>> =
            FxHashMap::default();
        for (bid, block) in f.blocks.iter() {
            let mut seen_non_reset = false;
            for (ii, inst) in block.insts.iter().enumerate() {
                let InstOp::RegionReset { region } = &inst.op else {
                    seen_non_reset = true;
                    continue;
                };
                if !region_exists_in(f, *region) {
                    continue;
                }
                if !direct_region_values.contains_key(region) {
                    self.error(
                        Some(bid),
                        ErrorKind::InvalidRegionReset,
                        format!(
                            "RegionReset at instruction {ii} targets region #{} that no value belongs to",
                            region_index(*region)
                        ),
                    );
                }
                match f.regions[*region].kind {
                    RegionKind::Function => {
                        if !exit_blocks.contains(&bid) {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "function region #{} reset at instruction {ii} is not in a function exit block",
                                    region_index(*region)
                                ),
                            );
                        }
                        if in_any_loop(bid) {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "function region #{} reset at instruction {ii} is inside a natural loop",
                                    region_index(*region)
                                ),
                            );
                        }
                        *function_reset_counts
                            .entry(*region)
                            .or_default()
                            .entry(bid)
                            .or_insert(0) += 1;
                        if block.insts[ii + 1..]
                            .iter()
                            .any(|later| !matches!(later.op, InstOp::RegionReset { .. }))
                        {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "function region #{} reset at instruction {ii} precedes a non-reset instruction",
                                    region_index(*region)
                                ),
                            );
                        }
                    }
                    RegionKind::LoopIteration => {
                        if seen_non_reset {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "loop-iteration region #{} reset at instruction {ii} must precede all non-reset instructions in its header block",
                                    region_index(*region)
                                ),
                            );
                        }
                        if !loops.contains_key(&bid) {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "loop-iteration region #{} reset is not in a natural loop header",
                                    region_index(*region)
                                ),
                            );
                        }
                        loop_reset_locations
                            .entry(*region)
                            .or_default()
                            .push((bid, ii));
                    }
                    RegionKind::Static | RegionKind::Heap | RegionKind::Host => {
                        self.error(
                            Some(bid),
                            ErrorKind::InvalidRegionReset,
                            format!(
                                "region #{} of kind {:?} does not use an explicit reset",
                                region_index(*region),
                                f.regions[*region].kind
                            ),
                        );
                    }
                }
            }
        }

        // Propagate region/storage aliases through conversions, aliases, branch parameters and
        // consumed array stores so an escaped or converted region value cannot bypass the
        // lifetime checks merely by dropping its region fact. In a conversion or array store
        // result a scoped region fact may only be introduced on a uniquely owned fresh allocation
        // result; extracted, shared, aliased and converted values cannot establish a new scoped
        // region because the underlying object may already have an independent owner.
        // Heap-bearing extraction results are independent objects only when their facts
        // claim ownership (Shared, Owned or Unique): such owning results are not linked into the
        // container's region component and may outlive the container's reset. A non-owning
        // extraction result (Borrowed or absent ownership) from a scoped-region container is
        // linked into that component only so the rejection below can locate it; it is not a
        // supported view of a scoped region. Storing a region value into a container is rejected
        // directly by `check_region_value_uses`.
        let mut uf = UnionFind::new(f.values.len());
        let mut non_owning_extractions: Vec<(ValueId, ValueId)> = Vec::new();
        let link = |uf: &mut UnionFind, a: Option<ValueId>, b: ValueId| {
            if let Some(a) = a {
                uf.union(value_index(a), value_index(b));
            }
        };
        for (source_block, block) in f.blocks.iter() {
            for inst in &block.insts {
                let result = inst.result;
                match &inst.op {
                    InstOp::Alias { value }
                    | InstOp::ReprConvert { value, .. }
                    | InstOp::Share { value } => {
                        link(&mut uf, result, *value);
                    }
                    InstOp::ArraySetUnique { array, .. } => {
                        // The unique store consumes and returns the same array token.
                        link(&mut uf, result, *array);
                    }
                    InstOp::ArraySetCopy { .. } => {
                        // ArraySetCopy returns a fresh, independent allocation. Stored region
                        // values are rejected directly by the store check below, while the
                        // result is not linked into the source array's region component.
                    }
                    InstOp::ArrayRepeat { .. }
                    | InstOp::ArrayFromList { .. }
                    | InstOp::RecordNew { .. }
                    | InstOp::EnumNew { .. } => {
                        // Container stores are checked directly below; the container itself is
                        // not an alias of the stored value's storage.
                    }
                    InstOp::ArrayGet { array, .. } | InstOp::ArrayGetProven { array, .. } => {
                        if let Some(result) = result
                            && value_exists_in(f, result)
                        {
                            let facts = &f.values[result].facts;
                            if facts.ty.holds_heap_reference()
                                && !ownership_owns_reference(facts.ownership)
                            {
                                non_owning_extractions.push((result, *array));
                                link(&mut uf, Some(result), *array);
                            }
                        }
                    }
                    InstOp::RecordGet { base, .. } | InstOp::EnumField { value: base, .. } => {
                        if let Some(result) = result
                            && value_exists_in(f, result)
                        {
                            let facts = &f.values[result].facts;
                            if facts.ty.holds_heap_reference()
                                && !ownership_owns_reference(facts.ownership)
                            {
                                non_owning_extractions.push((result, *base));
                                link(&mut uf, Some(result), *base);
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Some(term) = &block.term {
                for branch in term.branches() {
                    if block_exists_in(f, branch.target) {
                        let params = &f.blocks[branch.target].params;
                        for (param, arg) in params.iter().zip(branch.args.iter()) {
                            uf.union(value_index(*param), value_index(*arg));
                        }
                    }
                }
            }
            let _ = source_block;
        }
        let mut root_of: Vec<usize> = vec![0; f.values.len()];
        for (value, _) in f.values.iter() {
            root_of[value_index(value)] = uf.find(value_index(value));
        }
        let mut component_regions: FxHashMap<usize, Vec<RegionId>> = FxHashMap::default();
        for (vid, data) in f.values.iter() {
            if let Some(region) = data.facts.region
                && region_exists_in(f, region)
                && matches!(
                    f.regions[region].kind,
                    RegionKind::Function | RegionKind::LoopIteration
                )
            {
                let entry = component_regions
                    .entry(root_of[value_index(vid)])
                    .or_default();
                if !entry.contains(&region) {
                    entry.push(region);
                }
            }
        }
        for regions in component_regions.values_mut() {
            regions.sort_by_key(|region| region_index(*region));
        }
        let value_has_region = |value: ValueId, region: RegionId| {
            component_regions
                .get(&root_of[value_index(value)])
                .is_some_and(|regions| regions.contains(&region))
        };
        for &(result, source) in &non_owning_extractions {
            if component_regions.contains_key(&root_of[value_index(result)]) {
                let block = match self.defs[value_index(result)] {
                    Some(DefSite::Inst { block, .. }) => Some(block),
                    Some(DefSite::BlockParam(block)) => Some(block),
                    _ => None,
                };
                self.error(
                    block,
                    ErrorKind::InvalidRegionReset,
                    format!(
                        "non-owning heap extraction result {} from scoped-region container {} is unsupported; a scoped-region container requires an owning extraction result (Shared, Owned or Unique)",
                        value_name(f, result),
                        value_name(f, source)
                    ),
                );
            }
        }
        let mut alias_results: FxHashSet<ValueId> = FxHashSet::default();
        let mut conversion_results: FxHashSet<ValueId> = FxHashSet::default();
        for (_, block) in f.blocks.iter() {
            for inst in &block.insts {
                if let Some(result) = inst.result {
                    if matches!(inst.op, InstOp::Alias { .. }) {
                        alias_results.insert(result);
                    }
                    if matches!(inst.op, InstOp::ReprConvert { .. }) {
                        conversion_results.insert(result);
                    }
                }
            }
        }
        let block_param_values: FxHashSet<ValueId> = f
            .blocks
            .iter()
            .flat_map(|(_, block)| block.params.iter().copied())
            .collect();

        for regions in component_regions.values() {
            if regions.len() > 1 {
                self.error(
                    None,
                    ErrorKind::InvalidRegionReset,
                    format!(
                        "storage component carries multiple scoped regions {:?}; conversions must preserve or omit an existing region",
                        regions
                            .iter()
                            .map(|region| region_index(*region))
                            .collect::<Vec<_>>()
                    ),
                );
            }
        }
        let mut scoped_regions: Vec<RegionId> =
            component_regions.values().flatten().copied().collect();
        scoped_regions.sort_by_key(|region| region_index(*region));
        scoped_regions.dedup();
        for region in scoped_regions {
            if !region_exists_in(f, region) {
                continue;
            }
            let tainted: Vec<ValueId> = f
                .values
                .iter()
                .map(|(value, _)| value)
                .filter(|value| value_has_region(*value, region))
                .collect();
            match f.regions[region].kind {
                RegionKind::Function => {
                    if exit_blocks.is_empty() {
                        self.error(
                            None,
                            ErrorKind::InvalidRegionReset,
                            format!(
                                "function region #{} has no function exit block for its reset",
                                region_index(region)
                            ),
                        );
                    }
                    let counts = function_reset_counts.get(&region);
                    for exit in &exit_blocks {
                        let count = counts
                            .and_then(|per_block| per_block.get(exit))
                            .copied()
                            .unwrap_or(0);
                        if count != 1 {
                            self.error(
                                Some(*exit),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "function region #{} requires exactly one reset in exit block {}, found {count}",
                                    region_index(region),
                                    block_name(f, *exit)
                                ),
                            );
                        }
                    }
                    if let Some(per_block) = counts {
                        for (block, count) in per_block {
                            if !exit_blocks.contains(block) && *count > 0 {
                                self.error(
                                    Some(*block),
                                    ErrorKind::InvalidRegionReset,
                                    format!(
                                        "function region #{} reset appears outside an exit block",
                                        region_index(region)
                                    ),
                                );
                            }
                        }
                    }
                    for &value in &tainted {
                        let facts = &f.values[value].facts;
                        let is_alias_view = facts.ownership == Some(Ownership::Borrowed)
                            && alias_results.contains(&value);
                        let is_forwarding =
                            matches!(facts.ownership, Some(Ownership::Owned | Ownership::Unique))
                                && (block_param_values.contains(&value)
                                    || conversion_results.contains(&value));
                        let owns_direct_region = facts.region.is_some();
                        let allowed = is_alias_view
                            || facts.ownership == Some(Ownership::Unique)
                            || (!owns_direct_region && is_forwarding);
                        if !allowed {
                            self.error(
                                f.blocks
                                    .iter()
                                    .find_map(|(bid, block)| {
                                        block
                                            .insts
                                            .iter()
                                            .any(|inst| inst.result == Some(value))
                                            .then_some(bid)
                                    }),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "value {} in function region #{} must be uniquely owned, a forwarding SSA alias, a non-owning Borrowed alias, found {:?}; a live or multiply-owned object cannot be reset",
                                    value_name(f, value),
                                    region_index(region),
                                    facts.ownership
                                ),
                            );
                        }
                    }
                }
                RegionKind::LoopIteration => {
                    let Some(locations) = loop_reset_locations.get(&region) else {
                        self.error(
                            None,
                            ErrorKind::InvalidRegionReset,
                            format!(
                                "loop-iteration region #{} has no header reset",
                                region_index(region)
                            ),
                        );
                        continue;
                    };
                    if locations.len() != 1 {
                        self.error(
                            None,
                            ErrorKind::InvalidRegionReset,
                            format!(
                                "loop-iteration region #{} requires exactly one header reset, found {}",
                                region_index(region),
                                locations.len()
                            ),
                        );
                        continue;
                    }
                    let header = locations[0].0;
                    let Some(body) = loops.get(&header) else {
                        continue;
                    };
                    for &value in &tainted {
                        let facts = &f.values[value].facts;
                        let is_alias_view = facts.ownership == Some(Ownership::Borrowed)
                            && alias_results.contains(&value);
                        let is_forwarding =
                            matches!(facts.ownership, Some(Ownership::Owned | Ownership::Unique))
                                && (block_param_values.contains(&value)
                                    || conversion_results.contains(&value));
                        let owns_direct_region = facts.region.is_some();
                        let allowed = is_alias_view
                            || facts.ownership == Some(Ownership::Unique)
                            || (!owns_direct_region && is_forwarding);
                        if !allowed {
                            self.error(
                                None,
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "value {} in loop-iteration region #{} must be uniquely owned, a forwarding SSA alias, a non-owning Borrowed alias, found {:?}; a live or multiply-owned object cannot be reset",
                                    value_name(f, value),
                                    region_index(region),
                                    facts.ownership
                                ),
                            );
                        }
                        let def_block = match self.defs[value_index(value)] {
                            Some(DefSite::Inst { block, .. }) => Some(block),
                            Some(DefSite::BlockParam(block)) => Some(block),
                            _ => None,
                        };
                        match def_block {
                            Some(block) if body.contains(&block) && block != header => {}
                            Some(block) => self.error(
                                Some(block),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "value {} in loop-iteration region #{} is defined outside the loop body or in its header",
                                    value_name(f, value),
                                    region_index(region)
                                ),
                            ),
                            None => self.error(
                                None,
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "parameter {} cannot belong to loop-iteration region #{}",
                                    value_name(f, value),
                                    region_index(region)
                                ),
                            ),
                        }
                    }
                    self.check_region_value_uses(
                        region,
                        &tainted,
                        Some((header, body)),
                        &root_of,
                        &component_regions,
                    );
                    continue;
                }
                RegionKind::Static | RegionKind::Heap | RegionKind::Host => continue,
            }
            self.check_region_value_uses(region, &tainted, None, &root_of, &component_regions);
        }
    }

    fn check_extraction_region_fact(
        &mut self,
        block: BlockId,
        result: Option<ValueId>,
        what: &str,
    ) {
        let f = self.f;
        let Some(result) = result else {
            return;
        };
        if !value_exists_in(f, result) {
            return;
        }
        let facts = &f.values[result].facts;
        if !facts.ty.holds_heap_reference() {
            return;
        }
        let Some(region) = facts.region else {
            return;
        };
        if !region_exists_in(f, region)
            || !matches!(
                f.regions[region].kind,
                RegionKind::Function | RegionKind::LoopIteration
            )
        {
            return;
        }
        self.error(
            Some(block),
            ErrorKind::InvalidRegionReset,
            format!(
                "{what} result {} is an extracted heap value and cannot carry scoped region #{}; an owning extraction is independent of the container's reset and a non-owning view borrows the container's lifetime",
                value_name(f, result),
                region_index(region)
            ),
        );
    }

    fn check_region_value_uses(
        &mut self,
        region: RegionId,
        values: &[ValueId],
        loop_scope: Option<(BlockId, &FxHashSet<BlockId>)>,
        _root_of: &[usize],
        _component_regions: &FxHashMap<usize, Vec<RegionId>>,
    ) {
        let f = self.f;
        let tainted: FxHashSet<ValueId> = values.iter().copied().collect();
        for &value in values {
            for (bid, block) in f.blocks.iter() {
                for (ii, inst) in block.insts.iter().enumerate() {
                    let stored_operands: Vec<ValueId> = match &inst.op {
                        InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => {
                            fields.clone()
                        }
                        InstOp::ArrayFromList { elems } => elems.clone(),
                        InstOp::ArrayRepeat { value, .. } => vec![*value],
                        InstOp::ArraySetUnique { value, .. }
                        | InstOp::ArraySetCopy { value, .. } => vec![*value],
                        _ => Vec::new(),
                    };
                    if stored_operands.contains(&value) {
                        self.error(
                            Some(bid),
                            ErrorKind::InvalidRegionReset,
                            format!(
                                "region value {} cannot be stored into an aggregate or array; resetting region #{} would leave a live or dangling owner",
                                value_name(f, value),
                                region_index(region)
                            ),
                        );
                    }
                    let uses = inst_used_values(inst);
                    if !uses.contains(&value) {
                        continue;
                    }
                    if let Some((header, body)) = loop_scope
                        && (!body.contains(&bid) || bid == header)
                    {
                        self.error(
                            Some(bid),
                            ErrorKind::InvalidRegionReset,
                            format!(
                                "value {} in loop-iteration region #{} is used at instruction {ii} outside its loop body",
                                value_name(f, value),
                                region_index(region)
                            ),
                        );
                    }
                    match &inst.op {
                        InstOp::Share { value: shared } if *shared == value => self.error(
                            Some(bid),
                            ErrorKind::InvalidRegionReset,
                            format!(
                                "region value {} cannot be shared; resetting region #{} would leave a live owner",
                                value_name(f, value),
                                region_index(region)
                            ),
                        ),
                        InstOp::Drop { value: dropped } if *dropped == value => self.error(
                            Some(bid),
                            ErrorKind::InvalidRegionReset,
                            format!(
                                "region value {} cannot have an explicit Drop in addition to region #{} reset",
                                value_name(f, value),
                                region_index(region)
                            ),
                        ),
                        _ => {}
                    }
                }
                if let Some(term) = &block.term {
                    let uses = term_used_values(term);
                    for branch in term.branches() {
                        if branch.args.contains(&value)
                            && let Some((header, body)) = loop_scope
                            && (!body.contains(&bid)
                                || bid == header
                                || !body.contains(&branch.target)
                                || branch.target == header)
                        {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "region value {} crosses out of its loop iteration through a branch argument",
                                    value_name(f, value)
                                ),
                            );
                        }
                    }
                    match term {
                        Terminator::Return { .. } | Terminator::Fail { .. } => {
                            if uses.contains(&value) {
                                self.error(
                                    Some(bid),
                                    ErrorKind::InvalidRegionReset,
                                    format!(
                                        "region value {} must not escape through a return or fail terminator",
                                        value_name(f, value)
                                    ),
                                );
                            }
                        }
                        Terminator::Defect(_) if uses.iter().any(|used| tainted.contains(used)) => {
                            self.error(
                                Some(bid),
                                ErrorKind::InvalidRegionReset,
                                format!(
                                    "region value {} must not be used by a defect message",
                                    value_name(f, value)
                                ),
                            );
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    fn has_dominating_guard(&self, guard: ValueId, block: BlockId) -> bool {
        let Some(entries) = self.guard_conds.get(&guard) else {
            return false;
        };
        entries
            .iter()
            .any(|&(guard_block, pass_target, fail_target)| {
                guard_block != block
                    && block_exists_in(self.f, guard_block)
                    && block_exists_in(self.f, pass_target)
                    && block_exists_in(self.f, fail_target)
                    && self.dominates(guard_block, block)
                    && self.dominates(pass_target, block)
                    && !self.can_reach_avoiding(fail_target, block, guard_block)
            })
    }

    fn check_terminators(&mut self) {
        let f = self.f;
        let blocks: Vec<(BlockId, Option<Terminator>)> = f
            .blocks
            .iter()
            .map(|(bid, block)| (bid, block.term.clone()))
            .collect();
        for (bid, term) in blocks {
            let Some(term) = term else { continue };
            match &term {
                Terminator::Br(branch) => self.check_branch(bid, branch),
                Terminator::CondBr {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    self.check_cond(*cond, bid, "conditional branch");
                    self.check_branch(bid, then_branch);
                    self.check_branch(bid, else_branch);
                }
                Terminator::Guard { cond, pass, fail } => {
                    self.check_cond(*cond, bid, "guard");
                    if let Some(branch) = pass {
                        self.check_branch(bid, branch);
                    }
                    if let Some(branch) = fail {
                        self.check_branch(bid, branch);
                    }
                }
                Terminator::Defect(defect) => match &defect.message {
                    DefectMessage::None | DefectMessage::Static(_) => {}
                    DefectMessage::Value(value) => {
                        self.use_string_operand(*value, UsePoint::Term(bid), bid, "defect message");
                    }
                    DefectMessage::ArraySetOutOfRange { index, size } => {
                        self.use_typed_repr(
                            *index,
                            UsePoint::Term(bid),
                            bid,
                            "Array.set defect index",
                            &Type::Int,
                            Repr::Scalar(Scalar::I32),
                        );
                        self.use_typed_repr(
                            *size,
                            UsePoint::Term(bid),
                            bid,
                            "Array.set defect array size",
                            &Type::Int,
                            Repr::Scalar(Scalar::I32),
                        );
                    }
                },
                Terminator::Unreachable => {}
                Terminator::Fail { error, .. } => {
                    if let Some(v) = self.use_value(*error, UsePoint::Term(bid), Some(bid), "fail")
                    {
                        let ty = self.f.values[v].facts.ty.clone();
                        if ty != Type::Error {
                            self.error(
                                Some(bid),
                                ErrorKind::TypeMismatch,
                                format!(
                                    "fail error value {} has type {ty}, expected Error",
                                    value_name(self.f, v)
                                ),
                            );
                        }
                    }
                }
                Terminator::Return { value } => {
                    if let Some(v) =
                        self.use_value(*value, UsePoint::Term(bid), Some(bid), "return")
                    {
                        let ty = self.f.values[v].facts.ty.clone();
                        if ty != self.f.ret_ty {
                            self.error(
                                Some(bid),
                                ErrorKind::TypeMismatch,
                                format!(
                                    "return value {} has type {ty}, expected {}",
                                    value_name(self.f, v),
                                    self.f.ret_ty
                                ),
                            );
                        }
                    }
                }
            }
        }
    }

    fn check_cond(&mut self, cond: ValueId, block: BlockId, what: &str) {
        if let Some(v) = self.use_value(cond, UsePoint::Term(block), Some(block), what) {
            let facts = self.f.values[v].facts.clone();
            if facts.ty != Type::Bool {
                self.error(
                    Some(block),
                    ErrorKind::TypeMismatch,
                    format!(
                        "{what} condition must have type Bool, found {} on {}",
                        facts.ty,
                        value_name(self.f, v)
                    ),
                );
            }
            if facts.repr != Repr::Scalar(Scalar::I32) {
                self.error(
                    Some(block),
                    ErrorKind::ReprMismatch,
                    format!(
                        "{what} condition must have representation Scalar(i32), found {} on {}",
                        facts.repr,
                        value_name(self.f, v)
                    ),
                );
            }
        }
    }

    fn check_branch(&mut self, from: BlockId, branch: &Branch) {
        if !block_exists_in(self.f, branch.target) {
            return;
        }
        let target_params = self.f.blocks[branch.target].params.clone();
        if branch.args.len() != target_params.len() {
            self.error(
                Some(from),
                ErrorKind::BranchArity,
                format!(
                    "branch to {} passes {} arguments, but the block has {} parameters",
                    block_name(self.f, branch.target),
                    branch.args.len(),
                    target_params.len()
                ),
            );
        }
        for (i, (&arg, &param)) in branch.args.iter().zip(target_params.iter()).enumerate() {
            let arg_facts = self
                .use_value(
                    arg,
                    UsePoint::Term(from),
                    Some(from),
                    &format!("branch argument {i}"),
                )
                .map(|v| self.f.values[v].facts.clone());
            if !value_exists_in(self.f, param) {
                continue;
            }
            let param_facts = self.f.values[param].facts.clone();
            if let Some(arg_facts) = arg_facts {
                let mut compatible = true;
                if arg_facts.ty != param_facts.ty {
                    compatible = false;
                    self.error(
                        Some(from),
                        ErrorKind::TypeMismatch,
                        format!(
                            "branch argument {i} has type {}, but parameter {} has type {}",
                            arg_facts.ty,
                            value_name(self.f, param),
                            param_facts.ty
                        ),
                    );
                }
                if arg_facts.repr != param_facts.repr {
                    compatible = false;
                    self.error(
                        Some(from),
                        ErrorKind::ReprMismatch,
                        format!(
                            "branch argument {i} has representation {}, but parameter {} has representation {}",
                            arg_facts.repr,
                            value_name(self.f, param),
                            param_facts.repr
                        ),
                    );
                }
                if compatible {
                    for (kind, problem) in
                        fact_flow_problems(&arg_facts, &param_facts, &target_params, &branch.args)
                    {
                        self.error(
                            Some(from),
                            ErrorKind::FactFlow,
                            format!(
                                "branch argument {i} does not imply the {kind} fact of parameter {}: {problem}",
                                value_name(self.f, param)
                            ),
                        );
                    }
                }
            }
        }
    }

    fn check_consumption(&mut self) {
        let f = self.f;
        let nblocks = f.blocks.len();
        let mut succ: Vec<Vec<BlockId>> = vec![Vec::new(); nblocks];
        for (bid, block) in f.blocks.iter() {
            if let Some(term) = &block.term {
                for branch in term.branches() {
                    if block_exists_in(f, branch.target) {
                        succ[block_index(bid)].push(branch.target);
                    }
                }
            }
        }
        // Alias and conversion results denote the same token as their operand in both
        // directions: consuming either one consumes the whole alias equivalence class.
        let mut alias_uf = UnionFind::new(f.values.len());
        // Lifetime dependencies also follow branch parameters and non-owning heap extraction
        // views to their container token. They are used to reject borrowed-view uses after a
        // container consume without treating branch parameters as consumed ownership tokens.
        let mut lifetime_uf = UnionFind::new(f.values.len());
        for (_, block) in f.blocks.iter() {
            for inst in &block.insts {
                let Some(result) = inst.result else {
                    continue;
                };
                match &inst.op {
                    InstOp::Alias { value } | InstOp::ReprConvert { value, .. } => {
                        alias_uf.union(value_index(result), value_index(*value));
                        lifetime_uf.union(value_index(result), value_index(*value));
                    }
                    InstOp::ArrayGet { array, .. } | InstOp::ArrayGetProven { array, .. }
                        if value_exists_in(f, result)
                            && f.values[result].facts.ty.holds_heap_reference()
                            && !ownership_owns_reference(f.values[result].facts.ownership) =>
                    {
                        lifetime_uf.union(value_index(result), value_index(*array));
                    }
                    InstOp::RecordGet { base, .. } | InstOp::EnumField { value: base, .. }
                        if value_exists_in(f, result)
                            && f.values[result].facts.ty.holds_heap_reference()
                            && !ownership_owns_reference(f.values[result].facts.ownership) =>
                    {
                        lifetime_uf.union(value_index(result), value_index(*base));
                    }
                    _ => {}
                }
            }
        }
        for (_, block) in f.blocks.iter() {
            if let Some(term) = &block.term {
                for branch in term.branches() {
                    if !block_exists_in(f, branch.target) {
                        continue;
                    }
                    let params = &f.blocks[branch.target].params;
                    for (param, arg) in params.iter().zip(branch.args.iter()) {
                        if value_exists_in(f, *param)
                            && value_exists_in(f, *arg)
                            && f.values[*param].facts.ty.holds_heap_reference()
                        {
                            lifetime_uf.union(value_index(*param), value_index(*arg));
                        }
                    }
                }
            }
        }
        let mut component_members: FxHashMap<usize, Vec<ValueId>> = FxHashMap::default();
        for (value, _) in f.values.iter() {
            let root = alias_uf.find(value_index(value));
            component_members.entry(root).or_default().push(value);
        }
        let mut lifetime_members: FxHashMap<usize, Vec<ValueId>> = FxHashMap::default();
        let mut lifetime_root: Vec<usize> = vec![0; f.values.len()];
        for (value, _) in f.values.iter() {
            let root = lifetime_uf.find(value_index(value));
            lifetime_root[value_index(value)] = root;
            lifetime_members.entry(root).or_default().push(value);
        }
        let is_borrow_view = |value: ValueId| {
            value_exists_in(f, value)
                && f.values[value].facts.ty.holds_heap_reference()
                && !ownership_owns_reference(f.values[value].facts.ownership)
        };
        let mut consumed_with_aliases: FxHashMap<ValueId, Vec<ValueId>> = FxHashMap::default();
        for (_, block) in f.blocks.iter() {
            for inst in &block.insts {
                for consumed in consumed_operands(&inst.op) {
                    let root = alias_uf.find(value_index(consumed));
                    let members = component_members.get(&root).cloned().unwrap_or_default();
                    consumed_with_aliases.insert(consumed, members);
                }
            }
        }
        let mut entry_sets: Vec<FxHashSet<ValueId>> = vec![FxHashSet::default(); nblocks];
        loop {
            let mut changed = false;
            for (bid, block) in f.blocks.iter() {
                let bi = block_index(bid);
                let mut state = entry_sets[bi].clone();
                for param in &block.params {
                    state.remove(param);
                }
                for inst in &block.insts {
                    if let Some(result) = inst.result {
                        state.remove(&result);
                    }
                    for v in consumed_operands(&inst.op) {
                        state.insert(v);
                        if let Some(aliases) = consumed_with_aliases.get(&v) {
                            state.extend(aliases.iter().copied());
                        }
                    }
                }
                for &target in &succ[bi] {
                    let ti = block_index(target);
                    let mut edge_state = state.clone();
                    for param in &f.blocks[target].params {
                        edge_state.remove(param);
                    }
                    for v in edge_state {
                        if entry_sets[ti].insert(v) {
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let view_invalidated = |value: ValueId, state: &FxHashSet<ValueId>| {
            is_borrow_view(value)
                && lifetime_members
                    .get(&lifetime_root[value_index(value)])
                    .is_some_and(|members| members.iter().any(|member| state.contains(member)))
        };
        for (bid, block) in f.blocks.iter() {
            let mut state = entry_sets[block_index(bid)].clone();
            for param in &block.params {
                state.remove(param);
            }
            for (ii, inst) in block.insts.iter().enumerate() {
                for v in inst_used_values(inst) {
                    if state.contains(&v) {
                        self.error(
                            Some(bid),
                            ErrorKind::UseAfterConsume,
                            format!(
                                "instruction {ii} uses {} after its ownership token was consumed",
                                value_name(f, v)
                            ),
                        );
                    } else if view_invalidated(v, &state) {
                        self.error(
                            Some(bid),
                            ErrorKind::UseAfterConsume,
                            format!(
                                "instruction {ii} uses borrowed view {} after its container token was consumed",
                                value_name(f, v)
                            ),
                        );
                    }
                }
                if let Some(result) = inst.result {
                    state.remove(&result);
                }
                for v in consumed_operands(&inst.op) {
                    state.insert(v);
                    if let Some(aliases) = consumed_with_aliases.get(&v) {
                        state.extend(aliases.iter().copied());
                    }
                }
            }
            if let Some(term) = &block.term {
                for v in term_used_values(term) {
                    if state.contains(&v) {
                        self.error(
                            Some(bid),
                            ErrorKind::UseAfterConsume,
                            format!(
                                "terminator uses {} after its ownership token was consumed",
                                value_name(f, v)
                            ),
                        );
                    } else if view_invalidated(v, &state) {
                        self.error(
                            Some(bid),
                            ErrorKind::UseAfterConsume,
                            format!(
                                "terminator uses borrowed view {} after its container token was consumed",
                                value_name(f, v)
                            ),
                        );
                    }
                }
            }
        }
    }

    fn check_static_pure_data(&mut self) {
        let f = self.f;
        if !f.static_pure_data {
            return;
        }
        let mut const_bools: FxHashMap<ValueId, bool> = FxHashMap::default();
        for (_, block) in f.blocks.iter() {
            for inst in &block.insts {
                if let (InstOp::Const(Const::Bool(value)), Some(result)) = (&inst.op, inst.result) {
                    const_bools.insert(result, *value);
                }
            }
        }
        let mut runtime_reachable: FxHashSet<BlockId> = FxHashSet::default();
        let mut stack = vec![f.entry];
        runtime_reachable.insert(f.entry);
        while let Some(bid) = stack.pop() {
            if !block_exists_in(f, bid) {
                continue;
            }
            let Some(term) = &f.blocks[bid].term else {
                continue;
            };
            let mut targets = Vec::new();
            match term {
                Terminator::Br(branch) => targets.push(branch.target),
                Terminator::CondBr {
                    cond,
                    then_branch,
                    else_branch,
                } => match const_bools.get(cond) {
                    Some(true) => targets.push(then_branch.target),
                    Some(false) => targets.push(else_branch.target),
                    None => {
                        targets.push(then_branch.target);
                        targets.push(else_branch.target);
                    }
                },
                Terminator::Guard { cond, pass, fail } => match const_bools.get(cond) {
                    Some(true) => targets.extend(pass.iter().map(|b| b.target)),
                    Some(false) => targets.extend(fail.iter().map(|b| b.target)),
                    None => {
                        targets.extend(pass.iter().map(|b| b.target));
                        targets.extend(fail.iter().map(|b| b.target));
                    }
                },
                Terminator::Defect(_)
                | Terminator::Fail { .. }
                | Terminator::Return { .. }
                | Terminator::Unreachable => {}
            }
            for target in targets {
                if block_exists_in(f, target) && runtime_reachable.insert(target) {
                    stack.push(target);
                }
            }
        }
        for (bid, block) in f.blocks.iter() {
            let reachable = runtime_reachable.contains(&bid);
            for (ii, inst) in block.insts.iter().enumerate() {
                match &inst.op {
                    InstOp::Share { .. } => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function contains reference-counted Share at instruction {ii}"
                        ),
                    ),
                    InstOp::Drop { .. } => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function contains reference-counted Drop at instruction {ii}"
                        ),
                    ),
                    InstOp::OwnershipUnique { .. } if reachable => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function reaches a runtime OwnershipUnique probe at instruction {ii}"
                        ),
                    ),
                    InstOp::ArraySetUnique {
                        unique_guard: Some(_),
                        ..
                    } if reachable => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function reaches a runtime uniqueness guard at instruction {ii}"
                        ),
                    ),
                    InstOp::DirectCall { .. } if reachable => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function reaches a direct call at instruction {ii}"
                        ),
                    ),
                    InstOp::Observe(_) if reachable => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function reaches an observation event at instruction {ii}"
                        ),
                    ),
                    InstOp::RegionReset { .. } if reachable => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function reaches a region reset at instruction {ii}"
                        ),
                    ),
                    InstOp::ReprConvert { .. } if reachable => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function reaches a representation conversion at instruction {ii}"
                        ),
                    ),
                    InstOp::Alias { .. } if reachable => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function reaches an alias at instruction {ii}"
                        ),
                    ),
                    InstOp::StringAppend { .. } if reachable => self.error(
                        Some(bid),
                        ErrorKind::ContractViolation,
                        format!(
                            "static pure-data function reaches a string append at instruction {ii}"
                        ),
                    ),
                    _ => {}
                }
            }
            if reachable && matches!(block.term, Some(Terminator::Fail { .. })) {
                self.error(
                    Some(bid),
                    ErrorKind::ContractViolation,
                    "static pure-data function reaches a fail terminator".to_owned(),
                );
            }
        }
    }

    fn check_order_tokens(&mut self) {
        let f = self.f;
        let nblocks = f.blocks.len();
        let terms: Vec<Option<Terminator>> = f
            .blocks
            .iter()
            .map(|(_, block)| block.term.clone())
            .collect();
        let mut block_tokens: Vec<Vec<OrderToken>> = vec![Vec::new(); nblocks];
        for (bid, block) in f.blocks.iter() {
            let mut prev: Option<OrderToken> = None;
            for inst in &block.insts {
                if let InstOp::Observe(event) = &inst.op {
                    self.check_order_token(bid, event.order, &mut prev);
                    block_tokens[block_index(bid)].push(event.order);
                }
            }
            if let Some(term) = &terms[block_index(bid)] {
                let token = match term {
                    Terminator::Defect(defect) => Some(defect.order),
                    Terminator::Fail { order, .. } => Some(*order),
                    _ => None,
                };
                if let Some(token) = token {
                    self.check_order_token(bid, token, &mut prev);
                    block_tokens[block_index(bid)].push(token);
                }
            }
        }

        let min_max: Vec<Option<(u32, u32)>> = block_tokens
            .iter()
            .map(|tokens| {
                if tokens.is_empty() {
                    None
                } else {
                    let min = tokens.iter().map(|t| t.0).min().unwrap();
                    let max = tokens.iter().map(|t| t.0).max().unwrap();
                    Some((min, max))
                }
            })
            .collect();

        // Forward order edges are all CFG edges except back edges to a block that dominates
        // their source. A back edge starts the next iteration and resets the sequence.
        let mut adj: Vec<Vec<BlockId>> = vec![Vec::new(); nblocks];
        for (bid, block) in f.blocks.iter() {
            if !self.is_reachable(bid) {
                continue;
            }
            if let Some(term) = &block.term {
                for branch in term.branches() {
                    let target = branch.target;
                    if !self.is_reachable(target) || self.dominates(target, bid) {
                        continue;
                    }
                    adj[block_index(bid)].push(target);
                }
            }
        }
        let mut forward = vec![vec![false; nblocks]; nblocks];
        for (start, _) in f.blocks.iter() {
            let si = block_index(start);
            if !self.is_reachable(start) {
                continue;
            }
            let mut stack = adj[si].clone();
            while let Some(next) = stack.pop() {
                let ni = block_index(next);
                if !forward[si][ni] {
                    forward[si][ni] = true;
                    stack.extend(adj[ni].iter().copied());
                }
            }
        }
        for (u, _) in f.blocks.iter() {
            let ui = block_index(u);
            let Some((_, u_max)) = min_max[ui] else {
                continue;
            };
            for (v, _) in f.blocks.iter() {
                let vi = block_index(v);
                if !forward[ui][vi] {
                    continue;
                }
                let Some((v_min, _)) = min_max[vi] else {
                    continue;
                };
                if u_max >= v_min {
                    self.error(
                        Some(u),
                        ErrorKind::OrderTokenOrder,
                        format!(
                            "order token {u_max} in {} does not precede order token {v_min} in reachable block {} along non-back edges",
                            block_name(f, u),
                            block_name(f, v)
                        ),
                    );
                }
            }
        }
    }

    fn check_order_token(
        &mut self,
        block: BlockId,
        token: OrderToken,
        prev: &mut Option<OrderToken>,
    ) {
        if let Some(p) = *prev
            && token <= p
        {
            self.error(
                Some(block),
                ErrorKind::OrderTokenOrder,
                format!(
                    "order token {} does not come after token {} in block execution order",
                    token.0, p.0
                ),
            );
        }
        *prev = Some(token);
        if let Some(first) = self.order_seen.get(&token).cloned() {
            self.error(
                Some(block),
                ErrorKind::DuplicateOrderToken,
                format!("order token {} is already used in {}", token.0, first),
            );
        } else {
            self.order_seen.insert(token, block_name(self.f, block));
        }
    }
}

fn contract_operands(op: &InstOp) -> Vec<ValueId> {
    match op {
        InstOp::ArraySetUnique {
            array,
            index,
            value,
            ..
        } => vec![*array, *index, *value],
        InstOp::Drop { value } => vec![*value],
        _ => Vec::new(),
    }
}

fn consumed_operands(op: &InstOp) -> Vec<ValueId> {
    if let InstOp::Move { value } = op {
        return vec![*value];
    }
    let Some(cid) = contract_for_op(op) else {
        return Vec::new();
    };
    let spec = contract(cid);
    let operands = contract_operands(op);
    spec.ownership
        .consumes
        .iter()
        .filter_map(|&i| operands.get(i).copied())
        .collect()
}

pub(crate) fn inst_used_values(inst: &Instruction) -> Vec<ValueId> {
    match &inst.op {
        InstOp::Const(_) | InstOp::Observe(_) => Vec::new(),
        InstOp::Binary { lhs, rhs, .. } | InstOp::FloatBinary { lhs, rhs, .. } => {
            vec![*lhs, *rhs]
        }
        InstOp::Unary { operand, .. } => vec![*operand],
        InstOp::Sqrt { value }
        | InstOp::FloatNeg { value }
        | InstOp::Share { value }
        | InstOp::Move { value }
        | InstOp::CopyValue { value } => vec![*value],
        InstOp::ArrayLen { array } => vec![*array],
        InstOp::ArrayGet {
            array,
            index,
            guard,
        } => vec![*array, *index, *guard],
        InstOp::ArrayGetProven { array, index } => vec![*array, *index],
        InstOp::ArraySetUnique {
            array,
            index,
            value,
            bounds_guard,
            unique_guard,
        } => unique_guard
            .iter()
            .copied()
            .chain([*array, *index, *value, *bounds_guard])
            .collect(),
        InstOp::ArraySetCopy {
            array,
            index,
            value,
            bounds_guard,
        } => vec![*array, *index, *value, *bounds_guard],
        InstOp::ArrayRepeat { value, len } => vec![*value, *len],
        InstOp::ArrayFromList { elems } => elems.clone(),
        InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => fields.clone(),
        InstOp::RecordGet { base, .. }
        | InstOp::EnumTag { value: base }
        | InstOp::EnumField { value: base, .. }
        | InstOp::OwnershipUnique { value: base } => {
            vec![*base]
        }
        InstOp::StringAppend { lhs, rhs } => vec![*lhs, *rhs],
        InstOp::Drop { value } | InstOp::Alias { value } => vec![*value],
        InstOp::RegionReset { .. } => Vec::new(),
        InstOp::DirectCall { args, .. } => args.clone(),
        InstOp::ReprConvert { value, .. } => vec![*value],
    }
}

pub(crate) fn term_used_values(term: &Terminator) -> Vec<ValueId> {
    let mut used = Vec::new();
    match term {
        Terminator::Br(branch) => used.extend(branch.args.iter().copied()),
        Terminator::CondBr {
            cond,
            then_branch,
            else_branch,
        } => {
            used.push(*cond);
            used.extend(then_branch.args.iter().copied());
            used.extend(else_branch.args.iter().copied());
        }
        Terminator::Guard { cond, pass, fail } => {
            used.push(*cond);
            if let Some(branch) = pass {
                used.extend(branch.args.iter().copied());
            }
            if let Some(branch) = fail {
                used.extend(branch.args.iter().copied());
            }
        }
        Terminator::Fail { error, .. } => used.push(*error),
        Terminator::Return { value } => used.push(*value),
        Terminator::Defect(defect) => match &defect.message {
            DefectMessage::None | DefectMessage::Static(_) => {}
            DefectMessage::Value(value) => used.push(*value),
            DefectMessage::ArraySetOutOfRange { index, size } => {
                used.push(*index);
                used.push(*size);
            }
        },
        Terminator::Unreachable => {}
    }
    used
}

fn push_record_error(
    errors: &mut Vec<VerifyError>,
    f: &Function,
    kind: ErrorKind,
    message: String,
) {
    errors.push(VerifyError {
        function: f.name.clone(),
        block: None,
        kind,
        message,
    });
}

fn check_derive(
    f: &Function,
    errors: &mut Vec<VerifyError>,
    target: ValueId,
    new_facts: &Facts,
    kind: FactKind,
    action: &FactAction,
) {
    let FactAction::Derive {
        fact,
        sources,
        rule,
    } = action
    else {
        return;
    };
    if fact.kind() != kind {
        push_record_error(
            errors,
            f,
            ErrorKind::FactDeriveInvalid,
            format!(
                "derive transition for {kind} carries a {} fact",
                fact.kind()
            ),
        );
    }
    if rule.trim().is_empty() {
        push_record_error(
            errors,
            f,
            ErrorKind::FactDeriveInvalid,
            format!("derive transition for {kind} has an empty rule"),
        );
    }
    if sources.is_empty() {
        push_record_error(
            errors,
            f,
            ErrorKind::FactDeriveInvalid,
            format!("derive transition for {kind} has no source values"),
        );
    }
    for &src in sources {
        if !value_exists_in(f, src) {
            push_record_error(
                errors,
                f,
                ErrorKind::FactDeriveInvalid,
                format!(
                    "derive transition for {kind} cites missing source {}",
                    value_name(f, src)
                ),
            );
        } else if src == target {
            push_record_error(
                errors,
                f,
                ErrorKind::FactDeriveInvalid,
                format!(
                    "derive transition for {kind} cites the replacement value {} itself",
                    value_name(f, src)
                ),
            );
        }
    }
    let new_fact = new_facts.fact(kind);
    if new_fact.as_ref() != Some(fact) {
        push_record_error(
            errors,
            f,
            ErrorKind::FactDeriveInvalid,
            format!(
                "derive transition for {kind} states a fact that does not match the replacement value {}",
                value_name(f, target)
            ),
        );
    }
}

/// Checks one rewrite record against a function. Used by [`verify_function`] and before a
/// value replacement is applied.
pub(crate) fn check_rewrite_record(f: &Function, record: &RewriteRecord) -> Vec<VerifyError> {
    let mut errors = Vec::new();
    let contract = &record.contract;
    if contract.rule.trim().is_empty() {
        push_record_error(
            &mut errors,
            f,
            ErrorKind::EmptyRuleName,
            "rewrite contract has an empty rule name".into(),
        );
    }
    if contract.fallback.is_none() {
        push_record_error(
            &mut errors,
            f,
            ErrorKind::MissingFallback,
            format!(
                "rewrite {} does not state a fallback for an unproved case",
                contract.rule
            ),
        );
    }
    let violated = contract.preserves.violated();
    if !violated.is_empty() {
        push_record_error(
            &mut errors,
            f,
            ErrorKind::UnsoundSemantics,
            format!(
                "rewrite {} does not preserve: {}",
                contract.rule,
                violated.join(", ")
            ),
        );
    }
    if !value_exists_in(f, record.from) {
        push_record_error(
            &mut errors,
            f,
            ErrorKind::StaleRewrite,
            format!(
                "rewrite source value %{} is not in the values arena",
                value_index(record.from)
            ),
        );
    }
    if !value_exists_in(f, record.to) {
        push_record_error(
            &mut errors,
            f,
            ErrorKind::StaleRewrite,
            format!(
                "rewrite replacement value %{} is not in the values arena",
                value_index(record.to)
            ),
        );
    }
    if !value_exists_in(f, record.from) || !value_exists_in(f, record.to) {
        return errors;
    }
    if record.from == record.to {
        push_record_error(
            &mut errors,
            f,
            ErrorKind::StaleRewrite,
            format!(
                "rewrite replaces value {} with itself",
                value_name(f, record.from)
            ),
        );
    }
    let old_facts = &f.values[record.from].facts;
    let new_facts = &f.values[record.to].facts;
    if old_facts != &record.old_facts {
        push_record_error(
            &mut errors,
            f,
            ErrorKind::StaleRewrite,
            format!(
                "old_facts of the rewrite of {} do not match its current facts",
                value_name(f, record.from)
            ),
        );
    }

    let mut by_kind: FxHashMap<FactKind, &FactTransition> = FxHashMap::default();
    for transition in &contract.facts {
        if by_kind.insert(transition.kind, transition).is_some() {
            push_record_error(
                &mut errors,
                f,
                ErrorKind::DuplicateFactTransition,
                format!(
                    "rewrite {} has two transitions for fact {}",
                    contract.rule, transition.kind
                ),
            );
        }
    }

    for kind in old_facts.present_kinds() {
        let Some(transition) = by_kind.get(&kind).copied() else {
            push_record_error(
                &mut errors,
                f,
                ErrorKind::SilentFactLoss,
                format!(
                    "fact {kind} of {} is present before the rewrite but has no keep / kill / derive transition",
                    value_name(f, record.from)
                ),
            );
            continue;
        };
        match &transition.action {
            FactAction::Keep => {
                let old_fact = old_facts.fact(kind);
                let new_fact = new_facts.fact(kind);
                if old_fact != new_fact {
                    push_record_error(
                        &mut errors,
                        f,
                        ErrorKind::FactKeepMismatch,
                        format!(
                            "keep transition for {kind}: the replacement {} does not carry the same fact as {}",
                            value_name(f, record.to),
                            value_name(f, record.from)
                        ),
                    );
                }
            }
            FactAction::Kill { reason } => {
                if reason.trim().is_empty() {
                    push_record_error(
                        &mut errors,
                        f,
                        ErrorKind::FactKillWithoutReason,
                        format!(
                            "kill transition for {kind} of {} has an empty reason",
                            value_name(f, record.from)
                        ),
                    );
                }
            }
            FactAction::Derive { .. } => {
                check_derive(
                    f,
                    &mut errors,
                    record.to,
                    new_facts,
                    kind,
                    &transition.action,
                );
            }
        }
        if matches!(kind, FactKind::Type | FactKind::Representation)
            && !matches!(transition.action, FactAction::Keep)
        {
            push_record_error(
                &mut errors,
                f,
                ErrorKind::FactKeepRequired,
                format!(
                    "the {kind} fact must be kept by a value replacement; represent a change with an explicit ReprConvert instruction"
                ),
            );
        }
    }

    for (kind, transition) in &by_kind {
        if old_facts.fact(*kind).is_some() {
            continue;
        }
        match &transition.action {
            FactAction::Derive { .. } => {
                let tr: &FactTransition = transition;
                check_derive(f, &mut errors, record.to, new_facts, *kind, &tr.action);
            }
            FactAction::Keep | FactAction::Kill { .. } => {
                push_record_error(
                    &mut errors,
                    f,
                    ErrorKind::FactActionWithoutFact,
                    format!(
                        "transition for {kind} names a fact that is not present on {}",
                        value_name(f, record.from)
                    ),
                );
            }
        }
    }

    errors
}
