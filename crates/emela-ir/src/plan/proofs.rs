//! Proof inference helpers shared by the planner and the public proof-analysis API.
//!
//! All analyses here are sound over-approximations: an absent range or size means unknown, and a
//! uniqueness proof is emitted only when the value's ownership token is statically unique and no
//! `Share` or aliasing flow can create another owner.

use std::collections::VecDeque;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::facts::{IntRange, Ownership, SizeFact, SizeRelation, SizeTerm, Type};
use crate::ir::{BinaryOp, BlockId, Branch, Const, Function, InstOp, Terminator, UnaryOp, ValueId};

fn i32_range(v: i32) -> IntRange {
    IntRange {
        lo: i128::from(v),
        hi: i128::from(v),
    }
}

fn fits_i32(lo: i128, hi: i128) -> Option<IntRange> {
    if lo <= hi && lo >= i128::from(i32::MIN) && hi <= i128::from(i32::MAX) {
        Some(IntRange { lo, hi })
    } else {
        None
    }
}

fn hull(a: IntRange, b: IntRange) -> IntRange {
    IntRange {
        lo: a.lo.min(b.lo),
        hi: a.hi.max(b.hi),
    }
}

fn join_opt(a: Option<IntRange>, b: Option<IntRange>) -> Option<IntRange> {
    match (a, b) {
        (Some(x), Some(y)) => Some(hull(x, y)),
        (Some(x), None) => Some(x),
        (None, Some(y)) => Some(y),
        (None, None) => None,
    }
}

fn eval_binary_range(
    op: BinaryOp,
    lhs: IntRange,
    rhs: IntRange,
    result_is_bool: bool,
) -> Option<IntRange> {
    if result_is_bool
        || matches!(
            op,
            BinaryOp::Eq
                | BinaryOp::Ne
                | BinaryOp::Lt
                | BinaryOp::Le
                | BinaryOp::Gt
                | BinaryOp::Ge
                | BinaryOp::And
                | BinaryOp::Or
        )
    {
        return Some(IntRange { lo: 0, hi: 1 });
    }
    match op {
        BinaryOp::Add => fits_i32(lhs.lo + rhs.lo, lhs.hi + rhs.hi),
        BinaryOp::Sub => fits_i32(lhs.lo - rhs.hi, lhs.hi - rhs.lo),
        BinaryOp::Mul => {
            let products = [
                lhs.lo * rhs.lo,
                lhs.lo * rhs.hi,
                lhs.hi * rhs.lo,
                lhs.hi * rhs.hi,
            ];
            let lo = *products.iter().min()?;
            let hi = *products.iter().max()?;
            fits_i32(lo, hi)
        }
        BinaryOp::Rem => {
            if lhs.lo == lhs.hi && rhs.lo == rhs.hi {
                let a = i32::try_from(lhs.lo).ok()?;
                let b = i32::try_from(rhs.lo).ok()?;
                if b == 0 || (a == i32::MIN && b == -1) {
                    None
                } else {
                    Some(i32_range(a % b))
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn push_size(sizes: &mut FxHashMap<ValueId, Vec<SizeFact>>, value: ValueId, fact: SizeFact) {
    let entry = sizes.entry(value).or_default();
    if !entry.contains(&fact) {
        entry.push(fact);
    }
}

fn infer_sizes(f: &Function) -> FxHashMap<ValueId, Vec<SizeFact>> {
    let mut sizes: FxHashMap<ValueId, Vec<SizeFact>> = FxHashMap::default();
    for (value, data) in f.values.iter() {
        sizes.insert(value, data.facts.sizes.clone());
    }
    for (_, block) in f.blocks.iter() {
        for inst in &block.insts {
            let Some(result) = inst.result else {
                continue;
            };
            match &inst.op {
                InstOp::ArrayFromList { elems } => {
                    let fact = SizeFact {
                        relation: SizeRelation::Equal,
                        other: SizeTerm::Const(elems.len() as u64),
                    };
                    push_size(&mut sizes, result, fact);
                }
                InstOp::ArrayRepeat { len, .. } => {
                    let len_value = f.blocks.iter().flat_map(|(_, b)| &b.insts).find_map(|i| {
                        if i.result == Some(*len) {
                            match &i.op {
                                InstOp::Const(Const::Int(n)) => Some(*n),
                                _ => None,
                            }
                        } else {
                            None
                        }
                    });
                    if let Some(n) = len_value {
                        let fact = SizeFact {
                            relation: SizeRelation::Equal,
                            other: SizeTerm::Const(n.max(0) as u64),
                        };
                        push_size(&mut sizes, result, fact);
                    }
                }
                InstOp::ArraySetUnique { array, .. } | InstOp::ArraySetCopy { array, .. } => {
                    let preserved = sizes.get(array).cloned().unwrap_or_default();
                    for fact in preserved {
                        push_size(&mut sizes, result, fact);
                    }
                }
                InstOp::Share { value }
                | InstOp::ReprConvert { value, .. }
                | InstOp::Alias { value } => {
                    let preserved = sizes.get(value).cloned().unwrap_or_default();
                    for fact in preserved {
                        push_size(&mut sizes, result, fact);
                    }
                }
                _ => {}
            }
        }
    }
    sizes
}

fn array_len_range_from_sizes(
    sizes: &[SizeFact],
    ranges: &FxHashMap<ValueId, Option<IntRange>>,
) -> Option<IntRange> {
    let max_i32 = i128::from(i32::MAX);
    let mut result: Option<IntRange> = None;
    for fact in sizes {
        let candidate = match (&fact.relation, &fact.other) {
            (SizeRelation::Equal, SizeTerm::Const(n)) => {
                if *n <= i32::MAX as u64 {
                    Some(IntRange {
                        lo: i128::from(*n),
                        hi: i128::from(*n),
                    })
                } else {
                    None
                }
            }
            (SizeRelation::Equal, SizeTerm::Int(v)) => ranges
                .get(v)
                .copied()
                .flatten()
                .map(|r| IntRange {
                    lo: r.lo.max(0),
                    hi: r.hi.min(max_i32),
                })
                .filter(|r| r.lo <= r.hi),
            (SizeRelation::AtMost, SizeTerm::Const(n)) => {
                if *n <= i32::MAX as u64 {
                    Some(IntRange {
                        lo: 0,
                        hi: i128::from(*n),
                    })
                } else {
                    Some(IntRange { lo: 0, hi: max_i32 })
                }
            }
            (SizeRelation::AtMost, SizeTerm::Int(v)) => ranges
                .get(v)
                .copied()
                .flatten()
                .map(|r| IntRange {
                    lo: 0,
                    hi: r.hi.min(max_i32),
                })
                .filter(|r| r.lo <= r.hi),
            (SizeRelation::LessThan, SizeTerm::Const(n)) => {
                let hi = i128::from(*n) - 1;
                if hi >= 0 {
                    Some(IntRange {
                        lo: 0,
                        hi: hi.min(max_i32),
                    })
                } else {
                    None
                }
            }
            (SizeRelation::LessThan, SizeTerm::Int(v)) => ranges
                .get(v)
                .copied()
                .flatten()
                .map(|r| IntRange {
                    lo: 0,
                    hi: (r.hi - 1).min(max_i32),
                })
                .filter(|r| r.lo <= r.hi),
            (SizeRelation::AtLeast, SizeTerm::Const(n)) => {
                if *n <= i32::MAX as u64 {
                    Some(IntRange {
                        lo: i128::from(*n),
                        hi: max_i32,
                    })
                } else {
                    None
                }
            }
            (SizeRelation::AtLeast, SizeTerm::Int(v)) => ranges
                .get(v)
                .copied()
                .flatten()
                .map(|r| IntRange {
                    lo: r.lo.max(0),
                    hi: max_i32,
                })
                .filter(|r| r.lo <= r.hi),
            _ => None,
        };
        if let Some(candidate) = candidate {
            result = Some(match result {
                Some(existing) => hull(existing, candidate),
                None => candidate,
            });
        }
    }
    result
}

fn incoming_args(f: &Function) -> FxHashMap<ValueId, Vec<ValueId>> {
    let mut incoming: FxHashMap<ValueId, Vec<ValueId>> = FxHashMap::default();
    for (_, block) in f.blocks.iter() {
        let Some(term) = &block.term else {
            continue;
        };
        let branches: Vec<&Branch> = match term {
            Terminator::Br(branch) => vec![branch],
            Terminator::CondBr {
                then_branch,
                else_branch,
                ..
            } => vec![then_branch, else_branch],
            Terminator::Guard { pass, fail, .. } => pass.iter().chain(fail.iter()).collect(),
            _ => Vec::new(),
        };
        for branch in branches {
            if (u32::from(branch.target.into_raw()) as usize) < f.blocks.len() {
                let target_block = &f.blocks[branch.target];
                for (param, arg) in target_block.params.iter().zip(branch.args.iter()) {
                    incoming.entry(*param).or_default().push(*arg);
                }
            }
        }
    }
    for args in incoming.values_mut() {
        args.sort_by_key(|v| u32::from(v.into_raw()));
        args.dedup();
    }
    incoming
}

/// Infers sound integer ranges and established size facts for every value.
///
/// Ranges from explicit `Facts::range` are trusted proofs. Other ranges are computed from
/// constants, arithmetic that cannot wrap, `ArrayLen` of a constant-size array, and the hull of
/// incoming branch arguments for block parameters. A loop whose range does not reach a stable
/// bounded fixed point is left unknown (`None`).
pub(super) fn infer_ranges_and_sizes(
    f: &Function,
) -> (
    FxHashMap<ValueId, Option<IntRange>>,
    FxHashMap<ValueId, Vec<SizeFact>>,
) {
    let sizes = infer_sizes(f);
    let incoming = incoming_args(f);
    let mut ranges: FxHashMap<ValueId, Option<IntRange>> = FxHashMap::default();
    let mut fact_ranges: FxHashMap<ValueId, IntRange> = FxHashMap::default();
    for (value, data) in f.values.iter() {
        if let Some(range) = data.facts.range {
            fact_ranges.insert(value, range);
            ranges.insert(value, Some(range));
        } else {
            ranges.insert(value, None);
        }
    }
    let mut defs: FxHashMap<ValueId, (BlockId, InstOp)> = FxHashMap::default();
    for (bid, block) in f.blocks.iter() {
        for inst in &block.insts {
            if let Some(result) = inst.result {
                defs.insert(result, (bid, inst.op.clone()));
            }
        }
    }
    let mut converged = false;
    let mut forced_unknown: FxHashSet<ValueId> = FxHashSet::default();
    for round in 0..48 {
        if round == 8 && !converged {
            // Widen values whose interval keeps growing (typically unbounded loop inductives) to
            // unknown so independent arithmetic in other blocks keeps its proof.
            let unstable: Vec<ValueId> = ranges
                .iter()
                .filter_map(|(value, range)| {
                    (!fact_ranges.contains_key(value) && range.is_some()).then_some(*value)
                })
                .collect();
            // Only force values that changed in the previous round; approximate by marking all
            // non-fact values that are block parameters or depend on block parameters in loops.
            for value in unstable {
                let is_param = f
                    .blocks
                    .iter()
                    .any(|(_, block)| block.params.contains(&value));
                let depends_on_param = defs.get(&value).is_some_and(|(_, op)| {
                    matches!(
                        op,
                        InstOp::Binary { lhs, rhs, .. }
                            if incoming.contains_key(lhs) || incoming.contains_key(rhs)
                    )
                });
                if is_param || depends_on_param {
                    forced_unknown.insert(value);
                    ranges.insert(value, None);
                }
            }
        }
        let mut changed = false;
        // Instruction-derived ranges.
        let values: Vec<ValueId> = f.values.iter().map(|(v, _)| v).collect();
        for value in values {
            if fact_ranges.contains_key(&value) || forced_unknown.contains(&value) {
                continue;
            }
            let candidate = match defs.get(&value) {
                Some((_, InstOp::Const(Const::Int(n)))) => i32::try_from(*n).ok().map(i32_range),
                Some((_, InstOp::Const(Const::Bool(b)))) => Some(i32_range(if *b { 1 } else { 0 })),
                Some((_, InstOp::Binary { op, lhs, rhs })) => {
                    let result_bool = f.values[value].facts.ty == Type::Bool;
                    match (
                        ranges.get(lhs).copied().flatten(),
                        ranges.get(rhs).copied().flatten(),
                    ) {
                        (Some(l), Some(r)) => eval_binary_range(*op, l, r, result_bool),
                        _ => None,
                    }
                }
                Some((_, InstOp::Unary { op, operand })) => {
                    match ranges.get(operand).copied().flatten() {
                        Some(r) => match op {
                            UnaryOp::Not => Some(IntRange { lo: 0, hi: 1 }),
                            UnaryOp::Neg => fits_i32(-r.hi, -r.lo),
                        },
                        None => None,
                    }
                }
                Some((_, InstOp::ArrayLen { array })) => {
                    let array_sizes = sizes.get(array).cloned().unwrap_or_default();
                    array_len_range_from_sizes(&array_sizes, &ranges)
                }
                Some((
                    _,
                    InstOp::Alias { value: source } | InstOp::ReprConvert { value: source, .. },
                )) => ranges.get(source).copied().flatten(),
                _ => None,
            };
            let old = ranges.get(&value).copied().flatten();
            let next = join_opt(old, candidate);
            if next != old {
                ranges.insert(value, next);
                changed = true;
            }
        }
        // Block-parameter ranges join all incoming arguments.
        for (_, block) in f.blocks.iter() {
            for param in &block.params {
                if fact_ranges.contains_key(param) || forced_unknown.contains(param) {
                    continue;
                }
                let Some(args) = incoming.get(param) else {
                    continue;
                };
                if args.is_empty() {
                    continue;
                }
                let mut joined: Option<IntRange> = None;
                let mut all = true;
                for arg in args {
                    match ranges.get(arg).copied().flatten() {
                        Some(range) => joined = join_opt(joined, Some(range)),
                        None => {
                            all = false;
                            break;
                        }
                    }
                }
                if !all {
                    continue;
                }
                let old = ranges.get(param).copied().flatten();
                let next = join_opt(old, joined);
                if next != old {
                    ranges.insert(*param, next);
                    changed = true;
                }
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        // Widen remaining unstable non-fact ranges to unknown rather than publishing an unstable
        // interval.
        for (value, data) in f.values.iter() {
            if !fact_ranges.contains_key(&value) && data.facts.range.is_none() {
                ranges.insert(value, None);
            }
        }
    }
    for value in forced_unknown {
        ranges.insert(value, None);
    }
    (ranges, sizes)
}

/// Proves shared-free single ownership for values whose token is unique and unaffected by a
/// `Share`, including branch and loop parameters whose incoming arguments are all proven unique.
pub(super) fn compute_unique_proof(
    f: &Function,
    share_counts: &FxHashMap<ValueId, u32>,
) -> FxHashMap<ValueId, bool> {
    let incoming = incoming_args(f);
    let shares = |value: ValueId| share_counts.get(&value).copied().unwrap_or(0);
    let mut proven: FxHashMap<ValueId, bool> = FxHashMap::default();
    for (value, data) in f.values.iter() {
        let seed = data.facts.ownership == Some(Ownership::Unique) && shares(value) == 0;
        proven.insert(value, seed);
    }
    // Identity aliases of a proven-unique value remain proven unique.
    let mut defs: FxHashMap<ValueId, InstOp> = FxHashMap::default();
    for (_, block) in f.blocks.iter() {
        for inst in &block.insts {
            if let Some(result) = inst.result {
                defs.insert(result, inst.op.clone());
            }
        }
    }
    let mut queue: VecDeque<ValueId> = proven
        .iter()
        .filter_map(|(v, ok)| ok.then_some(*v))
        .collect();
    let mut queued: FxHashSet<ValueId> = queue.iter().copied().collect();
    let mut dependents: FxHashMap<ValueId, Vec<ValueId>> = FxHashMap::default();
    for (value, op) in &defs {
        match op {
            InstOp::Alias { value: source } | InstOp::ReprConvert { value: source, .. } => {
                dependents.entry(*source).or_default().push(*value);
            }
            _ => {}
        }
    }
    for (param, args) in &incoming {
        for arg in args {
            if arg != param {
                dependents.entry(*arg).or_default().push(*param);
            }
        }
    }
    let param_ready = |param: ValueId, proven: &FxHashMap<ValueId, bool>| -> bool {
        if shares(param) != 0 {
            return false;
        }
        let Some(args) = incoming.get(&param) else {
            return false;
        };
        if args.is_empty() {
            return false;
        }
        args.iter().all(|arg| {
            *arg == param || (proven.get(arg).copied().unwrap_or(false) && shares(*arg) == 0)
        })
    };
    // Seed parameters whose non-self incoming arguments are already proven.
    for param in incoming.keys() {
        if !proven.get(param).copied().unwrap_or(false) && param_ready(*param, &proven) {
            proven.insert(*param, true);
            if queued.insert(*param) {
                queue.push_back(*param);
            }
        }
    }
    while let Some(value) = queue.pop_front() {
        queued.remove(&value);
        if let Some(targets) = dependents.get(&value).cloned() {
            for target in targets {
                if proven.get(&target).copied().unwrap_or(false) {
                    continue;
                }
                let is_param = incoming.contains_key(&target);
                let can_prove = if is_param {
                    param_ready(target, &proven)
                } else {
                    shares(target) == 0
                        && matches!(
                            defs.get(&target),
                            Some(InstOp::Alias { .. } | InstOp::ReprConvert { .. })
                        )
                };
                if can_prove {
                    proven.insert(target, true);
                    if queued.insert(target) {
                        queue.push_back(target);
                    }
                }
            }
        }
    }
    proven
}
