//! Static pure-data ownership planning and verification.
//!
//! Pure-data values are values: an array or aggregate copy is independent, and a mutation must
//! never be observable through another live value. This module proves a static ownership plan for
//! pure-data loop kernels that mutate arrays, replacing runtime reference counts, owner-count
//! probes and shared tokens with explicit entry copies, explicit aliasing copies and statically
//! resolved copy-on-write arms. Every decision is derived deterministically from the source
//! function and the shared analysis; the planner records it in the plan and the verifier re-runs
//! the same analysis and requires exact agreement.

use rustc_hash::{FxHashMap, FxHashSet};

use crate::facts::{Ownership, Repr, Scalar, Type};
use crate::ir::*;

use super::cfg::Cfg;
use super::ir::*;
use super::planner::FunctionAnalysis;

/// One field access in a recursive aggregate path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum FieldKey {
    Record(usize),
    Sum(usize, usize),
}

type Path = Vec<FieldKey>;

struct ProbeInfo {
    block: BlockId,
    inst_index: usize,
    probe: ValueId,
    array: ValueId,
}

fn ix_value(v: ValueId) -> usize {
    u32::from(v.into_raw()) as usize
}

fn ix_block(b: BlockId) -> usize {
    u32::from(b.into_raw()) as usize
}

fn inst_used_values(op: &InstOp) -> Vec<ValueId> {
    match op {
        InstOp::Const(_) | InstOp::Observe(_) | InstOp::RegionReset { .. } => Vec::new(),
        InstOp::Binary { lhs, rhs, .. } | InstOp::FloatBinary { lhs, rhs, .. } => {
            vec![*lhs, *rhs]
        }
        InstOp::Unary { operand, .. } => vec![*operand],
        InstOp::FloatNeg { value }
        | InstOp::Sqrt { value }
        | InstOp::Share { value }
        | InstOp::Drop { value }
        | InstOp::Alias { value }
        | InstOp::Move { value }
        | InstOp::CopyValue { value }
        | InstOp::ReprConvert { value, .. }
        | InstOp::OwnershipUnique { value } => vec![*value],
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
        } => {
            let mut out = vec![*array, *index, *value, *bounds_guard];
            if let Some(g) = unique_guard {
                out.push(*g);
            }
            out
        }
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
        | InstOp::EnumField { value: base, .. } => vec![*base],
        InstOp::StringAppend { lhs, rhs } => vec![*lhs, *rhs],
        InstOp::DirectCall { args, .. } => args.clone(),
    }
}

fn term_used_values(term: &Terminator) -> Vec<ValueId> {
    let mut out = Vec::new();
    match term {
        Terminator::Br(branch) => out.extend(branch.args.iter().copied()),
        Terminator::CondBr {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push(*cond);
            out.extend(then_branch.args.iter().copied());
            out.extend(else_branch.args.iter().copied());
        }
        Terminator::Guard { cond, pass, fail } => {
            out.push(*cond);
            if let Some(b) = pass {
                out.extend(b.args.iter().copied());
            }
            if let Some(b) = fail {
                out.extend(b.args.iter().copied());
            }
        }
        Terminator::Defect(defect) => match &defect.message {
            DefectMessage::None | DefectMessage::Static(_) => {}
            DefectMessage::Value(v) => out.push(*v),
            DefectMessage::ArraySetOutOfRange { index, size } => {
                out.push(*index);
                out.push(*size);
            }
        },
        Terminator::Fail { error, .. } => out.push(*error),
        Terminator::Return { value } => out.push(*value),
        Terminator::Unreachable => {}
    }
    out
}

fn holds_managed_heap(ty: &Type) -> bool {
    ty.holds_heap_reference() && !matches!(ty, Type::String | Type::Error)
}

/// Static pure-data ownership tracks array storage with field paths. Strings and errors have
/// reference/arena semantics outside that model, including when they appear inside an array,
/// record or sum; a type containing either keeps the reference-counted path.
fn static_pure_data_type(ty: &Type) -> bool {
    match ty {
        Type::Int | Type::Bool | Type::Float => true,
        Type::String | Type::Error => false,
        Type::Array(elem) => static_pure_data_type(elem),
        Type::Record(fields) => fields.iter().all(static_pure_data_type),
        Type::Sum(variants) => variants
            .iter()
            .all(|fields| fields.iter().all(static_pure_data_type)),
    }
}

fn leaf_paths(ty: &Type, prefix: &mut Path, out: &mut Vec<Path>) {
    match ty {
        Type::Array(_) => out.push(prefix.clone()),
        Type::Record(fields) => {
            for (index, field) in fields.iter().enumerate() {
                if holds_managed_heap(field) {
                    prefix.push(FieldKey::Record(index));
                    leaf_paths(field, prefix, out);
                    prefix.pop();
                }
            }
        }
        Type::Sum(variants) => {
            for (variant, fields) in variants.iter().enumerate() {
                for (index, field) in fields.iter().enumerate() {
                    if holds_managed_heap(field) {
                        prefix.push(FieldKey::Sum(variant, index));
                        leaf_paths(field, prefix, out);
                        prefix.pop();
                    }
                }
            }
        }
        _ => {}
    }
}

fn value_leaf_paths(ty: &Type) -> Vec<Path> {
    let mut out = Vec::new();
    let mut prefix = Vec::new();
    leaf_paths(ty, &mut prefix, &mut out);
    out.sort();
    out.dedup();
    out
}

fn has_managed_heap(ty: &Type) -> bool {
    !value_leaf_paths(ty).is_empty()
}

struct Liveness {
    live_in: FxHashMap<BlockId, FxHashSet<ValueId>>,
    live_after: FxHashMap<(BlockId, usize), FxHashSet<ValueId>>,
}

fn compute_liveness(f: &Function, cfg: &Cfg) -> Liveness {
    let mut block_use: FxHashMap<BlockId, FxHashSet<ValueId>> = FxHashMap::default();
    let mut block_def: FxHashMap<BlockId, FxHashSet<ValueId>> = FxHashMap::default();
    let blocks: Vec<BlockId> = f.blocks.iter().map(|(b, _)| b).collect();
    for &bid in &blocks {
        let block = &f.blocks[bid];
        let mut def = FxHashSet::default();
        let mut uses = FxHashSet::default();
        for p in &block.params {
            def.insert(*p);
        }
        for inst in &block.insts {
            for v in inst_used_values(&inst.op) {
                if !def.contains(&v) {
                    uses.insert(v);
                }
            }
            if let Some(r) = inst.result {
                def.insert(r);
            }
        }
        if let Some(term) = &block.term {
            for v in term_used_values(term) {
                if !def.contains(&v) {
                    uses.insert(v);
                }
            }
        }
        block_use.insert(bid, uses);
        block_def.insert(bid, def);
    }
    let mut live_in: FxHashMap<BlockId, FxHashSet<ValueId>> =
        blocks.iter().map(|&b| (b, FxHashSet::default())).collect();
    let mut live_out: FxHashMap<BlockId, FxHashSet<ValueId>> =
        blocks.iter().map(|&b| (b, FxHashSet::default())).collect();
    loop {
        let mut changed = false;
        for &bid in blocks.iter().rev() {
            let mut out: FxHashSet<ValueId> = FxHashSet::default();
            for &succ in cfg.succ_of(bid) {
                if let Some(si) = live_in.get(&succ) {
                    out.extend(si.iter().copied());
                }
            }
            let mut input = block_use.get(&bid).cloned().unwrap_or_default();
            for v in &out {
                if !block_def.get(&bid).is_some_and(|d| d.contains(v)) {
                    input.insert(*v);
                }
            }
            if live_out.get(&bid) != Some(&out) {
                live_out.insert(bid, out);
                changed = true;
            }
            if live_in.get(&bid) != Some(&input) {
                live_in.insert(bid, input);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let live_after = {
        let mut live_after: FxHashMap<(BlockId, usize), FxHashSet<ValueId>> = FxHashMap::default();
        for (bid, block) in f.blocks.iter() {
            let mut live = live_out.get(&bid).cloned().unwrap_or_default();
            if let Some(term) = &block.term {
                for v in term_used_values(term) {
                    live.insert(v);
                }
            }
            for (ii, inst) in block.insts.iter().enumerate().rev() {
                live_after.insert((bid, ii), live.clone());
                for v in inst_used_values(&inst.op) {
                    live.insert(v);
                }
                if let Some(r) = inst.result {
                    live.remove(&r);
                }
            }
        }
        live_after
    };
    Liveness {
        live_in,
        live_after,
    }
}

fn recognize_probes(f: &Function) -> Option<Vec<ProbeInfo>> {
    let mut probes = Vec::new();
    for (bid, block) in f.blocks.iter() {
        for (ii, inst) in block.insts.iter().enumerate() {
            let InstOp::OwnershipUnique { value: array } = inst.op else {
                continue;
            };
            let probe = inst.result?;
            let Terminator::Guard {
                cond,
                pass: Some(pass),
                fail: Some(fail),
            } = block.term.as_ref()?
            else {
                return None;
            };
            if *cond != probe || !pass.args.is_empty() || !fail.args.is_empty() {
                return None;
            }
            let pass_block = &f.blocks[pass.target];
            let fail_block = &f.blocks[fail.target];
            if pass_block.insts.len() != 1 || fail_block.insts.len() != 1 {
                return None;
            }
            let unique_inst = &pass_block.insts[0];
            let InstOp::ArraySetUnique {
                array: ua,
                index,
                value,
                bounds_guard,
                unique_guard: Some(ug),
            } = unique_inst.op
            else {
                return None;
            };
            if ua != array || ug != probe {
                return None;
            }
            let unique_result = unique_inst.result?;
            let Some(Terminator::Br(unique_br)) = pass_block.term.as_ref() else {
                return None;
            };
            let copy_inst = &fail_block.insts[0];
            let InstOp::ArraySetCopy {
                array: ca,
                index: ci,
                value: cv,
                bounds_guard: cg,
            } = copy_inst.op
            else {
                return None;
            };
            if ca != array || ci != index || cv != value || cg != bounds_guard {
                return None;
            }
            let copy_result = copy_inst.result?;
            let Some(Terminator::Br(copy_br)) = fail_block.term.as_ref() else {
                return None;
            };
            if unique_br.target != copy_br.target
                || unique_br.args.len() != 1
                || unique_br.args[0] != unique_result
                || copy_br.args.len() != 1
                || copy_br.args[0] != copy_result
            {
                return None;
            }
            let join = &f.blocks[unique_br.target];
            if join.params.len() != 1 {
                return None;
            }
            // The probe result may only be used by the guard condition and the unique store's
            // uniqueness guard. Any other use observes ownership counts directly and keeps the
            // original reference-counted path.
            let mut uses = 0usize;
            for (_, b) in f.blocks.iter() {
                for inst in &b.insts {
                    for v in inst_used_values(&inst.op) {
                        if v == probe {
                            uses += 1;
                        }
                    }
                }
                if let Some(term) = &b.term {
                    for v in term_used_values(term) {
                        if v == probe {
                            uses += 1;
                        }
                    }
                }
            }
            if uses != 2 {
                return None;
            }
            probes.push(ProbeInfo {
                block: bid,
                inst_index: ii,
                probe,
                array,
            });
        }
    }
    probes.sort_by_key(|p| (ix_block(p.block), p.inst_index));
    Some(probes)
}

/// Outcome of the static ownership planning attempt for one function.
pub(super) struct StaticAnalysis {
    pub plan: StaticOwnershipPlan,
}

type OwnedMap = FxHashMap<(ValueId, Path), bool>;

fn owned_at(map: &OwnedMap, value: ValueId, path: &Path) -> Option<bool> {
    map.get(&(value, path.clone())).copied()
}

fn all_owned(map: &OwnedMap, value: ValueId, ty: &Type) -> bool {
    let leaves = value_leaf_paths(ty);
    leaves
        .iter()
        .all(|path| owned_at(map, value, path) == Some(true))
}

fn prefix_owned(map: &OwnedMap, base: ValueId, base_ty: &Type, field_key: FieldKey) -> bool {
    let field_ty = match (base_ty, field_key) {
        (Type::Record(fields), FieldKey::Record(i)) => fields.get(i),
        (Type::Sum(variants), FieldKey::Sum(v, i)) => variants.get(v).and_then(|f| f.get(i)),
        _ => None,
    };
    let Some(field_ty) = field_ty else {
        return false;
    };
    let mut leaves = Vec::new();
    let mut prefix = Vec::new();
    leaf_paths(field_ty, &mut prefix, &mut leaves);
    if leaves.is_empty() {
        return true;
    }
    leaves.iter().all(|suffix| {
        let mut path = vec![field_key];
        path.extend(suffix.iter().copied());
        owned_at(map, base, &path) == Some(true)
    })
}

#[allow(clippy::too_many_arguments)]
fn recompute_owned(
    f: &Function,
    entry_copies: &FxHashSet<ValueId>,
    share_copy: &FxHashMap<(BlockId, usize), bool>,
    construction_copy: &FxHashMap<(BlockId, usize, usize), bool>,
    extraction_copy: &FxHashSet<ValueId>,
    incoming: &FxHashMap<ValueId, Vec<ValueId>>,
    defs: &FxHashMap<ValueId, (BlockId, usize)>,
    block_params: &FxHashSet<ValueId>,
    blocked_params: &FxHashSet<ValueId>,
    current: &OwnedMap,
) -> OwnedMap {
    let mut next: OwnedMap = FxHashMap::default();
    for (value, data) in f.values.iter() {
        let ty = &data.facts.ty;
        let paths = value_leaf_paths(ty);
        if paths.is_empty() {
            continue;
        }
        if entry_copies.contains(&value) {
            for path in &paths {
                next.insert((value, path.clone()), true);
            }
            continue;
        }
        if block_params.contains(&value) {
            if blocked_params.contains(&value) {
                continue;
            }
            let Some(args) = incoming.get(&value) else {
                continue;
            };
            if args.is_empty() {
                continue;
            }
            for path in &paths {
                // A parameter is owned only when every reachable incoming argument proves the
                // same field path owned. Missing knowledge is not owned, and an empty incoming
                // set proves nothing.
                let all_true = args
                    .iter()
                    .all(|arg| owned_at(current, *arg, path) == Some(true));
                if all_true {
                    next.insert((value, path.clone()), true);
                }
            }
            continue;
        }
        let def = defs.get(&value).copied();
        match def {
            None => {
                if data.facts.ownership == Some(Ownership::Unique) {
                    for path in &paths {
                        next.insert((value, path.clone()), true);
                    }
                }
            }
            Some((bid, ii)) => {
                let inst = &f.blocks[bid].insts[ii];
                match &inst.op {
                    InstOp::ArrayRepeat { .. } | InstOp::ArrayFromList { .. } => {
                        if matches!(data.facts.ty, Type::Array(_)) {
                            next.insert((value, Vec::new()), true);
                        }
                    }
                    InstOp::ArraySetCopy { .. } | InstOp::ArraySetUnique { .. } => {
                        if matches!(data.facts.ty, Type::Array(_)) {
                            next.insert((value, Vec::new()), true);
                        }
                    }
                    InstOp::Share { value: source } => {
                        if matches!(data.facts.ty, Type::Array(_)) {
                            let copy = share_copy.get(&(bid, ii)).copied().unwrap_or(true);
                            let owned =
                                copy || owned_at(current, *source, &Vec::new()) == Some(true);
                            if owned {
                                next.insert((value, Vec::new()), true);
                            }
                        }
                    }
                    InstOp::RecordNew { fields } => {
                        for path in &paths {
                            let Some(FieldKey::Record(field_index)) = path.first().copied() else {
                                continue;
                            };
                            let Some(field) = fields.get(field_index).copied() else {
                                continue;
                            };
                            let copied = construction_copy
                                .get(&(bid, ii, field_index))
                                .copied()
                                .unwrap_or(true);
                            let owned = copied || {
                                let suffix = path[1..].to_vec();
                                owned_at(current, field, &suffix) == Some(true)
                            };
                            if owned {
                                next.insert((value, path.clone()), true);
                            }
                        }
                    }
                    InstOp::EnumNew { variant, fields } => {
                        for path in &paths {
                            let Some(FieldKey::Sum(pv, field_index)) = path.first().copied() else {
                                continue;
                            };
                            if pv != *variant {
                                // The constructed variant has no such field, so ownership of that
                                // inactive field path is vacuously true and names no storage.
                                next.insert((value, path.clone()), true);
                                continue;
                            }
                            let Some(field) = fields.get(field_index).copied() else {
                                continue;
                            };
                            let copied = construction_copy
                                .get(&(bid, ii, field_index))
                                .copied()
                                .unwrap_or(true);
                            let owned = copied || {
                                let suffix = path[1..].to_vec();
                                owned_at(current, field, &suffix) == Some(true)
                            };
                            if owned {
                                next.insert((value, path.clone()), true);
                            }
                        }
                    }
                    InstOp::RecordGet { base, index } => {
                        let copied = extraction_copy.contains(&value);
                        for path in &paths {
                            let owned = copied || {
                                let mut base_path = vec![FieldKey::Record(*index)];
                                base_path.extend(path.iter().copied());
                                owned_at(current, *base, &base_path) == Some(true)
                            };
                            if owned {
                                next.insert((value, path.clone()), true);
                            }
                        }
                    }
                    InstOp::EnumField {
                        value: base,
                        variant,
                        index,
                    } => {
                        let copied = extraction_copy.contains(&value);
                        for path in &paths {
                            let owned = copied || {
                                let mut base_path = vec![FieldKey::Sum(*variant, *index)];
                                base_path.extend(path.iter().copied());
                                owned_at(current, *base, &base_path) == Some(true)
                            };
                            if owned {
                                next.insert((value, path.clone()), true);
                            }
                        }
                    }
                    InstOp::ArrayGet { .. } | InstOp::ArrayGetProven { .. } => {
                        if extraction_copy.contains(&value) {
                            for path in &paths {
                                next.insert((value, path.clone()), true);
                            }
                        }
                    }
                    _ => {
                        if data.facts.ownership == Some(Ownership::Unique) {
                            for path in &paths {
                                next.insert((value, path.clone()), true);
                            }
                        }
                    }
                }
            }
        }
    }
    next
}

fn allowed_successors<'a>(
    block: &'a Block,
    probe_resolutions: &FxHashMap<ValueId, StaticProbeResolution>,
) -> Vec<&'a Branch> {
    match &block.term {
        Some(Terminator::Br(branch)) => vec![branch],
        Some(Terminator::CondBr {
            then_branch,
            else_branch,
            ..
        }) => vec![then_branch, else_branch],
        Some(Terminator::Guard { cond, pass, fail }) => {
            match probe_resolutions.get(cond).copied() {
                Some(StaticProbeResolution::AlwaysPass) => pass.iter().collect(),
                Some(StaticProbeResolution::AlwaysFail) => fail.iter().collect(),
                None => pass.iter().chain(fail.iter()).collect(),
            }
        }
        _ => Vec::new(),
    }
}

fn compute_reachable(
    f: &Function,
    probe_resolutions: &FxHashMap<ValueId, StaticProbeResolution>,
) -> (FxHashSet<BlockId>, FxHashMap<ValueId, Vec<ValueId>>) {
    let mut reachable: FxHashSet<BlockId> = FxHashSet::default();
    if f.block_exists(f.entry) {
        let mut stack = vec![f.entry];
        reachable.insert(f.entry);
        while let Some(block) = stack.pop() {
            for branch in allowed_successors(&f.blocks[block], probe_resolutions) {
                if f.block_exists(branch.target) && reachable.insert(branch.target) {
                    stack.push(branch.target);
                }
            }
        }
    }
    let mut incoming: FxHashMap<ValueId, Vec<ValueId>> = FxHashMap::default();
    for (bid, block) in f.blocks.iter() {
        if !reachable.contains(&bid) {
            continue;
        }
        for branch in allowed_successors(block, probe_resolutions) {
            if !f.block_exists(branch.target) || !reachable.contains(&branch.target) {
                continue;
            }
            let target = &f.blocks[branch.target];
            for (pidx, arg) in branch.args.iter().enumerate() {
                if let Some(param) = target.params.get(pidx) {
                    incoming.entry(*param).or_default().push(*arg);
                }
            }
        }
    }
    (reachable, incoming)
}

fn destructured_base(f: &Function, base: ValueId, ty: &Type) -> bool {
    if !matches!(ty, Type::Record(_) | Type::Sum(_)) {
        return false;
    }
    let mut used = false;
    for (_, block) in f.blocks.iter() {
        for inst in &block.insts {
            let op_uses = inst_used_values(&inst.op);
            if !op_uses.contains(&base) {
                continue;
            }
            let ok = match &inst.op {
                InstOp::EnumTag { value } => *value == base,
                InstOp::EnumField { value, .. } => *value == base,
                InstOp::RecordGet { base: b, .. } => *b == base,
                _ => false,
            };
            if !ok {
                return false;
            }
            used = true;
        }
        if let Some(term) = &block.term
            && term_used_values(term).contains(&base)
        {
            return false;
        }
    }
    used
}

fn param_entry_copy_safe(f: &Function, cfg: &Cfg, param: ValueId) -> bool {
    let blocks: Vec<BlockId> = f.blocks.iter().map(|(b, _)| b).collect();
    let mut reach_from: FxHashMap<BlockId, FxHashSet<BlockId>> = FxHashMap::default();
    for &start in &blocks {
        let mut seen = FxHashSet::default();
        let mut stack = vec![start];
        seen.insert(start);
        while let Some(b) = stack.pop() {
            for &next in cfg.succ_of(b) {
                if f.block_exists(next) && seen.insert(next) {
                    stack.push(next);
                }
            }
        }
        reach_from.insert(start, seen);
    }
    let mut reachable_from_entry = FxHashSet::default();
    if f.block_exists(f.entry) {
        let mut stack = vec![f.entry];
        reachable_from_entry.insert(f.entry);
        while let Some(b) = stack.pop() {
            for &next in cfg.succ_of(b) {
                if f.block_exists(next) && reachable_from_entry.insert(next) {
                    stack.push(next);
                }
            }
        }
    }
    let mut mutations: Vec<(BlockId, usize)> = Vec::new();
    for (bid, block) in f.blocks.iter() {
        if !reachable_from_entry.contains(&bid) {
            continue;
        }
        for (ii, inst) in block.insts.iter().enumerate() {
            if matches!(inst.op, InstOp::ArraySetUnique { .. }) {
                mutations.push((bid, ii));
            }
        }
    }
    let mut observations: Vec<(BlockId, usize)> = Vec::new();
    for (bid, block) in f.blocks.iter() {
        if !reachable_from_entry.contains(&bid) {
            continue;
        }
        for (ii, inst) in block.insts.iter().enumerate() {
            if matches!(&inst.op, InstOp::OwnershipUnique { value } if *value == param) {
                continue;
            }
            let used = inst_used_values(&inst.op);
            let mut remaining = used.iter().filter(|v| **v == param).count();
            if let InstOp::ArraySetUnique { array, .. } = &inst.op
                && *array == param
                && remaining > 0
            {
                remaining -= 1;
            }
            if remaining > 0 {
                observations.push((bid, ii));
            }
        }
        if let Some(term) = &block.term
            && term_used_values(term).contains(&param)
        {
            observations.push((bid, block.insts.len()));
        }
    }
    for &(mut_bid, mut_ii) in &mutations {
        for &(obs_bid, obs_ii) in &observations {
            if mut_bid == obs_bid {
                if mut_ii < obs_ii {
                    return false;
                }
            } else if reach_from
                .get(&mut_bid)
                .is_some_and(|set| set.contains(&obs_bid))
            {
                return false;
            }
        }
    }
    true
}

/// Computes the static pure-data ownership plan for one function, or returns `None` when the
/// function is outside the statically managed pure-data fragment.
pub(super) fn plan_static_ownership(
    f: &Function,
    metadata: &FunctionMetadata,
    analysis: &FunctionAnalysis,
) -> Option<StaticAnalysis> {
    if !analysis
        .obligations
        .values()
        .all(|obligations| obligations.is_pure_data())
    {
        return None;
    }
    if !metadata
        .type_obligations
        .iter()
        .all(|(_, obligations)| obligations.is_pure_data())
    {
        return None;
    }
    if metadata
        .value_escape
        .values()
        .any(|escape| *escape == EscapeState::Unknown)
    {
        return None;
    }
    if !analysis.constraints.may_fail.is_false()
        || !analysis.constraints.may_suspend.is_false()
        || analysis.constraints.host_interaction
        || analysis.constraints.has_with_release
    {
        return None;
    }
    let cfg = Cfg::new(f);
    if cfg.loops.is_empty() {
        return None;
    }
    if !static_pure_data_type(&f.ret_ty) {
        return None;
    }
    if !metadata
        .type_obligations
        .iter()
        .all(|(ty, _)| static_pure_data_type(ty))
    {
        return None;
    }
    for (_, data) in f.values.iter() {
        if !static_pure_data_type(&data.facts.ty) || data.facts.region.is_some() {
            return None;
        }
        // Static mode keeps the source value and its facts unchanged except proved unique
        // ownership, and emits no representation conversion for an array. An array value without
        // an element layout fact cannot acquire one in static mode, so it stays non-static.
        if matches!(data.facts.ty, Type::Array(_)) && data.facts.element_layout.is_none() {
            return None;
        }
        // Static mode forbids reachable representation conversions. Managed heap values keep
        // their input representation in the static strategy, but pure scalar and record values
        // use the planner's natural representation, so an input with a non-natural
        // representation would require a conversion during materialisation.
        let natural = match &data.facts.ty {
            Type::Int | Type::Bool => data.facts.repr == Repr::Scalar(Scalar::I32),
            Type::Float => data.facts.repr == Repr::Scalar(Scalar::F64),
            Type::Record(_) if !has_managed_heap(&data.facts.ty) => {
                data.facts.repr == Repr::InlineAggregate
            }
            _ => true,
        };
        if !natural {
            return None;
        }
    }
    let mut has_mutation = false;
    let mut has_share_or_probe = false;
    let mut defs: FxHashMap<ValueId, (BlockId, usize)> = FxHashMap::default();
    let mut block_params: FxHashSet<ValueId> = FxHashSet::default();
    for (bid, block) in f.blocks.iter() {
        for param in &block.params {
            block_params.insert(*param);
        }
        if matches!(block.term, Some(Terminator::Fail { .. })) {
            return None;
        }
        for (ii, inst) in block.insts.iter().enumerate() {
            if let Some(r) = inst.result {
                defs.insert(r, (bid, ii));
            }
            match &inst.op {
                InstOp::DirectCall { .. }
                | InstOp::Observe(_)
                | InstOp::ReprConvert { .. }
                | InstOp::RegionReset { .. }
                | InstOp::Alias { .. }
                | InstOp::StringAppend { .. }
                | InstOp::Move { .. }
                | InstOp::CopyValue { .. } => return None,
                InstOp::ArraySetUnique { .. } | InstOp::ArraySetCopy { .. } => {
                    has_mutation = true;
                }
                InstOp::Share { .. } | InstOp::OwnershipUnique { .. } => {
                    has_share_or_probe = true;
                }
                _ => {}
            }
        }
    }
    if !has_mutation || !has_share_or_probe {
        return None;
    }
    let probes = recognize_probes(f)?;

    // Entry copies: every heap-bearing parameter with any non-read-only use is copied once at
    // entry. Pure read-only parameters remain shared borrowed views.
    let mut entry_copies: Vec<ValueId> = Vec::new();
    let mut entry_copy_set: FxHashSet<ValueId> = FxHashSet::default();
    for &param in &f.params {
        let ty = &f.values[param].facts.ty;
        if !has_managed_heap(ty) {
            continue;
        }
        let uses = analysis.uses.get(&param).cloned().unwrap_or_default();
        let read_only = uses.mutations == 0
            && uses.drops == 0
            && uses.shares == 0
            && uses.stores == 0
            && uses.returns == 0
            && uses.failures == 0
            && uses.defect_reads == 0
            && uses.passed_to_call == 0
            && !uses.call_mutates
            && !uses.call_escaping
            && !uses.call_escape_unknown
            && !uses.ownership_observable
            && !uses.share_rc_required;
        if !read_only && param_entry_copy_safe(f, &cfg, param) {
            entry_copies.push(param);
            entry_copy_set.insert(param);
        }
    }
    entry_copies.sort_by_key(|v| ix_value(*v));

    let liveness = compute_liveness(f, &cfg);
    let mut probe_resolutions: FxHashMap<ValueId, StaticProbeResolution> = probes
        .iter()
        .map(|p| (p.probe, StaticProbeResolution::AlwaysPass))
        .collect();
    let mut share_copy: FxHashMap<(BlockId, usize), bool> = FxHashMap::default();
    let mut construction_copy: FxHashMap<(BlockId, usize, usize), bool> = FxHashMap::default();
    let mut set_value_copy: FxHashMap<(BlockId, usize), bool> = FxHashMap::default();
    let mut extraction_copy: FxHashSet<ValueId> = FxHashSet::default();
    for (bid, block) in f.blocks.iter() {
        for (ii, inst) in block.insts.iter().enumerate() {
            let live_after = liveness.live_after.get(&(bid, ii));
            match &inst.op {
                InstOp::Share { value } => {
                    let live = live_after.is_some_and(|set| set.contains(value));
                    share_copy.insert((bid, ii), live);
                }
                InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => {
                    for (field_index, field) in fields.iter().enumerate() {
                        if has_managed_heap(&f.values[*field].facts.ty) {
                            let live = live_after.is_some_and(|set| set.contains(field));
                            construction_copy.insert((bid, ii, field_index), live);
                        }
                    }
                }
                InstOp::ArraySetUnique { value, .. } | InstOp::ArraySetCopy { value, .. } => {
                    if has_managed_heap(&f.values[*value].facts.ty) {
                        let live = live_after.is_some_and(|set| set.contains(value));
                        set_value_copy.insert((bid, ii), live);
                    }
                }
                InstOp::RecordGet { base, .. } | InstOp::EnumField { value: base, .. } => {
                    if let Some(result) = inst.result
                        && has_managed_heap(&f.values[result].facts.ty)
                    {
                        let destructured = destructured_base(f, *base, &f.values[*base].facts.ty);
                        if !destructured {
                            extraction_copy.insert(result);
                        }
                    }
                }
                InstOp::ArrayGet { .. } | InstOp::ArrayGetProven { .. } => {
                    if let Some(result) = inst.result
                        && has_managed_heap(&f.values[result].facts.ty)
                    {
                        extraction_copy.insert(result);
                    }
                }
                _ => {}
            }
        }
    }

    // Duplicate heap field operands of one construction must be independent copies: two fields
    // of the same record or sum may not alias the same array storage.
    for (bid, block) in f.blocks.iter() {
        for (ii, inst) in block.insts.iter().enumerate() {
            let fields = match &inst.op {
                InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => fields,
                _ => continue,
            };
            let mut counts: FxHashMap<ValueId, usize> = FxHashMap::default();
            for field in fields {
                if has_managed_heap(&f.values[*field].facts.ty) {
                    *counts.entry(*field).or_insert(0) += 1;
                }
            }
            for (field_index, field) in fields.iter().enumerate() {
                if counts.get(field).copied().unwrap_or(0) > 1 {
                    construction_copy.insert((bid, ii, field_index), true);
                }
            }
        }
    }
    // Duplicate extraction of the same aggregate field from one base must copy: both results
    // would otherwise name the same mutable array token.
    {
        let mut extraction_counts: FxHashMap<(ValueId, FieldKey), Vec<(ValueId, bool)>> =
            FxHashMap::default();
        for (_, block) in f.blocks.iter() {
            for inst in &block.insts {
                let Some(result) = inst.result else {
                    continue;
                };
                if !has_managed_heap(&f.values[result].facts.ty) {
                    continue;
                }
                let match_key = match &inst.op {
                    InstOp::RecordGet { base, index } => Some((*base, FieldKey::Record(*index))),
                    InstOp::EnumField {
                        value: base,
                        variant,
                        index,
                    } => Some((*base, FieldKey::Sum(*variant, *index))),
                    _ => None,
                };
                if let Some(key) = match_key {
                    let destructured = destructured_base(f, key.0, &f.values[key.0].facts.ty);
                    extraction_counts
                        .entry(key)
                        .or_default()
                        .push((result, destructured));
                }
            }
        }
        for (_, entries) in extraction_counts {
            if entries.len() > 1 {
                for (result, destructured) in entries {
                    if destructured {
                        extraction_copy.insert(result);
                    }
                }
            }
        }
    }

    let total_leaf_paths: usize = f
        .values
        .iter()
        .map(|(_, data)| value_leaf_paths(&data.facts.ty).len())
        .sum();
    // Each outer iteration that reports a change upgrades at least one field-copy flag to copy
    // or one probe resolution from pass to fail. The finite upgrade set bounds the iterations;
    // exceeding it fails closed instead of retaining an unconverged state.
    let max_changed_rounds = 1
        + share_copy.len()
        + construction_copy.len()
        + set_value_copy.len()
        + f.values.len()
        + probes.len();
    let mut outer_rounds = 0usize;
    let owned: OwnedMap = loop {
        let (reachable, incoming) = compute_reachable(f, &probe_resolutions);
        let mut blocked_params: FxHashSet<ValueId> = FxHashSet::default();
        for (bid, block) in f.blocks.iter() {
            if !reachable.contains(&bid) {
                continue;
            }
            for branch in allowed_successors(block, &probe_resolutions) {
                if !reachable.contains(&branch.target) {
                    continue;
                }
                let target = &f.blocks[branch.target];
                for (pidx, arg) in branch.args.iter().enumerate() {
                    let Some(param) = target.params.get(pidx) else {
                        continue;
                    };
                    let directly_used_in_target = liveness
                        .live_in
                        .get(&branch.target)
                        .is_some_and(|set| set.contains(arg));
                    let duplicate_in_branch =
                        branch.args.iter().filter(|other| *other == arg).count() > 1;
                    if directly_used_in_target || duplicate_in_branch {
                        blocked_params.insert(*param);
                    }
                }
            }
        }
        // Compute ownership to an actual fixed point over the finite field-path lattice. The
        // initial map contains every path as the top element; every unowned input or missing
        // incoming path becomes false and the strict all-incoming parameter rule propagates it
        // through arbitrary defining chains and loops until no fact changes. Exceeding the
        // number of lattice entries fails closed instead of returning an optimistic intermediate
        // state.
        let mut current: OwnedMap = FxHashMap::default();
        for (v, data) in f.values.iter() {
            for path in value_leaf_paths(&data.facts.ty) {
                current.insert((v, path), true);
            }
        }
        let mut inner_rounds = 0usize;
        loop {
            let next = recompute_owned(
                f,
                &entry_copy_set,
                &share_copy,
                &construction_copy,
                &extraction_copy,
                &incoming,
                &defs,
                &block_params,
                &blocked_params,
                &current,
            );
            if next == current {
                break;
            }
            current = next;
            inner_rounds += 1;
            if inner_rounds > total_leaf_paths {
                return None;
            }
        }
        let owned = current;
        let mut changed = false;
        for (bid, block) in f.blocks.iter() {
            for (ii, inst) in block.insts.iter().enumerate() {
                if let InstOp::Share { value } = &inst.op
                    && reachable.contains(&bid)
                {
                    let flag = share_copy.entry((bid, ii)).or_insert(false);
                    if !*flag && owned_at(&owned, *value, &Vec::new()) != Some(true) {
                        *flag = true;
                        changed = true;
                    }
                }
                let fields = match &inst.op {
                    InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => fields,
                    _ => &Vec::new(),
                };
                for (field_index, field) in fields.iter().enumerate() {
                    if !has_managed_heap(&f.values[*field].facts.ty) {
                        continue;
                    }
                    let flag = construction_copy
                        .entry((bid, ii, field_index))
                        .or_insert(false);
                    if !*flag && !all_owned(&owned, *field, &f.values[*field].facts.ty) {
                        *flag = true;
                        changed = true;
                    }
                }
                let set_value = match &inst.op {
                    InstOp::ArraySetUnique { value, .. } | InstOp::ArraySetCopy { value, .. } => {
                        Some(*value)
                    }
                    _ => None,
                };
                if let Some(value) = set_value
                    && has_managed_heap(&f.values[value].facts.ty)
                {
                    let flag = set_value_copy.entry((bid, ii)).or_insert(false);
                    if !*flag && !all_owned(&owned, value, &f.values[value].facts.ty) {
                        *flag = true;
                        changed = true;
                    }
                }
                let Some(result) = inst.result else {
                    continue;
                };
                if !has_managed_heap(&f.values[result].facts.ty) {
                    continue;
                }
                let (base, field_key): (ValueId, Option<FieldKey>) = match &inst.op {
                    InstOp::RecordGet { base, index } => (*base, Some(FieldKey::Record(*index))),
                    InstOp::EnumField {
                        value: base,
                        variant,
                        index,
                    } => (*base, Some(FieldKey::Sum(*variant, *index))),
                    _ => continue,
                };
                if let Some(key) = field_key {
                    let base_ty = f.values[base].facts.ty.clone();
                    if (!destructured_base(f, base, &base_ty)
                        || !prefix_owned(&owned, base, &base_ty, key))
                        && extraction_copy.insert(result)
                    {
                        changed = true;
                    }
                }
            }
        }
        for probe in &probes {
            if !reachable.contains(&probe.block) {
                continue;
            }
            if probe_resolutions.get(&probe.probe) == Some(&StaticProbeResolution::AlwaysPass)
                && owned_at(&owned, probe.array, &Vec::new()) != Some(true)
            {
                probe_resolutions.insert(probe.probe, StaticProbeResolution::AlwaysFail);
                changed = true;
            }
        }
        for (bid, block) in f.blocks.iter() {
            if !reachable.contains(&bid) {
                continue;
            }
            for inst in &block.insts {
                if let InstOp::ArraySetUnique {
                    array,
                    unique_guard: None,
                    ..
                } = &inst.op
                    && owned_at(&owned, *array, &Vec::new()) != Some(true)
                {
                    return None;
                }
            }
        }
        if !changed {
            break owned;
        }
        outer_rounds += 1;
        if outer_rounds > max_changed_rounds {
            return None;
        }
    };

    let mut share_decisions = Vec::new();
    for (bid, block) in f.blocks.iter() {
        for (ii, inst) in block.insts.iter().enumerate() {
            if let InstOp::Share { value } = &inst.op {
                let mode = if share_copy.get(&(bid, ii)).copied().unwrap_or(true) {
                    StaticShareMode::Copy
                } else {
                    StaticShareMode::Move
                };
                share_decisions.push(StaticShareDecision {
                    block: bid,
                    inst_index: ii,
                    result: inst.result,
                    value: *value,
                    mode,
                });
            }
        }
    }
    share_decisions.sort_by_key(|d| (ix_block(d.block), d.inst_index));

    let mut probe_decisions = Vec::new();
    for probe in &probes {
        probe_decisions.push(StaticProbeDecision {
            block: probe.block,
            inst_index: probe.inst_index,
            probe: probe.probe,
            value: probe.array,
            resolution: probe_resolutions
                .get(&probe.probe)
                .copied()
                .unwrap_or(StaticProbeResolution::AlwaysPass),
        });
    }
    probe_decisions.sort_by_key(|d| (ix_block(d.block), d.inst_index));

    let mut operand_copies = Vec::new();
    for (bid, block) in f.blocks.iter() {
        for (ii, inst) in block.insts.iter().enumerate() {
            match &inst.op {
                InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => {
                    for (field_index, field) in fields.iter().enumerate() {
                        if has_managed_heap(&f.values[*field].facts.ty)
                            && construction_copy
                                .get(&(bid, ii, field_index))
                                .copied()
                                .unwrap_or(true)
                        {
                            operand_copies.push(StaticOperandCopy {
                                block: bid,
                                inst_index: ii,
                                slot: StaticCopySlot::ConstructionField(field_index),
                                value: *field,
                            });
                        }
                    }
                }
                InstOp::ArraySetUnique { value, .. } => {
                    if has_managed_heap(&f.values[*value].facts.ty)
                        && set_value_copy.get(&(bid, ii)).copied().unwrap_or(true)
                    {
                        operand_copies.push(StaticOperandCopy {
                            block: bid,
                            inst_index: ii,
                            slot: StaticCopySlot::ArraySetValue,
                            value: *value,
                        });
                    }
                }
                InstOp::ArraySetCopy { value, .. }
                    if has_managed_heap(&f.values[*value].facts.ty)
                        && set_value_copy.get(&(bid, ii)).copied().unwrap_or(true) =>
                {
                    operand_copies.push(StaticOperandCopy {
                        block: bid,
                        inst_index: ii,
                        slot: StaticCopySlot::ArraySetCopyValue,
                        value: *value,
                    });
                }
                _ => {}
            }
        }
    }
    operand_copies.sort_by_key(|c| {
        (
            ix_block(c.block),
            c.inst_index,
            match c.slot {
                StaticCopySlot::ConstructionField(i) => (0u8, i),
                StaticCopySlot::ArraySetValue => (1u8, 0),
                StaticCopySlot::ArraySetCopyValue => (2u8, 0),
            },
        )
    });

    let mut extraction_copies = Vec::new();
    for result in &extraction_copy {
        if let Some((bid, ii)) = defs.get(result).copied() {
            extraction_copies.push(StaticExtractionCopy {
                block: bid,
                inst_index: ii,
                result: *result,
            });
        }
    }
    extraction_copies.sort_by_key(|c| (ix_block(c.block), c.inst_index));

    let mut statically_owned = Vec::new();
    for (value, data) in f.values.iter() {
        if matches!(data.facts.ty, Type::Array(_))
            && (data.facts.ownership == Some(Ownership::Unique)
                || owned_at(&owned, value, &Vec::new()) == Some(true))
        {
            statically_owned.push(value);
        }
    }
    statically_owned.sort_by_key(|v| ix_value(*v));

    Some(StaticAnalysis {
        plan: StaticOwnershipPlan {
            entry_copies,
            share_decisions,
            probe_decisions,
            operand_copies,
            extraction_copies,
            statically_owned,
        },
    })
}
