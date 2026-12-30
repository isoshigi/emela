//! Value replacement with an explicit keep / kill / derive contract.

use rustc_hash::FxHashSet;

use crate::facts::{Provenance, RewriteContract, RewriteRecord, SizeTerm};
use crate::ir::{DefectMessage, Function, InstOp, Terminator, ValueId};
use crate::verify::{self, ErrorKind, VerifyError};

/// Replaces every use of `from` with `to`, records the rewrite contract, and leaves the old
/// instruction in place as dead code.
///
/// The contract and the complete rewritten function are validated on a clone before the
/// function changes, so a failed rewrite leaves the original untouched. The candidate verifier
/// pass catches dominance failures, self-dependencies introduced through `to`'s defining
/// instruction, and pre-existing ill-formedness as well. The old value's fact snapshot and the
/// facts of all earlier rewrite endpoints (and `to`'s own facts) are preserved, so chained
/// rewrites keep their recorded snapshots valid.
pub fn replace_value(
    f: &mut Function,
    from: ValueId,
    to: ValueId,
    contract: RewriteContract,
) -> Result<(), Vec<VerifyError>> {
    if !f.value_exists(from) {
        return Err(vec![VerifyError {
            function: f.name.clone(),
            block: None,
            kind: ErrorKind::UnknownValue,
            message: format!(
                "rewrite source value %{} does not exist",
                u32::from(from.into_raw())
            ),
        }]);
    }
    if !f.value_exists(to) {
        return Err(vec![VerifyError {
            function: f.name.clone(),
            block: None,
            kind: ErrorKind::UnknownValue,
            message: format!(
                "rewrite replacement value %{} does not exist",
                u32::from(to.into_raw())
            ),
        }]);
    }
    if from == to {
        return Err(vec![VerifyError {
            function: f.name.clone(),
            block: None,
            kind: ErrorKind::StaleRewrite,
            message: format!(
                "rewrite replaces value %{} with itself",
                u32::from(from.into_raw())
            ),
        }]);
    }

    let record = RewriteRecord {
        from,
        to,
        old_facts: f.values[from].facts.clone(),
        contract,
    };
    let errors = verify::check_rewrite_record(f, &record);
    if !errors.is_empty() {
        return Err(errors);
    }

    let mut candidate = f.clone();
    replace_uses(&mut candidate, from, to);
    candidate.rewrites.push(record);
    match verify::verify(&candidate) {
        Ok(()) => {
            *f = candidate;
            Ok(())
        }
        Err(errors) => Err(errors),
    }
}

fn replace_uses(f: &mut Function, from: ValueId, to: ValueId) {
    fn rw(id: &mut ValueId, from: ValueId, to: ValueId) {
        if *id == from {
            *id = to;
        }
    }

    for (_, block) in f.blocks.iter_mut() {
        for inst in &mut block.insts {
            match &mut inst.op {
                InstOp::Const(_) => {}
                InstOp::Binary { lhs, rhs, .. } | InstOp::FloatBinary { lhs, rhs, .. } => {
                    rw(lhs, from, to);
                    rw(rhs, from, to);
                }
                InstOp::Unary { operand, .. } => rw(operand, from, to),
                InstOp::FloatNeg { value }
                | InstOp::Share { value }
                | InstOp::Alias { value }
                | InstOp::Move { value }
                | InstOp::CopyValue { value } => rw(value, from, to),
                InstOp::Sqrt { value } => rw(value, from, to),
                InstOp::ArrayLen { array } => rw(array, from, to),
                InstOp::ArrayGet {
                    array,
                    index,
                    guard,
                } => {
                    rw(array, from, to);
                    rw(index, from, to);
                    rw(guard, from, to);
                }
                InstOp::ArrayGetProven { array, index } => {
                    rw(array, from, to);
                    rw(index, from, to);
                }
                InstOp::ArraySetUnique {
                    array,
                    index,
                    value,
                    bounds_guard,
                    unique_guard,
                } => {
                    rw(array, from, to);
                    rw(index, from, to);
                    rw(value, from, to);
                    rw(bounds_guard, from, to);
                    if let Some(guard) = unique_guard {
                        rw(guard, from, to);
                    }
                }
                InstOp::ArraySetCopy {
                    array,
                    index,
                    value,
                    bounds_guard,
                } => {
                    rw(array, from, to);
                    rw(index, from, to);
                    rw(value, from, to);
                    rw(bounds_guard, from, to);
                }
                InstOp::ArrayRepeat { value, len } => {
                    rw(value, from, to);
                    rw(len, from, to);
                }
                InstOp::ArrayFromList { elems } => {
                    for elem in elems {
                        rw(elem, from, to);
                    }
                }
                InstOp::RecordNew { fields } | InstOp::EnumNew { fields, .. } => {
                    for field in fields {
                        rw(field, from, to);
                    }
                }
                InstOp::RecordGet { base, .. }
                | InstOp::EnumTag { value: base }
                | InstOp::EnumField { value: base, .. }
                | InstOp::OwnershipUnique { value: base } => {
                    rw(base, from, to);
                }
                InstOp::StringAppend { lhs, rhs } => {
                    rw(lhs, from, to);
                    rw(rhs, from, to);
                }
                InstOp::Drop { value } => rw(value, from, to),
                InstOp::ReprConvert { value, .. } => rw(value, from, to),
                InstOp::DirectCall { args, .. } => {
                    for arg in args {
                        rw(arg, from, to);
                    }
                }
                InstOp::RegionReset { .. } | InstOp::Observe(_) => {}
            }
        }
        if let Some(term) = &mut block.term {
            match term {
                Terminator::Br(branch) => {
                    for arg in &mut branch.args {
                        rw(arg, from, to);
                    }
                }
                Terminator::CondBr {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    rw(cond, from, to);
                    for arg in &mut then_branch.args {
                        rw(arg, from, to);
                    }
                    for arg in &mut else_branch.args {
                        rw(arg, from, to);
                    }
                }
                Terminator::Guard { cond, pass, fail } => {
                    rw(cond, from, to);
                    if let Some(branch) = pass {
                        for arg in &mut branch.args {
                            rw(arg, from, to);
                        }
                    }
                    if let Some(branch) = fail {
                        for arg in &mut branch.args {
                            rw(arg, from, to);
                        }
                    }
                }
                Terminator::Defect(defect) => match &mut defect.message {
                    DefectMessage::None | DefectMessage::Static(_) => {}
                    DefectMessage::Value(value) => rw(value, from, to),
                    DefectMessage::ArraySetOutOfRange { index, size } => {
                        rw(index, from, to);
                        rw(size, from, to);
                    }
                },
                Terminator::Unreachable => {}
                Terminator::Fail { error, .. } => rw(error, from, to),
                Terminator::Return { value } => rw(value, from, to),
            }
        }
    }

    // Replace references inside facts of other values. Any value whose facts are snapshotted
    // or checked by an existing or current rewrite record (all `from`/`to` endpoints) keeps its
    // facts untouched, so earlier records stay consistent across chained rewrites.
    let mut preserved: FxHashSet<ValueId> = FxHashSet::default();
    preserved.insert(from);
    preserved.insert(to);
    for record in &f.rewrites {
        preserved.insert(record.from);
        preserved.insert(record.to);
    }
    for (id, data) in f.values.iter_mut() {
        if preserved.contains(&id) {
            continue;
        }
        for size in &mut data.facts.sizes {
            match &mut size.other {
                SizeTerm::Const(_) => {}
                SizeTerm::Length(v) | SizeTerm::Int(v) => rw(v, from, to),
            }
        }
        if let Provenance::Derived { sources, .. } = &mut data.facts.provenance {
            for source in sources {
                rw(source, from, to);
            }
        }
    }
}
