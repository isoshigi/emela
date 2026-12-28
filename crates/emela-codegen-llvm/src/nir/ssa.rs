//! SSA construction for the variable-based CFG produced by [`crate::nir::lower`].
//!
//! The shared lowerer describes LIR variables as NIR locals that may be assigned several times
//! (loop `recur`, `if`/`switch` merges, defect/failure landings, state-machine resume blocks).
//! [`construct`] converts each such function to SSA form: pruned dominance-frontier phi insertion,
//! followed by dominator-tree renaming so that every local has exactly one definition dominated by
//! all of its uses.

use rustc_hash::{FxHashMap, FxHashSet};

use crate::nir::{Block, BlockId, Const, Function, Inst, LocalId, Op, Term, Ty, Value};

/// Returns the blocks of an SSA function in dominator-tree preorder, starting at `f.entry`, with
/// any unreachable blocks last. Both backends lower blocks in this order so that every dominating
/// definition is lowered before its uses (NIR block indices need not follow dominator order).
pub fn dom_preorder(f: &Function) -> Vec<BlockId> {
    let n = f.blocks.len();
    if n == 0 {
        return Vec::new();
    }
    let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); n];
    for (bi, b) in f.blocks.iter().enumerate() {
        for s in successors(&b.term) {
            if (s as usize) < n && !preds[s as usize].contains(&(bi as BlockId)) {
                preds[s as usize].push(bi as BlockId);
            }
        }
    }
    let mut reachable = vec![false; n];
    let mut stack = vec![f.entry];
    reachable[f.entry as usize] = true;
    while let Some(b) = stack.pop() {
        for s in successors(&f.blocks[b as usize].term) {
            if (s as usize) < n && !reachable[s as usize] {
                reachable[s as usize] = true;
                stack.push(s);
            }
        }
    }
    // Augment with fake entry edges so every block has a place in the dominator tree.
    for b in 0..n {
        if !reachable[b] && b != f.entry as usize {
            preds[b].push(f.entry);
        }
    }
    let idom = idom(&preds, f.entry, n);
    let mut children: Vec<Vec<BlockId>> = vec![Vec::new(); n];
    for b in 0..n {
        if b != f.entry as usize {
            children[idom[b] as usize].push(b as BlockId);
        }
    }
    // The verifier does not check uses in unreachable blocks, but both backends still emit them.
    // Visit the reachable dominator tree before the unreachable blocks attached by the fake entry
    // edges, so a definition in reachable code is always lowered before an unreachable use.
    children[f.entry as usize].sort_by_key(|&b| !reachable[b as usize]);
    let mut order = Vec::with_capacity(n);
    let mut todo = vec![f.entry];
    while let Some(b) = todo.pop() {
        order.push(b);
        for &c in children[b as usize].iter().rev() {
            todo.push(c);
        }
    }
    order
}

/// Converts a function with mutable locals into SSA form.
pub(crate) fn construct(f: Function) -> Function {
    let n = f.blocks.len();
    let nvar = f.locals.len();
    if n == 0 {
        return f;
    }
    let mut real_succs: Vec<Vec<BlockId>> = vec![Vec::new(); n];
    let mut real_preds: Vec<Vec<BlockId>> = vec![Vec::new(); n];
    for (bi, b) in f.blocks.iter().enumerate() {
        for s in successors(&b.term) {
            if (s as usize) < n && !real_succs[bi].contains(&s) {
                real_succs[bi].push(s);
                real_preds[s as usize].push(bi as BlockId);
            }
        }
    }
    let mut reachable = vec![false; n];
    let mut stack = vec![f.entry];
    reachable[f.entry as usize] = true;
    while let Some(b) = stack.pop() {
        for &s in &real_succs[b as usize] {
            if !reachable[s as usize] {
                reachable[s as usize] = true;
                stack.push(s);
            }
        }
    }

    // Augment the CFG with edges from the entry to unreachable blocks. This gives every block a
    // place in the dominator tree (as a child of entry) so that its uses can be renamed and any
    // phis in reachable successors can receive an incoming value for edges from unreachable code.
    // No phis are inserted into unreachable blocks, so the fake edges never appear in the output.
    let mut succs = real_succs.clone();
    let mut preds = real_preds.clone();
    for b in 0..n {
        if !reachable[b] && b != f.entry as usize {
            succs[f.entry as usize].push(b as BlockId);
            preds[b].push(f.entry);
        }
    }

    let idom = idom(&preds, f.entry, n);
    let mut children: Vec<Vec<BlockId>> = vec![Vec::new(); n];
    for b in 0..n {
        if b != f.entry as usize {
            children[idom[b] as usize].push(b as BlockId);
        }
    }
    let df = dominance_frontiers(&preds, &idom, n);
    let (live_in, defsites) = liveness(&f, &real_succs, nvar);

    let mut new_locals: Vec<Ty> = f.sig.params.clone();
    let mut alloc = |ty: Ty| {
        let id = new_locals.len() as LocalId;
        new_locals.push(ty);
        id
    };

    // (block -> variable -> phi destination)
    let mut phis: Vec<FxHashMap<LocalId, LocalId>> = vec![FxHashMap::default(); n];
    for v in 0..nvar as LocalId {
        let mut seen = FxHashSet::default();
        let mut worklist: Vec<BlockId> = defsites[v as usize].clone();
        while let Some(b) = worklist.pop() {
            for &y in &df[b as usize] {
                if reachable[y as usize]
                    && test_bit(&live_in[y as usize], v)
                    && !phis[y as usize].contains_key(&v)
                {
                    let dst = alloc(f.locals[v as usize]);
                    phis[y as usize].insert(v, dst);
                    if seen.insert(y) {
                        worklist.push(y);
                    }
                }
            }
        }
    }

    let mut out_blocks: Vec<Block> = (0..n)
        .map(|_| Block {
            insts: Vec::new(),
            term: Term::Unreachable,
        })
        .collect();
    // Leading phis of each block, in insertion order.
    let mut phi_order: Vec<Vec<(LocalId, LocalId)>> = vec![Vec::new(); n];
    for b in 0..n {
        for (&v, &dst) in &phis[b] {
            out_blocks[b].insts.push(Inst::Assign {
                dst: vec![dst],
                op: Op::Phi(Vec::new()),
            });
            phi_order[b].push((v, dst));
        }
    }

    // The previous mutable-local representation zero-initialises every slot. Give each variable
    // that can be read before its first definition (including through unreachable blocks, which
    // the rename pass visits as children of the entry) an explicit zero value at the entry.
    let mut needs_init = live_in[f.entry as usize].clone();
    for b in 0..n {
        if !reachable[b] {
            for (k, &w) in live_in[b].iter().enumerate() {
                needs_init[k] |= w;
            }
        }
    }
    let mut stacks: Vec<Vec<LocalId>> = Vec::with_capacity(nvar);
    for v in 0..nvar {
        if v < f.sig.params.len() || !test_bit(&needs_init, v as LocalId) {
            stacks.push(vec![v as LocalId]);
        } else {
            let zero = alloc(f.locals[v]);
            let op = match f.locals[v] {
                Ty::I32 => Op::Const(Const::I32(0)),
                Ty::I64 => Op::Const(Const::I64(0)),
                Ty::F64 => Op::Const(Const::F64Bits(0)),
                Ty::Ptr => Op::Null,
                Ty::Agg(id) => Op::AggZero(id),
                ty => unreachable!("SSA local #{v} has type {}", ty.name()),
            };
            out_blocks[f.entry as usize].insts.push(Inst::Assign {
                dst: vec![zero],
                op,
            });
            stacks.push(vec![zero]);
        }
    }
    rename(
        &f,
        f.entry,
        &children,
        &real_succs,
        &phi_order,
        &mut stacks,
        &mut alloc,
        &mut out_blocks,
    );

    Function {
        name: f.name,
        linkage: f.linkage,
        sig: f.sig,
        locals: new_locals,
        entry: f.entry,
        blocks: out_blocks,
    }
}

fn successors(term: &Term) -> Vec<BlockId> {
    match term {
        Term::Br(t) => vec![*t],
        Term::BrIf { then_, else_, .. } => vec![*then_, *else_],
        Term::Switch { cases, default, .. } => {
            cases.iter().map(|&(_, b)| b).chain([*default]).collect()
        }
        Term::Return(_) | Term::Unreachable => Vec::new(),
    }
}

/// Immediate dominators of every block in the augmented CFG (all blocks are reachable there).
fn idom(preds: &[Vec<BlockId>], entry: BlockId, n: usize) -> Vec<BlockId> {
    let words = n.div_ceil(64);
    let mut dom = vec![vec![0u64; words]; n];
    let mask = |b: usize| (1u64 << (b % 64), b / 64);
    let set = |bits: &mut [u64], b: usize| {
        let (m, w) = mask(b);
        bits[w] |= m;
    };
    let get = |bits: &[u64], b: usize| -> bool {
        let (m, w) = mask(b);
        bits[w] & m != 0
    };
    for b in 0..n {
        dom[b].fill(!0u64);
    }
    dom[entry as usize].fill(0);
    set(&mut dom[entry as usize], entry as usize);
    loop {
        let mut changed = false;
        for b in 0..n {
            if b == entry as usize {
                continue;
            }
            let mut next = vec![!0u64; words];
            let mut first = true;
            for &p in &preds[b] {
                if first {
                    next.copy_from_slice(&dom[p as usize]);
                    first = false;
                } else {
                    for (k, &w) in dom[p as usize].iter().enumerate() {
                        next[k] &= w;
                    }
                }
            }
            if first {
                next.fill(0);
            }
            set(&mut next, b);
            if next != dom[b] {
                dom[b] = next;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // Dominators form a chain, so the immediate dominator is the strict dominator whose own
    // dominator set is largest.
    let sizes: Vec<usize> = dom
        .iter()
        .map(|bits| bits.iter().map(|w| w.count_ones() as usize).sum())
        .collect();
    let mut idom = vec![entry; n];
    for b in 0..n {
        if b == entry as usize {
            continue;
        }
        for d in 0..n {
            if d != b && get(&dom[b], d) && sizes[d] > sizes[idom[b] as usize] {
                idom[b] = d as BlockId;
            }
        }
    }
    idom
}

/// Cooper–Harvey–Kennedy dominance frontiers on the augmented CFG.
fn dominance_frontiers(
    preds: &[Vec<BlockId>],
    idom: &[BlockId],
    n: usize,
) -> Vec<FxHashSet<BlockId>> {
    let mut df: Vec<FxHashSet<BlockId>> = vec![FxHashSet::default(); n];
    for b in 0..n {
        for &p in &preds[b] {
            let mut runner = p;
            while runner != idom[b] {
                df[runner as usize].insert(b as BlockId);
                runner = idom[runner as usize];
            }
        }
    }
    df
}

/// Live-in variables (as bitsets over `nvar`) and per-variable defining blocks of the original CFG.
fn liveness(
    f: &Function,
    succs: &[Vec<BlockId>],
    nvar: usize,
) -> (Vec<Vec<u64>>, Vec<Vec<BlockId>>) {
    let words = nvar.div_ceil(64);
    let mut defs: Vec<Vec<u64>> = vec![vec![0; words]; f.blocks.len()];
    let mut uses: Vec<Vec<u64>> = vec![vec![0; words]; f.blocks.len()];
    let mut defsites: Vec<Vec<BlockId>> = vec![Vec::new(); nvar];
    for (bi, b) in f.blocks.iter().enumerate() {
        for inst in &b.insts {
            let Inst::Assign { dst, op } = inst;
            collect_uses(op, &mut uses[bi]);
            for &v in dst {
                if (v as usize) < nvar && !test_bit(&defs[bi], v) {
                    set_bit(&mut defs[bi], v);
                    defsites[v as usize].push(bi as BlockId);
                }
            }
        }
        term_uses(&b.term, &mut uses[bi]);
    }
    let mut live_in: Vec<Vec<u64>> = vec![vec![0; words]; f.blocks.len()];
    let mut live_out: Vec<Vec<u64>> = vec![vec![0; words]; f.blocks.len()];
    loop {
        let mut changed = false;
        for bi in (0..f.blocks.len()).rev() {
            let mut out = vec![0; words];
            for &s in &succs[bi] {
                for (k, &w) in live_in[s as usize].iter().enumerate() {
                    out[k] |= w;
                }
            }
            let mut in_ = uses[bi].clone();
            for k in 0..words {
                in_[k] |= out[k] & !defs[bi][k];
            }
            if out != live_out[bi] || in_ != live_in[bi] {
                live_out[bi] = out;
                live_in[bi] = in_;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (live_in, defsites)
}

fn set_bit(bits: &mut [u64], v: LocalId) {
    let i = v as usize;
    bits[i / 64] |= 1u64 << (i % 64);
}

fn test_bit(bits: &[u64], v: LocalId) -> bool {
    let i = v as usize;
    bits[i / 64] & (1u64 << (i % 64)) != 0
}

fn collect_uses(op: &Op, out: &mut [u64]) {
    match op {
        Op::Copy(v)
        | Op::Convert { value: v, .. }
        | Op::Bitcast { value: v, .. }
        | Op::Load { base: v, .. }
        | Op::Un { a: v, .. } => push_use(*v, out),
        Op::Select { cond, then_, else_ } => {
            push_use(*cond, out);
            push_use(*then_, out);
            push_use(*else_, out);
        }
        Op::PtrAdd { base, offset } => {
            push_use(*base, out);
            push_use(*offset, out);
        }
        Op::IntBin { a, b, .. } | Op::F64Bin { a, b, .. } | Op::Cmp { a, b, .. } => {
            push_use(*a, out);
            push_use(*b, out);
        }
        Op::Store { base, value, .. } => {
            push_use(*base, out);
            push_use(*value, out);
        }
        Op::Call {
            callee: crate::nir::Callee::Indirect(v),
            args,
            ..
        } => {
            push_use(*v, out);
            for &a in args {
                push_use(a, out);
            }
        }
        Op::Call { args, .. } => {
            for &a in args {
                push_use(a, out);
            }
        }
        Op::Phi(incoming) => {
            for &(_, v) in incoming {
                push_use(v, out);
            }
        }
        Op::Agg(values) => {
            for &v in values {
                push_use(v, out);
            }
        }
        Op::AggGet { base, .. } => push_use(*base, out),
        Op::Const(_)
        | Op::Null
        | Op::AggZero(_)
        | Op::AddrOfData(_)
        | Op::AddrOfFunc(_)
        | Op::AddrOfExtern(_) => {}
    }
}

fn term_uses(term: &Term, out: &mut [u64]) {
    match term {
        Term::BrIf { cond, .. } => push_use(*cond, out),
        Term::Switch { on, .. } => push_use(*on, out),
        Term::Return(values) => {
            for &v in values {
                push_use(v, out);
            }
        }
        Term::Br(_) | Term::Unreachable => {}
    }
}

fn push_use(v: Value, out: &mut [u64]) {
    if let Value::Local(l) = v {
        set_bit(out, l);
    }
}

#[allow(clippy::too_many_arguments)]
fn rename(
    f: &Function,
    b: BlockId,
    children: &[Vec<BlockId>],
    succs: &[Vec<BlockId>],
    phi_order: &[Vec<(LocalId, LocalId)>],
    stacks: &mut [Vec<LocalId>],
    alloc: &mut impl FnMut(Ty) -> LocalId,
    out: &mut [Block],
) {
    let snapshot: Vec<usize> = stacks.iter().map(|s| s.len()).collect();
    let current = |v: LocalId, stacks: &[Vec<LocalId>]| *stacks[v as usize].last().unwrap();
    for &(var, dst) in &phi_order[b as usize] {
        stacks[var as usize].push(dst);
    }
    for inst in &f.blocks[b as usize].insts {
        let Inst::Assign { dst, op } = inst;
        let mut new_op = op.clone();
        match &mut new_op {
            Op::Phi(_) => unreachable!("input to SSA construction has no phis"),
            Op::Copy(v)
            | Op::Convert { value: v, .. }
            | Op::Bitcast { value: v, .. }
            | Op::Load { base: v, .. }
            | Op::Un { a: v, .. } => rewrite_value(v, stacks),
            Op::Select { cond, then_, else_ } => {
                rewrite_value(cond, stacks);
                rewrite_value(then_, stacks);
                rewrite_value(else_, stacks);
            }
            Op::PtrAdd { base, offset } => {
                rewrite_value(base, stacks);
                rewrite_value(offset, stacks);
            }
            Op::IntBin { a, b, .. } | Op::F64Bin { a, b, .. } | Op::Cmp { a, b, .. } => {
                rewrite_value(a, stacks);
                rewrite_value(b, stacks);
            }
            Op::Store { base, value, .. } => {
                rewrite_value(base, stacks);
                rewrite_value(value, stacks);
            }
            Op::Call {
                callee: crate::nir::Callee::Indirect(v),
                args,
                ..
            } => {
                rewrite_value(v, stacks);
                for a in args {
                    rewrite_value(a, stacks);
                }
            }
            Op::Call { args, .. } => {
                for a in args {
                    rewrite_value(a, stacks);
                }
            }
            Op::Agg(values) => {
                for v in values {
                    rewrite_value(v, stacks);
                }
            }
            Op::AggGet { base, .. } => rewrite_value(base, stacks),
            Op::Const(_)
            | Op::Null
            | Op::AggZero(_)
            | Op::AddrOfData(_)
            | Op::AddrOfFunc(_)
            | Op::AddrOfExtern(_) => {}
        }
        let mut new_dst = Vec::with_capacity(dst.len());
        for &var in dst {
            let id = alloc(f.locals[var as usize]);
            stacks[var as usize].push(id);
            new_dst.push(id);
        }
        out[b as usize].insts.push(Inst::Assign {
            dst: new_dst,
            op: new_op,
        });
    }
    let mut new_term = f.blocks[b as usize].term.clone();
    match &mut new_term {
        Term::BrIf { cond, .. } => rewrite_value(cond, stacks),
        Term::Switch { on, .. } => rewrite_value(on, stacks),
        Term::Return(values) => {
            for v in values {
                rewrite_value(v, stacks);
            }
        }
        Term::Br(_) | Term::Unreachable => {}
    }
    out[b as usize].term = new_term;

    // Fill the phi incoming values of each successor for the edge from `b`.
    for &s in &succs[b as usize] {
        for &(var, phi_dst) in &phi_order[s as usize] {
            let val = Value::Local(current(var, stacks));
            let phi = out[s as usize]
                .insts
                .iter_mut()
                .find(|i| matches!(i, Inst::Assign { op: Op::Phi(_), dst } if *dst == [phi_dst]))
                .expect("phi allocated before renaming");
            let Inst::Assign {
                op: Op::Phi(incoming),
                ..
            } = phi
            else {
                unreachable!()
            };
            incoming.push((b, val));
        }
    }
    for &c in &children[b as usize] {
        rename(f, c, children, succs, phi_order, stacks, alloc, out);
    }
    for (i, &len) in snapshot.iter().enumerate() {
        stacks[i].truncate(len);
    }
}

fn rewrite_value(v: &mut Value, stacks: &[Vec<LocalId>]) {
    if let Value::Local(l) = *v {
        *v = Value::Local(*stacks[l as usize].last().unwrap());
    }
}
