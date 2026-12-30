//! Control-flow helpers used by the planner and the plan verifier: dominance, natural loops
//! and edge iteration. The analysis is structural over the explicit CFG of the fragment.

use rustc_hash::{FxHashMap, FxHashSet};

use crate::ir::{BlockId, Function};

#[derive(Debug, Clone)]
pub(crate) struct LoopInfo {
    pub header: BlockId,
    /// Blocks belonging to the natural loop, including the header.
    pub body: FxHashSet<BlockId>,
}

impl LoopInfo {
    pub fn contains(&self, block: BlockId) -> bool {
        self.body.contains(&block)
    }
}

#[derive(Debug, Clone)]
pub(crate) struct Cfg {
    succ: FxHashMap<BlockId, Vec<BlockId>>,
    preds: FxHashMap<BlockId, Vec<BlockId>>,
    dom: FxHashMap<BlockId, FxHashSet<BlockId>>,
    pub loops: Vec<LoopInfo>,
}

impl Cfg {
    pub fn new(f: &Function) -> Self {
        let mut succ = FxHashMap::default();
        let mut preds = FxHashMap::default();
        let mut blocks = Vec::new();
        for (bid, block) in f.blocks.iter() {
            blocks.push(bid);
            let mut out = Vec::new();
            if let Some(term) = &block.term {
                for branch in term.branches() {
                    if f.block_exists(branch.target) && !out.contains(&branch.target) {
                        out.push(branch.target);
                    }
                }
            }
            succ.insert(bid, out);
        }
        for (bid, _) in f.blocks.iter() {
            if let Some(out) = succ.get(&bid) {
                for &target in out {
                    preds.entry(target).or_insert_with(Vec::new).push(bid);
                }
            }
        }
        let entry = f.entry;
        let mut cfg = Cfg {
            succ,
            preds,
            dom: FxHashMap::default(),
            loops: Vec::new(),
        };
        if !f.block_exists(entry) {
            return cfg;
        }
        // Reachability from entry; unreachable blocks have empty dominator sets.
        let mut reachable: FxHashSet<BlockId> = FxHashSet::default();
        let mut work = vec![entry];
        reachable.insert(entry);
        while let Some(block) = work.pop() {
            for &next in cfg.succ_of(block) {
                if reachable.insert(next) {
                    work.push(next);
                }
            }
        }
        for &block in &blocks {
            if !reachable.contains(&block) {
                cfg.dom.insert(block, FxHashSet::default());
                continue;
            }
            if block == entry {
                let mut set = FxHashSet::default();
                set.insert(block);
                cfg.dom.insert(block, set);
            } else {
                cfg.dom.insert(block, reachable.clone());
            }
        }
        loop {
            let mut changed = false;
            for &block in &blocks {
                if block == entry || !reachable.contains(&block) {
                    continue;
                }
                let live_preds: Vec<BlockId> = cfg
                    .preds_of(block)
                    .into_iter()
                    .filter(|p| reachable.contains(p))
                    .collect();
                let mut next = if live_preds.is_empty() {
                    FxHashSet::default()
                } else {
                    let mut set = cfg.dom.get(&live_preds[0]).cloned().unwrap_or_default();
                    for pred in &live_preds[1..] {
                        if let Some(pd) = cfg.dom.get(pred) {
                            set.retain(|x| pd.contains(x));
                        }
                    }
                    set
                };
                next.insert(block);
                if cfg.dom.get(&block) != Some(&next) {
                    cfg.dom.insert(block, next);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // Natural loops from dominance back edges.
        let mut loop_map: FxHashMap<BlockId, FxHashSet<BlockId>> = FxHashMap::default();
        for &src in &blocks {
            if !reachable.contains(&src) {
                continue;
            }
            for &dst in cfg.succ_of(src) {
                if reachable.contains(&dst) && cfg.dominates(dst, src) {
                    let body = loop_map.entry(dst).or_default();
                    body.insert(dst);
                    if body.insert(src) {
                        let mut stack = vec![src];
                        while let Some(node) = stack.pop() {
                            for pred in cfg.preds_of(node) {
                                if reachable.contains(&pred) && body.insert(pred) {
                                    stack.push(pred);
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut loops: Vec<LoopInfo> = loop_map
            .into_iter()
            .map(|(header, body)| LoopInfo { header, body })
            .collect();
        loops.sort_by_key(|l| (u32::from(l.header.into_raw()), l.body.len()));
        cfg.loops = loops;
        cfg
    }

    pub fn succ_of(&self, block: BlockId) -> &[BlockId] {
        self.succ.get(&block).map(Vec::as_slice).unwrap_or(&[])
    }

    pub fn preds_of(&self, block: BlockId) -> Vec<BlockId> {
        self.preds.get(&block).cloned().unwrap_or_default()
    }

    pub fn dominates(&self, dominator: BlockId, block: BlockId) -> bool {
        self.dom
            .get(&block)
            .map(|set| set.contains(&dominator))
            .unwrap_or(false)
    }

    /// The innermost natural loop whose body contains `block`.
    pub fn innermost_loop_of(&self, block: BlockId) -> Option<&LoopInfo> {
        self.loops
            .iter()
            .filter(|l| l.body.contains(&block))
            .min_by_key(|l| (l.body.len(), u32::from(l.header.into_raw())))
    }
}
