//! Structural, SSA and type verification of an NIR module.
//!
//! A backend only has to handle a module that passes [`verify`]. The verifier checks the shape of
//! every instruction, that every local is defined exactly once and every use is dominated by its
//! definition, that phis sit at block starts with one incoming value per predecessor, that all
//! operands have the declared types, that calls agree with the callee's signature, that every
//! block ends in a terminator, and that data relocations fit in their objects.

use rustc_hash::FxHashMap;

use crate::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyError {
    pub where_: String,
    pub message: String,
}

impl std::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.where_, self.message)
    }
}

pub fn verify(m: &Module) -> Result<(), Vec<VerifyError>> {
    let mut errors = Vec::new();
    let mut check = Check {
        m,
        where_: String::new(),
        errors: &mut errors,
        defs: FxHashMap::default(),
        reachable: Vec::new(),
        dom: Vec::new(),
        preds: Vec::new(),
        cur_block: 0,
        cur_inst: 0,
    };
    let mut names: FxHashMap<&str, &str> = FxHashMap::default();
    for (i, f) in m.functions.iter().enumerate() {
        check.where_ = format!("function #{} `{}`", i, f.name);
        if !is_symbol_name(&f.name) {
            check.err("invalid symbol name");
        }
        if let Some(prev) = names.insert(&f.name, "function") {
            check.err(format!("duplicate symbol `{}` (also a {prev})", f.name));
        }
        check.function(f);
    }
    for (i, d) in m.data.iter().enumerate() {
        check.where_ = format!("data #{} `{}`", i, d.name);
        if !is_symbol_name(&d.name) {
            check.err("invalid symbol name");
        }
        if let Some(prev) = names.insert(&d.name, "data") {
            check.err(format!("duplicate symbol `{}` (also a {prev})", d.name));
        }
        if !d.align.is_power_of_two() || d.align == 0 {
            check.err("alignment must be a power of two");
        }
        for r in &d.relocs {
            if r.offset as usize + 8 > d.bytes.len() {
                check.err("relocation outside the data object");
            }
            check.symbol(r.target);
        }
    }
    for (i, e) in m.externs.iter().enumerate() {
        check.where_ = format!("extern #{} `{}`", i, e.name);
        if e.name.is_empty() || e.name.contains('\0') {
            check.err("invalid extern name");
        }
        check.sig(&e.sig);
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

fn is_symbol_name(s: &str) -> bool {
    !s.is_empty()
        && !s.contains('\0')
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
}

/// Where an SSA value is defined, relative to the current block and instruction index.
#[derive(Clone, Copy)]
struct Def {
    block: BlockId,
    idx: usize,
    is_param: bool,
}

struct Check<'a> {
    m: &'a Module,
    where_: String,
    errors: &'a mut Vec<VerifyError>,
    defs: FxHashMap<LocalId, Def>,
    reachable: Vec<bool>,
    dom: Vec<Vec<bool>>,
    preds: Vec<Vec<BlockId>>,
    cur_block: BlockId,
    /// Index of the current instruction, or `usize::MAX` when checking a predecessor's end.
    cur_inst: usize,
}

impl Check<'_> {
    fn err(&mut self, message: impl Into<String>) {
        self.errors.push(VerifyError {
            where_: self.where_.clone(),
            message: message.into(),
        });
    }

    fn symbol(&mut self, s: Symbol) {
        match s {
            Symbol::Data(i) if (i as usize) < self.m.data.len() => {}
            Symbol::Func(i) if (i as usize) < self.m.functions.len() => {}
            Symbol::Extern(i) if (i as usize) < self.m.externs.len() => {}
            _ => self.err("symbol index out of range"),
        }
    }

    fn sig(&mut self, sig: &Sig) {
        for &t in &sig.params {
            if !t.is_value() {
                self.err("a parameter cannot be void or pair");
            }
            if let Ty::Agg(id) = t
                && self
                    .m
                    .aggs
                    .get(id as usize)
                    .is_none_or(|a| a.leaves.is_empty())
            {
                self.err("an aggregate parameter must have a non-empty layout");
            }
        }
        if matches!(sig.ret, Ty::Pair) && sig.params.contains(&Ty::Pair) {
            self.err("pair cannot be a parameter");
        }
        if let Ty::Agg(id) = sig.ret
            && self
                .m
                .aggs
                .get(id as usize)
                .is_none_or(|a| a.leaves.is_empty())
        {
            self.err("an aggregate result must have a non-empty layout");
        }
    }

    fn check_use(&mut self, l: LocalId) {
        let Some(def) = self.defs.get(&l).copied() else {
            self.err(format!("local #{l} used without a definition"));
            return;
        };
        if def.is_param
            || !self
                .reachable
                .get(self.cur_block as usize)
                .copied()
                .unwrap_or(false)
        {
            return;
        }
        if !self.reachable[def.block as usize] {
            self.err(format!("local #{l} defined in an unreachable block"));
            return;
        }
        if !self.dom[self.cur_block as usize][def.block as usize] {
            self.err(format!("local #{l} does not dominate its use"));
        } else if def.block == self.cur_block && def.idx >= self.cur_inst {
            self.err(format!("local #{l} used before its definition"));
        }
    }

    fn value_ty(&mut self, f: &Function, v: Value) -> Option<Ty> {
        match v {
            Value::Local(l) => {
                self.check_use(l);
                match f.local_ty(l) {
                    Some(t) => Some(t),
                    None => {
                        self.err(format!("local #{l} out of range"));
                        None
                    }
                }
            }
            Value::Const(c) => Some(c.ty()),
            Value::Null => Some(Ty::Ptr),
            Value::Data(d) => {
                if (d as usize) >= self.m.data.len() {
                    self.err("data index out of range");
                }
                Some(Ty::Ptr)
            }
            Value::Func(g) => {
                if (g as usize) >= self.m.functions.len() {
                    self.err("function index out of range");
                }
                Some(Ty::Ptr)
            }
            Value::Extern(e) => {
                if (e as usize) >= self.m.externs.len() {
                    self.err("extern index out of range");
                }
                Some(Ty::Ptr)
            }
        }
    }

    fn expect_scalar(&mut self, f: &Function, v: Value, expected: Scalar) {
        if let Some(t) = self.value_ty(f, v)
            && t != expected.ty()
        {
            self.err(format!("expected {}, found {}", expected.name(), t.name()));
        }
    }

    fn expect(&mut self, f: &Function, v: Value, expected: Ty) {
        if let Some(t) = self.value_ty(f, v)
            && t != expected
        {
            self.err(format!("expected {}, found {}", expected.name(), t.name()));
        }
    }

    /// Successor blocks of a terminator (with duplicates).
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

    fn function(&mut self, f: &Function) {
        self.sig(&f.sig);
        if f.blocks.is_empty() {
            self.err("a function has no blocks");
            return;
        }
        if f.entry as usize >= f.blocks.len() {
            self.err("entry block out of range");
            return;
        }
        if f.locals.len() < f.sig.params.len() {
            self.err("fewer locals than parameters");
        }
        for (i, &t) in f.locals.iter().enumerate() {
            if !t.is_value() {
                self.err(format!("local #{i} has type {}", t.name()));
            }
            if let Ty::Agg(id) = t
                && self
                    .m
                    .aggs
                    .get(id as usize)
                    .is_none_or(|a| a.leaves.is_empty())
            {
                self.err(format!("local #{i} has an invalid aggregate layout"));
            }
        }
        let n = f.blocks.len();
        let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); n];
        for (bi, b) in f.blocks.iter().enumerate() {
            for s in Self::successors(&b.term) {
                if (s as usize) < n && !preds[s as usize].contains(&(bi as BlockId)) {
                    preds[s as usize].push(bi as BlockId);
                }
            }
        }
        let mut reachable = vec![false; n];
        let mut stack = vec![f.entry];
        reachable[f.entry as usize] = true;
        while let Some(b) = stack.pop() {
            for s in Self::successors(&f.blocks[b as usize].term) {
                if (s as usize) < n && !reachable[s as usize] {
                    reachable[s as usize] = true;
                    stack.push(s);
                }
            }
        }
        // Dominator sets over the reachable CFG.
        let mut dom = vec![vec![false; n]; n];
        for b in 0..n {
            if reachable[b] {
                dom[b].copy_from_slice(&reachable);
            }
        }
        dom[f.entry as usize].fill(false);
        dom[f.entry as usize][f.entry as usize] = true;
        loop {
            let mut changed = false;
            for b in 0..n {
                if !reachable[b] || b == f.entry as usize {
                    continue;
                }
                let mut next = vec![false; n];
                next[b] = true;
                let mut first = true;
                for &p in &preds[b] {
                    if !reachable[p as usize] {
                        continue;
                    }
                    if first {
                        next.copy_from_slice(&dom[p as usize]);
                        first = false;
                    } else {
                        for i in 0..n {
                            next[i] &= dom[p as usize][i];
                        }
                    }
                }
                if !first {
                    next[b] = true;
                    if next != dom[b] {
                        dom[b] = next;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        self.defs.clear();
        for i in 0..f.sig.params.len() {
            self.defs.insert(
                i as LocalId,
                Def {
                    block: f.entry,
                    idx: 0,
                    is_param: true,
                },
            );
        }
        self.reachable = reachable;
        self.dom = dom;
        self.preds = preds;

        // First pass: collect every definition (including loop back-edge blocks) so that phi
        // incoming values can refer to definitions in later blocks.
        for (bi, b) in f.blocks.iter().enumerate() {
            self.where_ = format!("function `{}` block #{bi}", f.name);
            for (ii, inst) in b.insts.iter().enumerate() {
                self.cur_block = bi as BlockId;
                self.cur_inst = ii;
                let Inst::Assign { dst, .. } = inst;
                for &l in dst {
                    if self
                        .defs
                        .insert(
                            l,
                            Def {
                                block: bi as BlockId,
                                idx: ii,
                                is_param: false,
                            },
                        )
                        .is_some()
                    {
                        self.err(format!("local #{l} defined more than once (SSA violation)"));
                    }
                }
            }
        }
        // Second pass: check every operand and phi.
        for (bi, b) in f.blocks.iter().enumerate() {
            self.where_ = format!("function `{}` block #{bi}", f.name);
            self.cur_block = bi as BlockId;
            let mut seen_non_phi = false;
            for (ii, inst) in b.insts.iter().enumerate() {
                self.cur_inst = ii;
                let Inst::Assign { op, .. } = inst;
                if matches!(op, Op::Phi(_)) {
                    if seen_non_phi {
                        self.err("phi must precede all non-phi instructions in its block");
                    }
                } else {
                    seen_non_phi = true;
                }
                self.inst_no_defs(f, inst);
            }
            self.cur_inst = usize::MAX;
            self.term(f, &b.term);
        }
    }

    fn defined(&mut self, f: &Function, dst: &[LocalId], expected: &[Ty]) {
        if dst.len() != expected.len() {
            self.err(format!(
                "instruction defines {} locals, expected {}",
                dst.len(),
                expected.len()
            ));
            return;
        }
        for (&l, &t) in dst.iter().zip(expected) {
            match f.local_ty(l) {
                Some(actual) if actual == t => {}
                Some(actual) => self.err(format!(
                    "local #{l} has type {}, expected {}",
                    actual.name(),
                    t.name()
                )),
                None => self.err(format!("local #{l} out of range")),
            }
        }
    }

    fn inst_no_defs(&mut self, f: &Function, inst: &Inst) {
        let Inst::Assign { dst, op } = inst;
        match op {
            Op::Const(c) => self.defined(f, dst, &[c.ty()]),
            Op::Null => self.defined(f, dst, &[Ty::Ptr]),
            Op::AddrOfData(_) | Op::AddrOfFunc(_) | Op::AddrOfExtern(_) => {
                self.defined(f, dst, &[Ty::Ptr]);
                if let Op::AddrOfData(d) = op {
                    self.symbol(Symbol::Data(*d));
                }
                if let Op::AddrOfFunc(g) = op {
                    self.symbol(Symbol::Func(*g));
                }
                if let Op::AddrOfExtern(e) = op {
                    self.symbol(Symbol::Extern(*e));
                }
            }
            Op::Phi(incoming) => {
                let t = match dst.first().and_then(|&l| f.local_ty(l)) {
                    Some(t) => t,
                    None => Ty::Void,
                };
                let b = self.cur_block as usize;
                if incoming.len() != self.preds[b].len() {
                    self.err(format!(
                        "phi has {} incoming values, block has {} predecessors",
                        incoming.len(),
                        self.preds[b].len()
                    ));
                }
                let saved_block = self.cur_block;
                let saved_inst = self.cur_inst;
                for &(pred, v) in incoming {
                    if !self.preds[b].contains(&pred) {
                        self.err(format!("phi incoming from b{pred}, not a predecessor"));
                    } else if (pred as usize) < self.dom.len() {
                        self.cur_block = pred;
                        self.cur_inst = usize::MAX;
                        self.expect(f, v, t);
                    }
                }
                self.cur_block = saved_block;
                self.cur_inst = saved_inst;
                self.defined(f, dst, &[t]);
            }
            Op::AggZero(id) => {
                if self
                    .m
                    .aggs
                    .get(*id as usize)
                    .is_none_or(|a| a.leaves.is_empty())
                {
                    self.err("agg_zero has an invalid layout");
                }
                self.defined(f, dst, &[Ty::Agg(*id)]);
            }
            Op::Agg(values) => {
                let id = match dst.first().and_then(|&l| f.local_ty(l)) {
                    Some(Ty::Agg(id)) => id,
                    _ => {
                        self.err("agg must define an aggregate local");
                        return;
                    }
                };
                let Some(agg) = self.m.aggs.get(id as usize) else {
                    self.err("agg has an invalid layout");
                    return;
                };
                if values.len() != agg.leaves.len() {
                    self.err(format!(
                        "agg has {} leaves, expected {}",
                        values.len(),
                        agg.leaves.len()
                    ));
                }
                for (v, &s) in values.iter().zip(&agg.leaves) {
                    self.expect(f, *v, s.ty());
                }
                self.defined(f, dst, &[Ty::Agg(id)]);
            }
            Op::AggGet { base, index } => {
                let id = match self.value_ty(f, *base) {
                    Some(Ty::Agg(id)) => id,
                    Some(t) => {
                        self.err(format!(
                            "agg_get base has type {}, expected an aggregate",
                            t.name()
                        ));
                        return;
                    }
                    None => return,
                };
                let Some(agg) = self.m.aggs.get(id as usize) else {
                    self.err("agg_get base has an invalid layout");
                    return;
                };
                let Some(&s) = agg.leaves.get(*index as usize) else {
                    self.err("agg_get index out of range");
                    return;
                };
                self.defined(f, dst, &[s.ty()]);
            }
            Op::Copy(v) => {
                let t = self.value_ty(f, *v);
                match t {
                    Some(t) => self.defined(f, dst, &[t]),
                    None => self.defined(f, dst, &[]),
                }
            }
            Op::Select { cond, then_, else_ } => {
                self.expect(f, *cond, Ty::I32);
                let ty = self.value_ty(f, *then_);
                if let Some(ty) = ty
                    && !ty.is_value()
                {
                    self.err("select arm cannot be void or pair");
                }
                let ty = ty.unwrap_or(Ty::I32);
                self.expect(f, *else_, ty);
                self.defined(f, dst, &[ty]);
            }
            Op::Convert { value, to } => {
                match (*to, self.value_ty(f, *value)) {
                    (Scalar::I32 | Scalar::I64, Some(t)) if t.is_value() && t != Ty::F64 => {}
                    (Scalar::F64, Some(Ty::I32 | Ty::I64)) => {}
                    (_, Some(t)) => self.err(format!("cannot convert from {}", t.name())),
                    (_, None) => {}
                }
                self.defined(f, dst, &[to.ty()]);
            }
            Op::PtrAdd { base, offset } => {
                self.expect(f, *base, Ty::Ptr);
                self.expect(f, *offset, Ty::I64);
                self.defined(f, dst, &[Ty::Ptr]);
            }
            Op::Bitcast { value, to } => {
                match (self.value_ty(f, *value), *to) {
                    (Some(Ty::I64), Scalar::F64 | Scalar::Ptr) => {}
                    (Some(Ty::F64), Scalar::I64) => {}
                    (Some(Ty::Ptr), Scalar::I64) => {}
                    (Some(t), _) => self.err(format!("cannot bitcast from {}", t.name())),
                    (None, _) => {}
                }
                self.defined(f, dst, &[to.ty()]);
            }
            Op::IntBin { op, ty, a, b } => {
                if !ty.is_int() && *ty != Scalar::Ptr {
                    self.err("integer binary operation on a non-integer type");
                }
                if matches!(
                    op,
                    IntBinOp::SDiv | IntBinOp::SRem | IntBinOp::UDiv | IntBinOp::URem
                ) && *ty == Scalar::Ptr
                {
                    self.err("division of pointers");
                }
                self.expect_scalar(f, *a, *ty);
                self.expect_scalar(f, *b, *ty);
                self.defined(f, dst, &[ty.ty()]);
            }
            Op::F64Bin { op: _, a, b } => {
                self.expect(f, *a, Ty::F64);
                self.expect(f, *b, Ty::F64);
                self.defined(f, dst, &[Ty::F64]);
            }
            Op::Un { op, ty, a } => {
                self.expect_scalar(f, *a, *ty);
                let ret = if *op == UnOp::LogNot {
                    Ty::I32
                } else {
                    ty.ty()
                };
                self.defined(f, dst, &[ret]);
            }
            Op::Cmp { op, ty, a, b } => {
                if matches!(op, CmpOp::Flt | CmpOp::Fle | CmpOp::Fgt | CmpOp::Fge) && !ty.is_float()
                {
                    self.err("comparison does not match its operand type");
                }
                if matches!(op, CmpOp::Ult | CmpOp::Ule | CmpOp::Ugt | CmpOp::Uge)
                    && *ty == Scalar::F64
                {
                    self.err("unsigned comparison on a float");
                }
                self.expect_scalar(f, *a, *ty);
                self.expect_scalar(f, *b, *ty);
                self.defined(f, dst, &[Ty::I32]);
            }
            Op::Load {
                ty,
                base,
                offset: _,
            } => {
                self.expect(f, *base, Ty::Ptr);
                self.defined(f, dst, &[ty.ty()]);
            }
            Op::Store {
                ty,
                base,
                offset: _,
                value,
            } => {
                self.expect(f, *base, Ty::Ptr);
                self.expect(f, *value, ty.ty());
                self.defined(f, dst, &[]);
            }
            Op::Call { callee, sig, args } => {
                self.sig(sig);
                let declared = match callee {
                    Callee::Direct(g) => {
                        self.symbol(Symbol::Func(*g));
                        Some(&self.m.functions[*g as usize].sig)
                    }
                    Callee::Extern(e) => {
                        self.symbol(Symbol::Extern(*e));
                        Some(&self.m.externs[*e as usize].sig)
                    }
                    Callee::Indirect(v) => {
                        self.expect(f, *v, Ty::Ptr);
                        None
                    }
                };
                if let Some(declared) = declared
                    && declared != sig
                {
                    self.err("call signature does not match the callee");
                }
                if args.len() != sig.params.len() {
                    self.err("call argument count does not match the signature");
                }
                for (a, &t) in args.iter().zip(&sig.params) {
                    self.expect(f, *a, t);
                }
                let rets: Vec<Ty> = match sig.ret {
                    Ty::Void => Vec::new(),
                    Ty::Pair => vec![Ty::I64, Ty::I64],
                    t => vec![t],
                };
                self.defined(f, dst, &rets);
            }
        }
    }

    fn term(&mut self, f: &Function, term: &Term) {
        match term {
            Term::Br(t) => self.block(f, *t),
            Term::BrIf { cond, then_, else_ } => {
                self.expect(f, *cond, Ty::I32);
                self.block(f, *then_);
                self.block(f, *else_);
            }
            Term::Switch {
                on,
                ty,
                cases,
                default,
            } => {
                if !matches!(ty, Scalar::I32 | Scalar::I64) {
                    self.err("switch scrutinee must be i32 or i64");
                }
                self.expect_scalar(f, *on, *ty);
                let mut seen = Vec::new();
                for &(key, t) in cases {
                    if seen.contains(&key) {
                        self.err(format!("duplicate switch case {key}"));
                    }
                    seen.push(key);
                    self.block(f, t);
                }
                self.block(f, *default);
            }
            Term::Return(values) => {
                let expected: Vec<Ty> = match f.sig.ret {
                    Ty::Void => Vec::new(),
                    Ty::Pair => vec![Ty::I64, Ty::I64],
                    t => vec![t],
                };
                if values.len() != expected.len() {
                    self.err("return value count does not match the signature");
                }
                for (v, &t) in values.iter().zip(&expected) {
                    self.expect(f, *v, t);
                }
            }
            Term::Unreachable => {}
        }
    }

    fn block(&mut self, f: &Function, b: BlockId) {
        if b as usize >= f.blocks.len() {
            self.err("branch target out of range");
        }
    }
}
