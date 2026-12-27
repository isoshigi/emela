//! Structural and type verification of an NIR module.
//!
//! A backend only has to handle a module that passes [`verify`]. The verifier checks the shape of
//! every instruction, that all operands have the declared types, that calls agree with the
//! callee's signature, that every block ends in a terminator, and that data relocations fit in
//! their objects.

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

struct Check<'a> {
    m: &'a Module,
    where_: String,
    errors: &'a mut Vec<VerifyError>,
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
        }
        if matches!(sig.ret, Ty::Pair) && sig.params.contains(&Ty::Pair) {
            self.err("pair cannot be a parameter");
        }
    }

    fn value_ty(&mut self, f: &Function, v: Value) -> Option<Ty> {
        match v {
            Value::Local(l) => match f.local_ty(l) {
                Some(t) => Some(t),
                None => {
                    self.err(format!("local #{l} out of range"));
                    None
                }
            },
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

    fn function(&mut self, f: &Function) {
        self.sig(&f.sig);
        if f.blocks.is_empty() {
            self.err("a function has no blocks");
            return;
        }
        if f.entry as usize >= f.blocks.len() {
            self.err("entry block out of range");
        }
        if f.locals.len() < f.sig.params.len() {
            self.err("fewer locals than parameters");
        }
        for (i, &t) in f.locals.iter().enumerate() {
            if !t.is_value() {
                self.err(format!("local #{i} has type {}", t.name()));
            }
        }
        for (bi, b) in f.blocks.iter().enumerate() {
            self.where_ = format!("function `{}` block #{bi}", f.name);
            for inst in &b.insts {
                self.inst(f, inst);
            }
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

    fn inst(&mut self, f: &Function, inst: &Inst) {
        let Inst::Assign { dst, op } = inst;
        match op {
            Op::Const(c) => self.defined(f, dst, &[c.ty()]),
            Op::Null => self.defined(f, dst, &[Ty::Ptr]),
            Op::AddrOfData(_) | Op::AddrOfFunc(_) | Op::AddrOfExtern(_) | Op::AddrOfLocal(_) => {
                self.defined(f, dst, &[Ty::Ptr]);
                if let Op::AddrOfLocal(l) = op {
                    if f.local_ty(*l).is_none() {
                        self.err("local index out of range");
                    }
                }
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
            Op::Copy(v) => {
                let t = self.value_ty(f, *v);
                match t {
                    Some(t) => self.defined(f, dst, &[t]),
                    None => self.defined(f, dst, &[]),
                }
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
                if matches!(op, IntBinOp::UDiv | IntBinOp::URem) && *ty == Scalar::Ptr {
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
