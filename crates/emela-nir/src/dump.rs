//! A human-readable dump of a NIR module (for lowering snapshots and debugging).

use std::fmt::Write;

use crate::*;

pub fn dump(m: &Module) -> String {
    let mut s = String::new();
    for (i, a) in m.aggs.iter().enumerate() {
        let leaves: Vec<&str> = a.leaves.iter().map(|l| l.name()).collect();
        let _ = writeln!(s, "agg a{i} {} ({})", a.name, leaves.join(", "));
    }
    for (i, e) in m.externs.iter().enumerate() {
        let _ = writeln!(s, "extern e{i} {} {}", e.name, sig(&e.sig));
    }
    for (i, d) in m.data.iter().enumerate() {
        let link = linkage(d.linkage);
        let _ = writeln!(
            s,
            "data d{i} {link} {} align={} bytes={}",
            d.name,
            d.align,
            d.bytes.len()
        );
        for r in &d.relocs {
            let _ = writeln!(s, "  reloc @{} = {}", r.offset, sym(r.target));
        }
    }
    for (i, f) in m.functions.iter().enumerate() {
        let link = linkage(f.linkage);
        let _ = writeln!(s, "fn f{i} {link} {} {}", f.name, sig(&f.sig));
        for (l, &t) in f.locals.iter().enumerate() {
            let role = if l < f.sig.params.len() {
                "param"
            } else {
                "local"
            };
            let _ = writeln!(s, "  {role} %{l}: {}", ty_name(t));
        }
        for (bi, b) in f.blocks.iter().enumerate() {
            let _ = writeln!(s, "  b{bi}:");
            for inst in &b.insts {
                let Inst::Assign { dst, op } = inst;
                let ds: Vec<String> = dst.iter().map(|l| format!("%{l}")).collect();
                let _ = writeln!(s, "    {} = {}", ds.join(", "), operation(op));
            }
            let _ = writeln!(s, "    {}", term(&b.term));
        }
    }
    s
}

fn linkage(l: Linkage) -> &'static str {
    match l {
        Linkage::Internal => "internal",
        Linkage::External => "external",
    }
}

fn ty_name(t: Ty) -> String {
    match t {
        Ty::Agg(id) => format!("agg{id}"),
        _ => t.name().to_owned(),
    }
}

fn sig(s: &Sig) -> String {
    let ps: Vec<String> = s.params.iter().map(|t| ty_name(*t)).collect();
    format!("({}) -> {}", ps.join(", "), ty_name(s.ret))
}

fn sym(s: Symbol) -> String {
    match s {
        Symbol::Data(i) => format!("d{i}"),
        Symbol::Func(i) => format!("f{i}"),
        Symbol::Extern(i) => format!("e{i}"),
    }
}

fn val(v: Value) -> String {
    match v {
        Value::Local(l) => format!("%{l}"),
        Value::Const(Const::I32(n)) => format!("i32 {n}"),
        Value::Const(Const::I64(n)) => format!("i64 {n}"),
        Value::Const(Const::F64Bits(b)) => format!("f64bits {b:#x}"),
        Value::Null => "null".into(),
        Value::Data(d) => format!("d{d}"),
        Value::Func(f) => format!("f{f}"),
        Value::Extern(e) => format!("e{e}"),
    }
}

fn op_int(op: IntBinOp) -> &'static str {
    match op {
        IntBinOp::Add => "add",
        IntBinOp::Sub => "sub",
        IntBinOp::Mul => "mul",
        IntBinOp::SDiv => "sdiv",
        IntBinOp::SRem => "srem",
        IntBinOp::UDiv => "udiv",
        IntBinOp::URem => "urem",
        IntBinOp::BitAnd => "and",
        IntBinOp::BitOr => "or",
        IntBinOp::BitXor => "xor",
        IntBinOp::Shl => "shl",
        IntBinOp::Shr => "shr",
        IntBinOp::UShr => "ushr",
    }
}

fn operation(op: &Op) -> String {
    match op {
        Op::Const(c) => val(Value::Const(*c)),
        Op::Null => "null".into(),
        Op::AddrOfData(d) => format!("addr d{d}"),
        Op::AddrOfFunc(f) => format!("addr f{f}"),
        Op::AddrOfExtern(e) => format!("addr e{e}"),
        Op::Phi(incoming) => {
            let ins: Vec<String> = incoming
                .iter()
                .map(|(b, v)| format!("b{b}: {}", val(*v)))
                .collect();
            format!("phi [{}]", ins.join(", "))
        }
        Op::AggZero(id) => format!("agg_zero a{id}"),
        Op::Agg(values) => {
            let vs: Vec<String> = values.iter().map(|v| val(*v)).collect();
            format!("agg [{}]", vs.join(", "))
        }
        Op::AggGet { base, index } => format!("agg_get {}, {index}", val(*base)),
        Op::Copy(v) => format!("copy {}", val(*v)),
        Op::Select { cond, then_, else_ } => {
            format!("select {}, {}, {}", val(*cond), val(*then_), val(*else_))
        }
        Op::Convert { value, to } => format!("convert {} to {}", val(*value), to.name()),
        Op::PtrAdd { base, offset } => format!("ptradd {}, {}", val(*base), val(*offset)),
        Op::Bitcast { value, to } => format!("bitcast {} to {}", val(*value), to.name()),
        Op::IntBin { op, ty, a, b } => {
            format!("{}.{} {}, {}", op_int(*op), ty.name(), val(*a), val(*b))
        }
        Op::F64Bin { op, a, b } => {
            let sym = match op {
                F64BinOp::Add => "add",
                F64BinOp::Sub => "sub",
                F64BinOp::Mul => "mul",
                F64BinOp::Div => "div",
                F64BinOp::Rem => "rem",
            };
            format!("f64.{sym} {}, {}", val(*a), val(*b))
        }
        Op::Un { op, ty, a } => {
            let sym = match op {
                UnOp::Neg => "neg",
                UnOp::BitNot => "not",
                UnOp::LogNot => "lnot",
            };
            format!("{}.{} {}", sym, ty.name(), val(*a))
        }
        Op::Cmp { op, ty, a, b } => {
            let sym = match op {
                CmpOp::Eq => "eq",
                CmpOp::Ne => "ne",
                CmpOp::Lt => "lt",
                CmpOp::Le => "le",
                CmpOp::Gt => "gt",
                CmpOp::Ge => "ge",
                CmpOp::Ult => "ult",
                CmpOp::Ule => "ule",
                CmpOp::Ugt => "ugt",
                CmpOp::Uge => "uge",
                CmpOp::Flt => "flt",
                CmpOp::Fle => "fle",
                CmpOp::Fgt => "fgt",
                CmpOp::Fge => "fge",
            };
            format!("cmp.{sym}.{} {}, {}", ty.name(), val(*a), val(*b))
        }
        Op::Load { ty, base, offset } => {
            format!("load.{}.{} +{}", ty.name(), val(*base), offset)
        }
        Op::Store {
            ty,
            base,
            offset,
            value,
        } => {
            format!(
                "store.{} {} +{}, {}",
                ty.name(),
                val(*base),
                offset,
                val(*value)
            )
        }
        Op::Call { callee, sig, args } => {
            let c = match callee {
                Callee::Direct(f) => format!("f{f}"),
                Callee::Extern(e) => format!("e{e}"),
                Callee::Indirect(v) => format!("*{}", val(*v)),
            };
            let a: Vec<String> = args.iter().map(|v| val(*v)).collect();
            format!("call {c} {}({})", crate::dump::sig(sig), a.join(", "))
        }
    }
}

fn term(t: &Term) -> String {
    match t {
        Term::Br(b) => format!("br b{b}"),
        Term::BrIf { cond, then_, else_ } => format!("br_if {} b{then_} b{else_}", val(*cond)),
        Term::Switch {
            on,
            ty,
            cases,
            default,
        } => {
            let cs: Vec<String> = cases.iter().map(|(k, b)| format!("{k}: b{b}")).collect();
            format!(
                "switch.{}.{} [{}] else b{default}",
                ty.name(),
                val(*on),
                cs.join(", ")
            )
        }
        Term::Return(vs) => {
            let v: Vec<String> = vs.iter().map(|x| val(*x)).collect();
            format!("return {}", v.join(", "))
        }
        Term::Unreachable => "unreachable".into(),
    }
}
