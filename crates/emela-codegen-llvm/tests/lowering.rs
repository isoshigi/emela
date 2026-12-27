//! IR-level tests: every module is validated with `emela_lir::verify`, lowered, parsed back with
//! `inkwell`, and checked with `Module::verify()`.

use emela_codegen_llvm::{Error, OptLevel, compile, compile_ir, compile_with_opt};
use emela_core::{External, TypeId};
use emela_lir::{
    Const, FnBuilder, Module, Operand, PrimOp, PrimTy, Term, Value, verify,
};
use inkwell::context::Context;
use inkwell::memory_buffer::MemoryBuffer;

fn check_ir(lir: &Module) -> String {
    verify(lir).unwrap_or_else(|e| panic!("invalid LIR test module: {e:?}"));
    let ir = compile_ir(lir).unwrap_or_else(|e| panic!("compile_ir failed: {e}"));
    // Parse the emitted IR back with inkwell and run LLVM's own verifier on it.
    let context = Context::create();
    let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "test.ll");
    let parsed = context
        .create_module_from_ir(buffer)
        .unwrap_or_else(|e| panic!("emitted IR does not parse: {e}"));
    parsed
        .verify()
        .unwrap_or_else(|e| panic!("emitted IR failed LLVM verification: {e}"));
    ir
}

#[test]
fn arithmetic_and_comparisons() {
    let core = emela_core::Module::new();
    let mut lir = Module::new(core);
    let mut b = FnBuilder::new(&lir.core, "arith");
    b.set_ret(TypeId::INT);
    let x = b.param("x", TypeId::INT);
    let k = b.assign("k", TypeId::INT, Value::Const(Const::Int(7)));
    let sum = b.assign(
        "sum",
        TypeId::INT,
        Value::Prim {
            op: PrimOp::Add,
            ty: PrimTy::I32,
            args: vec![x.into(), k.into()],
        },
    );
    let prod = b.assign(
        "prod",
        TypeId::INT,
        Value::Prim {
            op: PrimOp::Mul,
            ty: PrimTy::I32,
            args: vec![sum.into(), Const::Int(3).into()],
        },
    );
    let neg = b.assign(
        "neg",
        TypeId::INT,
        Value::Prim {
            op: PrimOp::Neg,
            ty: PrimTy::I32,
            args: vec![prod.into()],
        },
    );
    let not = b.assign(
        "not",
        TypeId::BOOL,
        Value::Prim {
            op: PrimOp::Not,
            ty: PrimTy::I32,
            args: vec![neg.into()],
        },
    );
    let cmp = b.assign(
        "cmp",
        TypeId::INT,
        Value::Prim {
            op: PrimOp::Lt,
            ty: PrimTy::I32,
            args: vec![not.into(), Const::Int(1).into()],
        },
    );
    b.term(Term::Return(Some(cmp.into())));
    lir.add(b.finish());

    let ir = check_ir(&lir);
    assert!(ir.contains("define internal i32 @arith(i32 %x)"), "{ir}");
    assert!(ir.contains("add i32"), "{ir}");
    assert!(ir.contains("mul i32"), "{ir}");
    assert!(ir.contains("icmp slt i32"), "{ir}");
    assert!(ir.contains("zext i1"), "{ir}");

    let out = compile(&lir).unwrap();
    assert_eq!(out.functions, 1);
    assert_eq!(out.stmts, 6);
    assert!(out.object.starts_with(b"\x7fELF"));
}

#[test]
fn if_yield_merge_abs() {
    let core = emela_core::Module::new();
    let mut lir = Module::new(core);
    let mut b = FnBuilder::new(&lir.core, "abs");
    b.set_ret(TypeId::INT);
    let n = b.param("n", TypeId::INT);
    let cond = b.assign(
        "neg",
        TypeId::BOOL,
        Value::Prim {
            op: PrimOp::Lt,
            ty: PrimTy::I32,
            args: vec![n.into(), Const::Int(0).into()],
        },
    );
    let r = b.var("r", TypeId::INT);
    b.if_(
        Some(r),
        cond,
        |b| {
            let m = b.assign(
                "m",
                TypeId::INT,
                Value::Prim {
                    op: PrimOp::Neg,
                    ty: PrimTy::I32,
                    args: vec![n.into()],
                },
            );
            b.term(Term::Yield(Some(m.into())));
        },
        |b| b.term(Term::Yield(Some(n.into()))),
    );
    b.term(Term::Return(Some(r.into())));
    lir.add(b.finish());

    let ir = check_ir(&lir);
    assert!(ir.contains("if.then"), "{ir}");
    assert!(ir.contains("if.else"), "{ir}");
    assert!(ir.contains("if.end"), "{ir}");
    assert!(ir.contains("br i1"), "{ir}");
}

#[test]
fn loop_sum_one_to_n() {
    let core = emela_core::Module::new();
    let mut lir = Module::new(core);
    let mut b = FnBuilder::new(&lir.core, "sum_to");
    b.set_ret(TypeId::INT);
    let n = b.param("n", TypeId::INT);
    let i = b.var("i", TypeId::INT);
    let acc = b.var("acc", TypeId::INT);
    let res = b.var("res", TypeId::INT);
    b.loop_(
        Some(res),
        vec![(i, Const::Int(1).into()), (acc, Const::Int(0).into())],
        |b| {
            let done = b.assign(
                "done",
                TypeId::BOOL,
                Value::Prim {
                    op: PrimOp::Gt,
                    ty: PrimTy::I32,
                    args: vec![i.into(), n.into()],
                },
            );
            let exit = b.var("exit", TypeId::INT);
            b.if_(
                Some(exit),
                done,
                |b| b.term(Term::Yield(Some(acc.into()))),
                |b| {
                    let next_acc = b.assign(
                        "next_acc",
                        TypeId::INT,
                        Value::Prim {
                            op: PrimOp::Add,
                            ty: PrimTy::I32,
                            args: vec![acc.into(), i.into()],
                        },
                    );
                    let next_i = b.assign(
                        "next_i",
                        TypeId::INT,
                        Value::Prim {
                            op: PrimOp::Add,
                            ty: PrimTy::I32,
                            args: vec![i.into(), Const::Int(1).into()],
                        },
                    );
                    b.term(Term::Recur(vec![next_i.into(), next_acc.into()]));
                },
            );
            b.term(Term::Yield(Some(exit.into())));
        },
    );
    b.term(Term::Return(Some(res.into())));
    lir.add(b.finish());

    let ir = check_ir(&lir);
    assert!(ir.contains("loop.body"), "{ir}");
    assert!(ir.contains("loop.end"), "{ir}");
    // The outer `if` yields into its own `dst` and then yields out of the loop.
    assert!(ir.contains("if.end"), "{ir}");
}

#[test]
fn direct_calls_and_external_declaration() {
    let core = emela_core::Module::new();
    let mut lir = Module::new(core);
    let mut decl = FnBuilder::new(&lir.core, "ext_double");
    decl.set_ret(TypeId::INT);
    let _arg = decl.param("a", TypeId::INT);
    let external = decl.finish_external(External {
        bindings: vec![emela_core::ExternalBinding {
            target: "c".into(),
            host: emela_core::HostRef::Global("host_double".into()),
        }],
    });
    lir.add(external);

    let mut b = FnBuilder::new(&lir.core, "twice");
    b.set_ret(TypeId::INT);
    let x = b.param("x", TypeId::INT);
    let d = b.assign(
        "d",
        TypeId::INT,
        Value::Call {
            callee: emela_lir::Callee::Direct(lir.functions.iter().next().unwrap().0),
            args: vec![x.into()],
            suspends: false,
            on_fail: None,
        },
    );
    b.term(Term::Return(Some(d.into())));
    let twice = lir.add(b.finish());

    let mut c = FnBuilder::new(&lir.core, "quad");
    c.set_ret(TypeId::INT);
    let y = c.param("y", TypeId::INT);
    let t = c.assign(
        "t",
        TypeId::INT,
        Value::Call {
            callee: emela_lir::Callee::Direct(twice),
            args: vec![y.into()],
            suspends: false,
            on_fail: None,
        },
    );
    c.term(Term::Return(Some(t.into())));
    lir.add(c.finish());

    let ir = check_ir(&lir);
    assert!(ir.contains("declare i32 @host_double(i32"), "{ir}");
    assert!(ir.contains("call i32 @host_double"), "{ir}");
    assert!(ir.contains("call i32 @twice"), "{ir}");
    assert!(ir.contains("define internal i32 @quad"), "{ir}");
}

#[test]
fn signed_unsigned_float_and_prim_types() {
    let core = emela_core::Module::new();
    let mut lir = Module::new(core);
    let mut b = FnBuilder::new(&lir.core, "prim_variants");
    b.set_ret(TypeId::INT);
    let a = b.param("a", TypeId::INT);
    let c = b.assign(
        "c",
        TypeId::INT,
        Value::Prim {
            op: PrimOp::Lt,
            ty: PrimTy::U32,
            args: vec![a.into(), Const::Int(-1).into()],
        },
    );
    let d = b.assign(
        "d",
        TypeId::INT,
        Value::Prim {
            op: PrimOp::Add,
            ty: PrimTy::U8,
            args: vec![c.into(), Const::Int(255).into()],
        },
    );
    let q = b.assign(
        "q",
        TypeId::INT,
        Value::Prim {
            op: PrimOp::Div,
            ty: PrimTy::U32,
            args: vec![d.into(), Const::Int(2).into()],
        },
    );
    b.term(Term::Return(Some(q.into())));
    lir.add(b.finish());

    let ir = check_ir(&lir);
    assert!(ir.contains("icmp ult i32"), "{ir}");
    assert!(ir.contains("and i32"), "{ir}");
    assert!(ir.contains("udiv i32"), "{ir}");
    assert!(ir.contains("call void @llvm.trap()"), "{ir}");
}

#[test]
fn opt_levels_emit_objects() {
    let core = emela_core::Module::new();
    let mut lir = Module::new(core);
    let mut b = FnBuilder::new(&lir.core, "id");
    b.set_ret(TypeId::INT);
    b.set_exported();
    let x = b.param("x", TypeId::INT);
    b.term(Term::Return(Some(x.into())));
    lir.add(b.finish());
    verify(&lir).unwrap();

    for opt in [
        OptLevel::None,
        OptLevel::Less,
        OptLevel::Default,
        OptLevel::Aggressive,
    ] {
        let out = compile_with_opt(&lir, opt).unwrap();
        assert!(out.object.starts_with(b"\x7fELF"), "opt {opt:?}");
        assert!(out.ir.contains("@id"), "opt {opt:?}");
        assert_eq!(out.functions, 1);
    }
}

fn assert_unsupported(lir: &Module, feature: &str) {
    match compile_ir(lir) {
        Err(Error::Unsupported { feature: got, .. }) => {
            assert_eq!(got, feature);
        }
        Err(other) => panic!("expected Unsupported({feature}), got {other}"),
        Ok(ir) => panic!("expected Unsupported({feature}), got IR:\n{ir}"),
    }
}

#[test]
fn unsupported_constructs_are_rejected() {
    // Stmt::Drop.
    {
        let core = emela_core::Module::new();
        let mut lir = Module::new(core);
        let mut b = FnBuilder::new(&lir.core, "with_drop");
        let v = b.var("v", TypeId::INT);
        b.let_(Some(v), Value::Const(Const::Int(1)));
        b.stmt(emela_lir::Stmt::Drop(v));
        b.term(Term::Return(None));
        lir.add(b.finish());
        assert_unsupported(&lir, "Stmt::Drop");
    }
    // Value::Runtime.
    {
        let core = emela_core::Module::new();
        let mut lir = Module::new(core);
        let mut b = FnBuilder::new(&lir.core, "with_runtime");
        b.let_(
            None,
            Value::Runtime {
                op: emela_lir::RuntimeOp::Point,
                args: vec![],
            },
        );
        b.term(Term::Return(None));
        lir.add(b.finish());
        assert_unsupported(&lir, "Value::Runtime");
    }
    // Stmt::Switch.
    {
        let core = emela_core::Module::new();
        let mut lir = Module::new(core);
        let mut b = FnBuilder::new(&lir.core, "with_switch");
        let x = b.var("x", TypeId::INT);
        b.stmt(emela_lir::Stmt::Switch {
            dst: None,
            on: emela_lir::SwitchOn::Lit(x),
            cases: vec![],
            default: None,
        });
        b.term(Term::Return(None));
        lir.add(b.finish());
        assert_unsupported(&lir, "Stmt::Switch");
    }
    // Term::Fail.
    {
        let core = emela_core::Module::new();
        let mut lir = Module::new(core);
        let mut b = FnBuilder::new(&lir.core, "with_fail");
        b.set_fails();
        b.term(Term::Fail(Operand::Const(Const::Int(0))));
        lir.add(b.finish());
        assert_unsupported(&lir, "Term::Fail");
    }
}
