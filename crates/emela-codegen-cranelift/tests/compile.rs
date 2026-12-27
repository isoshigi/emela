//! Tests for the minimal Cranelift prototype: LIR lowering, ELF object emission and native
//! execution through `cc`.

use emela_codegen_cranelift::{Error, OptLevel, compile, compile_ir, compile_with_opt};
use emela_core::TypeId;
use emela_lir::{Const, FnBuilder, Operand, PrimOp, PrimTy, Term, Value, verify};
use object::{Object, ObjectSymbol};

fn prim(op: PrimOp, ty: PrimTy, args: Vec<Operand>) -> Value {
    Value::Prim { op, ty, args }
}

fn module_with(functions: Vec<emela_lir::Function>) -> emela_lir::Module {
    let core = emela_core::Module::new();
    let mut m = emela_lir::Module::new(core);
    for f in functions {
        m.add(f);
    }
    if let Err(errors) = verify(&m) {
        assert!(errors.is_empty(), "invalid test LIR: {errors:?}");
    }
    m
}

fn symbols(object: &[u8]) -> Vec<String> {
    let file = object::File::parse(object).expect("valid ELF object");
    file.symbols()
        .map(|s| s.name().expect("symbol name").to_owned())
        .collect()
}

#[test]
fn arithmetic_constants_and_prim_ops() {
    let core = emela_core::Module::new();
    let mut b = FnBuilder::new(&core, "arith");
    b.set_ret(TypeId::INT);
    let x = b.param("x", TypeId::INT);
    let y = b.param("y", TypeId::INT);

    // (x + 7) * (y - 2) + (x / 3) + (y % 5)
    let a = b.assign(
        "a",
        TypeId::INT,
        prim(
            PrimOp::Add,
            PrimTy::I32,
            vec![x.into(), Const::Int(7).into()],
        ),
    );
    let c = b.assign(
        "c",
        TypeId::INT,
        prim(
            PrimOp::Sub,
            PrimTy::I32,
            vec![y.into(), Const::Int(2).into()],
        ),
    );
    let d = b.assign(
        "d",
        TypeId::INT,
        prim(PrimOp::Mul, PrimTy::I32, vec![a.into(), c.into()]),
    );
    let e = b.assign(
        "e",
        TypeId::INT,
        prim(
            PrimOp::Div,
            PrimTy::I32,
            vec![x.into(), Const::Int(3).into()],
        ),
    );
    let f = b.assign(
        "f",
        TypeId::INT,
        prim(
            PrimOp::Rem,
            PrimTy::I32,
            vec![y.into(), Const::Int(5).into()],
        ),
    );
    let g = b.assign(
        "g",
        TypeId::INT,
        prim(PrimOp::Add, PrimTy::I32, vec![d.into(), e.into()]),
    );
    let h = b.assign(
        "h",
        TypeId::INT,
        prim(PrimOp::Add, PrimTy::I32, vec![g.into(), f.into()]),
    );
    b.term(Term::Return(Some(h.into())));

    let m = module_with(vec![b.finish()]);
    let out = compile(&m).expect("compile arithmetic");
    assert!(!out.object.is_empty());
    assert_eq!(out.functions, 1);
    assert_eq!(out.stmts, 7);
    assert!(symbols(&out.object).iter().any(|s| s == "arith"));

    let ir = compile_ir(&m).expect("IR dump");
    assert!(ir.contains("iadd"), "{ir}");
    assert!(ir.contains("imul"), "{ir}");
    assert!(ir.contains("sdiv"), "{ir}");
    assert!(ir.contains("srem"), "{ir}");
}

#[test]
fn prim_signed_unsigned_u8_float_and_bool() {
    let core = emela_core::Module::new();
    let mut b = FnBuilder::new(&core, "prim_kinds");
    b.set_ret(TypeId::INT);
    let u = b.param("u", TypeId::UINT);
    let u8 = b.param("u8", TypeId::UINT8);
    let i64v = b.param("i64v", TypeId::INT64);
    let u64v = b.param("u64v", TypeId::UINT64);
    let f = b.param("f", TypeId::FLOAT);

    // Unsigned 32-bit comparison and remainder.
    let c1 = b.assign(
        "c1",
        TypeId::BOOL,
        prim(
            PrimOp::Lt,
            PrimTy::U32,
            vec![u.into(), Const::Int(10).into()],
        ),
    );
    let r1 = b.assign(
        "r1",
        TypeId::UINT,
        prim(
            PrimOp::Rem,
            PrimTy::U32,
            vec![u.into(), Const::Int(7).into()],
        ),
    );
    // U8 addition wraps to the low 8 bits.
    let r2 = b.assign(
        "r2",
        TypeId::UINT8,
        prim(
            PrimOp::Add,
            PrimTy::U8,
            vec![u8.into(), Const::Int(1).into()],
        ),
    );
    let c2 = b.assign(
        "c2",
        TypeId::BOOL,
        prim(
            PrimOp::Ge,
            PrimTy::U8,
            vec![r2.into(), Const::Int(200).into()],
        ),
    );
    // 64-bit signed and unsigned.
    let r3 = b.assign(
        "r3",
        TypeId::INT64,
        prim(
            PrimOp::Div,
            PrimTy::I64,
            vec![i64v.into(), Const::Int64(2).into()],
        ),
    );
    let c3 = b.assign(
        "c3",
        TypeId::BOOL,
        prim(
            PrimOp::Gt,
            PrimTy::U64,
            vec![u64v.into(), Const::Int64(0).into()],
        ),
    );
    // Float arithmetic and comparison.
    let r4 = b.assign(
        "r4",
        TypeId::FLOAT,
        prim(
            PrimOp::Add,
            PrimTy::F64,
            vec![f.into(), Const::Float(1.5).into()],
        ),
    );
    let c4 = b.assign(
        "c4",
        TypeId::BOOL,
        prim(
            PrimOp::Lt,
            PrimTy::F64,
            vec![r4.into(), Const::Float(0.0).into()],
        ),
    );
    // Boolean logical not.
    let n = b.assign(
        "n",
        TypeId::BOOL,
        prim(PrimOp::Not, PrimTy::I32, vec![c1.into()]),
    );
    // Combine the boolean results arithmetically.
    let s1 = b.assign(
        "s1",
        TypeId::INT,
        prim(PrimOp::Add, PrimTy::I32, vec![c2.into(), c3.into()]),
    );
    let s2 = b.assign(
        "s2",
        TypeId::INT,
        prim(PrimOp::Add, PrimTy::I32, vec![s1.into(), c4.into()]),
    );
    let s3 = b.assign(
        "s3",
        TypeId::INT,
        prim(PrimOp::Add, PrimTy::I32, vec![s2.into(), n.into()]),
    );
    let s4 = b.assign(
        "s4",
        TypeId::INT,
        prim(PrimOp::Add, PrimTy::I32, vec![s3.into(), r1.into()]),
    );
    let _ = r3;
    b.term(Term::Return(Some(s4.into())));

    let m = module_with(vec![b.finish()]);
    let ir = compile_ir(&m).expect("IR dump");
    assert!(ir.contains("udiv") || ir.contains("urem"), "{ir}");
    assert!(ir.contains("sdiv"), "{ir}");
    assert!(ir.contains("ult") || ir.contains("uge"), "{ir}");
    assert!(ir.contains("ugt"), "{ir}");
    assert!(ir.contains("fadd"), "{ir}");
    assert!(ir.contains("fcmp"), "{ir}");
    assert!(ir.contains("band"), "{ir}");
    assert!(!compile(&m).expect("compile").object.is_empty());
}

#[test]
fn if_yield_merge_abs() {
    let core = emela_core::Module::new();
    // fn abs(n: Int) -> Int { if n < 0 { -n } else { n } }
    let mut b = FnBuilder::new(&core, "abs");
    b.set_ret(TypeId::INT);
    let n = b.param("n", TypeId::INT);
    let neg = b.assign(
        "neg",
        TypeId::BOOL,
        prim(
            PrimOp::Lt,
            PrimTy::I32,
            vec![n.into(), Const::Int(0).into()],
        ),
    );
    let r = b.var("r", TypeId::INT);
    b.if_(
        Some(r),
        neg,
        |b| {
            let m = b.assign(
                "m",
                TypeId::INT,
                prim(PrimOp::Neg, PrimTy::I32, vec![n.into()]),
            );
            b.term(Term::Yield(Some(m.into())));
        },
        |b| b.term(Term::Yield(Some(n.into()))),
    );
    b.term(Term::Return(Some(r.into())));
    let m = module_with(vec![b.finish()]);
    let out = compile(&m).expect("compile abs");
    assert!(out.object.len() > 32);
    let ir = compile_ir(&m).expect("IR dump");
    assert!(ir.contains("brif"), "{ir}");
}

#[test]
fn loop_recur_and_block_break() {
    let core = emela_core::Module::new();
    // fn sum(n: Int) -> Int {
    //   loop (i = 1, acc = 0) {
    //     if i <= n { recur(i + 1, acc + i) } else { yield acc }
    //   }
    // }
    let mut b = FnBuilder::new(&core, "sum");
    b.set_ret(TypeId::INT);
    let n = b.param("n", TypeId::INT);
    let i = b.var("i", TypeId::INT);
    let acc = b.var("acc", TypeId::INT);
    let result = b.var("result", TypeId::INT);
    b.loop_(
        Some(result),
        vec![(i, Const::Int(1).into()), (acc, Const::Int(0).into())],
        |b| {
            b.block(None, "exit", |b, label| {
                let cond = b.assign(
                    "cond",
                    TypeId::BOOL,
                    prim(PrimOp::Le, PrimTy::I32, vec![i.into(), n.into()]),
                );
                b.if_(
                    None,
                    cond,
                    |b| {
                        let next_i = b.assign(
                            "next_i",
                            TypeId::INT,
                            prim(
                                PrimOp::Add,
                                PrimTy::I32,
                                vec![i.into(), Const::Int(1).into()],
                            ),
                        );
                        let next_acc = b.assign(
                            "next_acc",
                            TypeId::INT,
                            prim(PrimOp::Add, PrimTy::I32, vec![acc.into(), i.into()]),
                        );
                        b.term(Term::Recur(vec![next_i.into(), next_acc.into()]));
                    },
                    |b| b.term(Term::Break { label, value: None }),
                );
            });
            b.term(Term::Yield(Some(acc.into())));
        },
    );
    b.term(Term::Return(Some(result.into())));
    let sum = b.finish();

    // fn early(n: Int) -> Int { block L { if n > 0 { break L 42 } else { yield 0 } } }
    let mut b = FnBuilder::new(&core, "early");
    b.set_ret(TypeId::INT);
    let n = b.param("n", TypeId::INT);
    let r = b.var("r", TypeId::INT);
    let v = b.var("v", TypeId::INT);
    b.block(Some(r), "L", |b, label| {
        let cond = b.assign(
            "cond",
            TypeId::BOOL,
            prim(
                PrimOp::Gt,
                PrimTy::I32,
                vec![n.into(), Const::Int(0).into()],
            ),
        );
        b.if_(
            Some(v),
            cond,
            |b| {
                b.term(Term::Break {
                    label,
                    value: Some(Const::Int(42).into()),
                })
            },
            |b| b.term(Term::Yield(Some(Const::Int(0).into()))),
        );
        b.term(Term::Yield(Some(v.into())));
    });
    b.term(Term::Return(Some(r.into())));
    let early = b.finish();

    let m = module_with(vec![sum, early]);
    let out = compile(&m).expect("compile loops and blocks");
    assert_eq!(out.functions, 2);
    assert!(symbols(&out.object).iter().any(|s| s == "sum"));
    assert!(symbols(&out.object).iter().any(|s| s == "early"));
    let ir = compile_ir(&m).expect("IR dump");
    assert!(ir.contains("jump"), "{ir}");
}

#[test]
fn literal_switch_with_shared_bodies() {
    let core = emela_core::Module::new();
    // fn classify(x: Int) -> Int {
    //   switch x { 0 | 1 => 10, 2 => 20, _ => 30 }
    // }
    let mut b = FnBuilder::new(&core, "classify");
    b.set_ret(TypeId::INT);
    b.set_exported();
    let x = b.param("x", TypeId::INT);
    let r = b.var("r", TypeId::INT);
    let shared0 = b.seq(|b| b.term(Term::Yield(Some(Const::Int(10).into()))));
    let shared1 = b.seq(|b| b.term(Term::Yield(Some(Const::Int(10).into()))));
    let two = b.seq(|b| b.term(Term::Yield(Some(Const::Int(20).into()))));
    let default = b.seq(|b| b.term(Term::Yield(Some(Const::Int(30).into()))));
    b.switch(
        Some(r),
        emela_lir::SwitchOn::Lit(x),
        vec![
            (emela_lir::CaseKey::Lit(Const::Int(0)), shared0),
            (emela_lir::CaseKey::Lit(Const::Int(1)), shared1),
            (emela_lir::CaseKey::Lit(Const::Int(2)), two),
        ],
        Some(default),
    );
    b.term(Term::Return(Some(r.into())));
    let m = module_with(vec![b.finish()]);
    let out = compile(&m).expect("compile switch");
    assert!(symbols(&out.object).iter().any(|s| s == "classify"));
    let status = run_with_c(
        &out.object,
        "extern int classify(int x);\nint main(void) { return classify(1) + classify(2) + classify(9); }\n",
    );
    // 10 + 20 + 30 = 60
    assert_eq!(status.code(), Some(60));
}

#[test]
fn direct_call_and_external_import() {
    let core = emela_core::Module::new();
    let mut double = FnBuilder::new(&core, "double");
    double.set_ret(TypeId::INT);
    let x = double.param("x", TypeId::INT);
    let two = double.assign(
        "two",
        TypeId::INT,
        prim(PrimOp::Add, PrimTy::I32, vec![x.into(), x.into()]),
    );
    double.term(Term::Return(Some(two.into())));
    let double_fn = double.finish();

    let mut caller = FnBuilder::new(&core, "quad");
    caller.set_ret(TypeId::INT);
    let x = caller.param("x", TypeId::INT);
    let d1 = caller.assign(
        "d1",
        TypeId::INT,
        Value::Call {
            callee: emela_lir::Callee::Direct(emela_lir::FnId::from_raw(0.into())),
            args: vec![x.into()],
            suspends: false,
            on_fail: None,
        },
    );
    let d2 = caller.assign(
        "d2",
        TypeId::INT,
        Value::Call {
            callee: emela_lir::Callee::Direct(emela_lir::FnId::from_raw(0.into())),
            args: vec![d1.into()],
            suspends: false,
            on_fail: None,
        },
    );
    caller.term(Term::Return(Some(d2.into())));
    let caller_fn = caller.finish();

    // An external declaration becomes an Import symbol with no code emitted.
    let mut ext = FnBuilder::new(&core, "host_log");
    let _p = ext.param("p", TypeId::INT);
    let ext_fn = ext.finish_external(emela_core::External {
        bindings: vec![emela_core::ExternalBinding {
            target: "native".to_owned(),
            host: emela_core::HostRef::Global("puts".to_owned()),
        }],
    });

    let m = module_with(vec![double_fn, caller_fn, ext_fn]);
    let out = compile(&m).expect("compile calls");
    assert_eq!(out.functions, 2);
    let syms = symbols(&out.object);
    assert!(syms.iter().any(|s| s == "quad"));
    assert!(syms.iter().any(|s| s == "puts"));
    assert!(!syms.iter().any(|s| s == "host_log"));
}

#[test]
fn unsupported_constructs_are_rejected() {
    // A string constant is unsupported.
    let core = emela_core::Module::new();
    let mut b = FnBuilder::new(&core, "str_fn");
    b.set_ret(TypeId::INT);
    b.let_(None, Value::Const(Const::String("hello".to_owned())));
    b.term(Term::Return(Some(Const::Int(1).into())));
    let m = module_with(vec![b.finish()]);
    match compile(&m) {
        Err(Error::Unsupported { feature, .. }) => assert!(feature.contains("string")),
        other => panic!("expected Unsupported, got {other:?}"),
    }

    // Runtime operations need the heap runtime.
    let mut b = FnBuilder::new(&core, "runtime_fn");
    let s = b.param("s", TypeId::STRING);
    b.let_(
        None,
        Value::Runtime {
            op: emela_lir::RuntimeOp::DebugPrint,
            args: vec![s.into()],
        },
    );
    b.term(Term::Return(None));
    let m = module_with(vec![b.finish()]);
    match compile(&m) {
        Err(Error::Unsupported { feature, .. }) => assert!(feature.contains("Runtime")),
        other => panic!("expected Unsupported, got {other:?}"),
    }

    // Term::Fail is unsupported.
    let mut b = FnBuilder::new(&core, "fail_fn");
    b.set_fails();
    let err = b.param("err", TypeId::STRING);
    b.term(Term::Fail(err.into()));
    let m = module_with(vec![b.finish()]);
    assert!(matches!(compile(&m), Err(Error::Unsupported { .. })));

    // Suspending functions are unsupported.
    let mut b = FnBuilder::new(&core, "susp_fn");
    b.set_suspends();
    b.term(Term::Return(None));
    let m = module_with(vec![b.finish()]);
    assert!(matches!(compile(&m), Err(Error::Unsupported { .. })));

    // Cleanup protect is unsupported.
    let mut b = FnBuilder::new(&core, "protect_fn");
    b.protect(
        None,
        |b| b.term(Term::Yield(None)),
        |b| b.term(Term::Yield(None)),
    );
    b.term(Term::Return(None));
    let m = module_with(vec![b.finish()]);
    match compile(&m) {
        Err(Error::Unsupported { feature, .. }) => assert!(feature.contains("Protect")),
        other => panic!("expected Unsupported, got {other:?}"),
    }

    // Division-by-zero semantics (Emela defect vs Cranelift trap) is a known prototype limitation,
    // so no test here asserts on it.
}

#[test]
fn opt_levels_are_accepted() {
    let core = emela_core::Module::new();
    let mut b = FnBuilder::new(&core, "id");
    b.set_ret(TypeId::INT);
    let x = b.param("x", TypeId::INT);
    b.term(Term::Return(Some(x.into())));
    let m = module_with(vec![b.finish()]);
    for opt in [OptLevel::None, OptLevel::Speed, OptLevel::Size] {
        let out = compile_with_opt(&m, opt).expect("compile at opt level");
        assert!(!out.object.is_empty());
    }
}

/// Write the emitted object, link a C `main` against it with `cc`, run the binary and return
/// its exit status.
fn run_with_c(object: &[u8], main_c: &str) -> std::process::ExitStatus {
    let dir = tempfile::tempdir().expect("temp dir");
    let obj_path = dir.path().join("emela.o");
    let c_path = dir.path().join("main.c");
    let exe_path = dir.path().join("app");
    std::fs::write(&obj_path, object).expect("write object");
    std::fs::write(&c_path, main_c).expect("write C source");
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_owned());
    let link = std::process::Command::new(&cc)
        .arg(&c_path)
        .arg(&obj_path)
        .arg("-o")
        .arg(&exe_path)
        .output()
        .expect("run cc");
    assert!(
        link.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&link.stderr)
    );
    std::process::Command::new(&exe_path)
        .output()
        .expect("run linked executable")
        .status
}

#[test]
fn end_to_end_native_add() {
    let core = emela_core::Module::new();
    let mut b = FnBuilder::new(&core, "add");
    b.set_ret(TypeId::INT);
    b.set_exported();
    let x = b.param("x", TypeId::INT);
    let y = b.param("y", TypeId::INT);
    let s = b.assign(
        "s",
        TypeId::INT,
        prim(PrimOp::Add, PrimTy::I32, vec![x.into(), y.into()]),
    );
    b.term(Term::Return(Some(s.into())));
    let m = module_with(vec![b.finish()]);
    let out = compile(&m).expect("compile add");
    assert!(symbols(&out.object).iter().any(|s| s == "add"));

    let status = run_with_c(
        &out.object,
        "extern int add(int x, int y);\nint main(void) { return add(17, 25); }\n",
    );
    assert_eq!(status.code(), Some(42));
}

#[test]
fn end_to_end_native_f64_i64_and_ref_abi() {
    let core = emela_core::Module::new();

    // f64 scale(f64 x, f64 y) = x * y + 1.5
    let mut b = FnBuilder::new(&core, "scale");
    b.set_ret(TypeId::FLOAT);
    b.set_exported();
    let x = b.param("x", TypeId::FLOAT);
    let y = b.param("y", TypeId::FLOAT);
    let p = b.assign(
        "p",
        TypeId::FLOAT,
        prim(PrimOp::Mul, PrimTy::F64, vec![x.into(), y.into()]),
    );
    let r = b.assign(
        "r",
        TypeId::FLOAT,
        prim(
            PrimOp::Add,
            PrimTy::F64,
            vec![p.into(), Const::Float(1.5).into()],
        ),
    );
    b.term(Term::Return(Some(r.into())));
    let scale_fn = b.finish();

    // i64 mix(i64 a, i64 b) = a / b + a % b
    let mut b = FnBuilder::new(&core, "mix");
    b.set_ret(TypeId::INT64);
    b.set_exported();
    let a = b.param("a", TypeId::INT64);
    let m = b.param("m", TypeId::INT64);
    let q = b.assign(
        "q",
        TypeId::INT64,
        prim(PrimOp::Div, PrimTy::I64, vec![a.into(), m.into()]),
    );
    let rem = b.assign(
        "rem",
        TypeId::INT64,
        prim(PrimOp::Rem, PrimTy::I64, vec![a.into(), m.into()]),
    );
    let sum = b.assign(
        "sum",
        TypeId::INT64,
        prim(PrimOp::Add, PrimTy::I64, vec![q.into(), rem.into()]),
    );
    b.term(Term::Return(Some(sum.into())));
    let mix_fn = b.finish();

    // ref identity(ref p) = p (a Ref is a raw 64-bit pointer in this prototype)
    let mut b = FnBuilder::new(&core, "id_ref");
    b.set_ret(TypeId::STRING);
    b.set_exported();
    let p = b.param("p", TypeId::STRING);
    b.term(Term::Return(Some(p.into())));
    let id_ref_fn = b.finish();

    let m = module_with(vec![scale_fn, mix_fn, id_ref_fn]);
    let out = compile(&m).expect("compile ABI functions");
    let status = run_with_c(
        &out.object,
        "extern double scale(double x, double y);\n\
         extern long long mix(long long a, long long b);\n\
         extern void *id_ref(void *p);\n\
         int main(void) { int v = 7; \
           if ((int)scale(2.0, 3.0) != 7) return 1; \
           if (mix(20, 6) != 5) return 2; \
           if (id_ref(&v) != &v) return 3; \
           return 0; }\n",
    );
    assert!(status.success());
}

#[test]
fn end_to_end_native_loop_if_and_call() {
    let core = emela_core::Module::new();
    // double(n) = n + n
    let mut b = FnBuilder::new(&core, "double");
    b.set_ret(TypeId::INT);
    let x = b.param("x", TypeId::INT);
    let r = b.assign(
        "r",
        TypeId::INT,
        prim(PrimOp::Add, PrimTy::I32, vec![x.into(), x.into()]),
    );
    b.term(Term::Return(Some(r.into())));
    let double_fn = b.finish();

    // sum(n) = loop i=1..n accumulating double(i); exported
    let mut b = FnBuilder::new(&core, "sum_double");
    b.set_ret(TypeId::INT);
    b.set_exported();
    let n = b.param("n", TypeId::INT);
    let i = b.var("i", TypeId::INT);
    let acc = b.var("acc", TypeId::INT);
    let res = b.var("res", TypeId::INT);
    b.loop_(
        Some(res),
        vec![(i, Const::Int(1).into()), (acc, Const::Int(0).into())],
        |b| {
            b.block(None, "exit", |b, label| {
                let cond = b.assign(
                    "cond",
                    TypeId::BOOL,
                    prim(PrimOp::Le, PrimTy::I32, vec![i.into(), n.into()]),
                );
                b.if_(
                    None,
                    cond,
                    |b| {
                        let d = b.assign(
                            "d",
                            TypeId::INT,
                            Value::Call {
                                callee: emela_lir::Callee::Direct(emela_lir::FnId::from_raw(
                                    0.into(),
                                )),
                                args: vec![i.into()],
                                suspends: false,
                                on_fail: None,
                            },
                        );
                        let ni = b.assign(
                            "ni",
                            TypeId::INT,
                            prim(
                                PrimOp::Add,
                                PrimTy::I32,
                                vec![i.into(), Const::Int(1).into()],
                            ),
                        );
                        let na = b.assign(
                            "na",
                            TypeId::INT,
                            prim(PrimOp::Add, PrimTy::I32, vec![acc.into(), d.into()]),
                        );
                        b.term(Term::Recur(vec![ni.into(), na.into()]));
                    },
                    |b| b.term(Term::Break { label, value: None }),
                );
            });
            b.term(Term::Yield(Some(acc.into())));
        },
    );
    b.term(Term::Return(Some(res.into())));
    let sum_fn = b.finish();

    let m = module_with(vec![double_fn, sum_fn]);
    let out = compile(&m).expect("compile sum_double");
    // sum_{i=1..5} 2*i = 30
    let status = run_with_c(
        &out.object,
        "extern int sum_double(int n);\nint main(void) { return sum_double(5); }\n",
    );
    assert_eq!(status.code(), Some(30));
}
