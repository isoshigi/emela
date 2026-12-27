//! End-to-end native test: emit an ELF object with LLVM's TargetMachine, link it with `cc`
//! against a small C `main`, and execute the resulting binary.

use std::process::Command;

use emela_codegen_llvm::compile;
use emela_core::{External, ExternalBinding, HostRef, TypeId};
use emela_lir::{Const, FnBuilder, Module, PrimOp, PrimTy, Term, Value, verify};

fn build_module() -> Module {
    let mut lir = Module::new(emela_core::Module::new());

    // exported fn add(x: Int, y: Int) -> Int = x + y
    {
        let mut b = FnBuilder::new(&lir.core, "add");
        b.set_exported().set_ret(TypeId::INT);
        let x = b.param("x", TypeId::INT);
        let y = b.param("y", TypeId::INT);
        let s = b.assign(
            "s",
            TypeId::INT,
            Value::Prim {
                op: PrimOp::Add,
                ty: PrimTy::I32,
                args: vec![x.into(), y.into()],
            },
        );
        b.term(Term::Return(Some(s.into())));
        lir.add(b.finish());
    }

    // exported fn abs_i32(n: Int) -> Int = if n < 0 then -n else n
    {
        let mut b = FnBuilder::new(&lir.core, "abs_i32");
        b.set_exported().set_ret(TypeId::INT);
        let n = b.param("n", TypeId::INT);
        let cond = b.assign(
            "cond",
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
    }

    // exported fn sum_to(n: Int) -> Int: loop with recur
    {
        let mut b = FnBuilder::new(&lir.core, "sum_to");
        b.set_exported().set_ret(TypeId::INT);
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
    }

    // external fn host_double(a: Int) -> Int  (implemented in main.c)
    let ext_id = {
        let mut b = FnBuilder::new(&lir.core, "host_double");
        b.set_ret(TypeId::INT);
        b.param("a", TypeId::INT);
        lir.add(b.finish_external(External {
            bindings: vec![ExternalBinding {
                target: "c".into(),
                host: HostRef::Global("host_double".into()),
            }],
        }))
    };

    // internal fn twice(x) = host_double(x); exported fn quad(y) = twice(twice(y))
    let twice_id = {
        let mut b = FnBuilder::new(&lir.core, "twice");
        b.set_ret(TypeId::INT);
        let x = b.param("x", TypeId::INT);
        let d = b.assign(
            "d",
            TypeId::INT,
            Value::Call {
                callee: emela_lir::Callee::Direct(ext_id),
                args: vec![x.into()],
                suspends: false,
                on_fail: None,
            },
        );
        b.term(Term::Return(Some(d.into())));
        lir.add(b.finish())
    };
    {
        let mut b = FnBuilder::new(&lir.core, "quad");
        b.set_exported().set_ret(TypeId::INT);
        let y = b.param("y", TypeId::INT);
        let t1 = b.assign(
            "t1",
            TypeId::INT,
            Value::Call {
                callee: emela_lir::Callee::Direct(twice_id),
                args: vec![y.into()],
                suspends: false,
                on_fail: None,
            },
        );
        let t2 = b.assign(
            "t2",
            TypeId::INT,
            Value::Call {
                callee: emela_lir::Callee::Direct(twice_id),
                args: vec![t1.into()],
                suspends: false,
                on_fail: None,
            },
        );
        b.term(Term::Return(Some(t2.into())));
        lir.add(b.finish());
    }

    // exported fn scale_f64(x: Float) -> Float = x * 2.5 + 1.0
    {
        let mut b = FnBuilder::new(&lir.core, "scale_f64");
        b.set_exported().set_ret(TypeId::FLOAT);
        let x = b.param("x", TypeId::FLOAT);
        let p = b.assign(
            "p",
            TypeId::FLOAT,
            Value::Prim {
                op: PrimOp::Mul,
                ty: PrimTy::F64,
                args: vec![x.into(), Const::Float(2.5).into()],
            },
        );
        let r = b.assign(
            "r",
            TypeId::FLOAT,
            Value::Prim {
                op: PrimOp::Add,
                ty: PrimTy::F64,
                args: vec![p.into(), Const::Float(1.0).into()],
            },
        );
        b.term(Term::Return(Some(r.into())));
        lir.add(b.finish());
    }

    // exported fn div_i64(a: Int64, b: Int64) -> Int64 = a / b
    {
        let mut b = FnBuilder::new(&lir.core, "div_i64");
        b.set_exported().set_ret(TypeId::INT64);
        let a = b.param("a", TypeId::INT64);
        let d = b.param("d", TypeId::INT64);
        let q = b.assign(
            "q",
            TypeId::INT64,
            Value::Prim {
                op: PrimOp::Div,
                ty: PrimTy::I64,
                args: vec![a.into(), d.into()],
            },
        );
        b.term(Term::Return(Some(q.into())));
        lir.add(b.finish());
    }

    lir
}

const MAIN_C: &str = r#"
#include <stdint.h>
#include <stdio.h>

int32_t add(int32_t, int32_t);
int32_t abs_i32(int32_t);
int32_t sum_to(int32_t);
int32_t quad(int32_t);
double scale_f64(double);
int64_t div_i64(int64_t, int64_t);

int32_t host_double(int32_t a) { return a * 2; }

int main(void) {
    if (add(20, 22) != 42) return 1;
    if (abs_i32(-17) != 17 || abs_i32(9) != 9) return 2;
    if (sum_to(10) != 55) return 3;
    if (quad(3) != 12) return 4;           /* twice(twice(3)) = 12 */
    if (scale_f64(2.0) != 6.0) return 5;
    if (div_i64(-100, 7) != -14) return 6; /* signed sdiv */
    puts("all ok");
    return 0;
}
"#;

#[test]
fn native_object_links_and_runs() {
    let lir = build_module();
    verify(&lir).unwrap();
    let out = compile(&lir).unwrap();
    assert!(out.object.starts_with(b"\x7fELF"));
    assert_eq!(out.functions, 7); // 6 exported + internal `twice`
    assert!(out.stmts > 0);

    let dir = tempfile::tempdir().unwrap();
    let obj_path = dir.path().join("emela.o");
    let c_path = dir.path().join("main.c");
    let exe_path = dir.path().join("prog");
    std::fs::write(&obj_path, &out.object).unwrap();
    std::fs::write(&c_path, MAIN_C).unwrap();

    let result = Command::new("cc")
        .arg(&c_path)
        .arg(&obj_path)
        .arg("-o")
        .arg(&exe_path)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "cc failed: {}",
        String::from_utf8_lossy(&result.stderr)
    );

    let run = Command::new(&exe_path).output().unwrap();
    assert!(
        run.status.success(),
        "program exited with {:?}: {}",
        run.status.code(),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "all ok");
}
