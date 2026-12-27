//! Compares the LLVM and Cranelift LIR prototype backends on the same synthetic LIR module,
//! against an equivalent C translation unit compiled by the host C compiler.
//!
//! Run with `cargo run -p emela-backend-bench --release` and paste the Markdown output into
//! `docs/backend-evaluation.md`. All timings are host-dependent; record the machine and versions.

use std::process::Command;
use std::time::{Duration, Instant};

use emela_core::TypeId;
use emela_lir::{Const, FnBuilder, Module, PrimOp, PrimTy, Term, Value, verify};

const HELPERS: usize = 64;
const HOT_N: i32 = 40_000;
const HOT_REPEATS: usize = 2000;
const ITERATIONS: usize = 5;

fn build_module(helpers: usize) -> Module {
    let mut lir = Module::new(emela_core::Module::new());
    for k in 0..helpers {
        let name = format!("h{k}");
        let mut b = FnBuilder::new(&lir.core, &name);
        b.set_ret(TypeId::INT);
        let x = b.param("x", TypeId::INT);
        let limit = Const::Int((k % 13 + 1) as i32);
        let cond = b.assign(
            "small",
            TypeId::BOOL,
            Value::Prim {
                op: PrimOp::Lt,
                ty: PrimTy::I32,
                args: vec![x.into(), limit.clone().into()],
            },
        );
        let dst = b.var("r", TypeId::INT);
        b.if_(
            Some(dst),
            cond,
            |b| {
                let sum = b.assign(
                    "s",
                    TypeId::INT,
                    Value::Prim {
                        op: PrimOp::Add,
                        ty: PrimTy::I32,
                        args: vec![x.into(), Const::Int(1).into()],
                    },
                );
                let prod = b.assign(
                    "p",
                    TypeId::INT,
                    Value::Prim {
                        op: PrimOp::Mul,
                        ty: PrimTy::I32,
                        args: vec![x.into(), sum.into()],
                    },
                );
                b.term(Term::Yield(Some(prod.into())));
            },
            |b| {
                let diff = b.assign(
                    "d",
                    TypeId::INT,
                    Value::Prim {
                        op: PrimOp::Sub,
                        ty: PrimTy::I32,
                        args: vec![x.into(), limit.clone().into()],
                    },
                );
                b.term(Term::Yield(Some(diff.into())));
            },
        );
        b.term(Term::Return(Some(dst.into())));
        lir.add(b.finish());
    }
    let helper_id = lir.functions.iter().next().unwrap().0;

    // exported fn hot(n: Int) -> Int: sum_{i=0}^{n-1} h0(i)
    {
        let mut b = FnBuilder::new(&lir.core, "hot");
        b.set_exported().set_ret(TypeId::INT);
        let n = b.param("n", TypeId::INT);
        let i = b.var("i", TypeId::INT);
        let acc = b.var("acc", TypeId::INT);
        let res = b.var("res", TypeId::INT);
        b.loop_(
            Some(res),
            vec![(i, Const::Int(0).into()), (acc, Const::Int(0).into())],
            |b| {
                let done = b.assign(
                    "done",
                    TypeId::BOOL,
                    Value::Prim {
                        op: PrimOp::Ge,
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
                        let h = b.assign(
                            "h",
                            TypeId::INT,
                            Value::Call {
                                callee: emela_lir::Callee::Direct(helper_id),
                                args: vec![i.into()],
                                suspends: false,
                                on_fail: None,
                            },
                        );
                        let next_acc = b.assign(
                            "next_acc",
                            TypeId::INT,
                            Value::Prim {
                                op: PrimOp::Add,
                                ty: PrimTy::I32,
                                args: vec![acc.into(), h.into()],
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
    verify(&lir).expect("synthetic LIR module must verify");
    lir
}

fn equivalent_c(helpers: usize) -> String {
    let mut c = String::from("#include <stdint.h>\n#include <stdio.h>\n");
    for k in 0..helpers {
        let limit = k % 13 + 1;
        c.push_str(&format!(
            "static int32_t h{k}(int32_t x) {{ return x < {limit} ? x * (x + 1) : x - {limit}; }}\n"
        ));
    }
    c.push_str(
        "int32_t hot(int32_t n) {\n  int32_t acc = 0;\n  for (int32_t i = 0; i < n; i++) acc += h0(i);\n  return acc;\n}\n",
    );
    c
}

fn median(mut xs: Vec<Duration>) -> Duration {
    xs.sort();
    xs[xs.len() / 2]
}

fn time<F: FnMut() -> T, T: Clone>(n: usize, mut f: F) -> (Duration, T) {
    let mut samples = Vec::with_capacity(n);
    let mut last = None;
    for _ in 0..n {
        let start = Instant::now();
        last = Some(std::hint::black_box(f()));
        samples.push(start.elapsed());
    }
    (median(samples), last.unwrap())
}

fn driver_c() -> String {
    format!(
        "#include <stdint.h>\n#include <stdio.h>\nextern int32_t hot(int32_t);\n\
         int main(void) {{\n  volatile int32_t sink = 0;\n  \
         for (int r = 0; r < {HOT_REPEATS}; r++) sink += hot({HOT_N});\n  \
         printf(\"%d\\n\", hot({HOT_N}));\n  return 0;\n}}\n"
    )
}

fn link_and_run(
    dir: &std::path::Path,
    object: Option<&[u8]>,
    c_source: &str,
    label: &str,
) -> (u32, Duration) {
    let driver_path = dir.join(format!("{label}_driver.c"));
    std::fs::write(&driver_path, driver_c()).unwrap();
    let exe = dir.join(format!("{label}.bin"));
    std::fs::write(&driver_path, driver_c()).unwrap();
    let mut cmd = Command::new("cc");
    cmd.arg("-O2").arg(&driver_path);
    if let Some(bytes) = object {
        let obj = dir.join(format!("{label}.o"));
        std::fs::write(&obj, bytes).unwrap();
        cmd.arg(&obj);
    } else {
        let c_path = dir.join(format!("{label}.c"));
        std::fs::write(&c_path, c_source).unwrap();
        cmd.arg(&c_path);
    }
    let out = cmd.arg("-o").arg(&exe).output().unwrap();
    assert!(
        out.status.success(),
        "cc failed for {label}: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    let mut samples = Vec::with_capacity(ITERATIONS);
    let mut result = 0;
    for _ in 0..ITERATIONS {
        let start = Instant::now();
        let run = Command::new(&exe).output().unwrap();
        samples.push(start.elapsed());
        assert!(run.status.success(), "run failed for {label}");
        result = String::from_utf8_lossy(&run.stdout).trim().parse().unwrap();
    }
    (result, median(samples))
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1000.0
}

fn main() {
    let lir = build_module(HELPERS);
    let c_source = equivalent_c(HELPERS);
    let dir = tempfile::tempdir().unwrap();
    let c_path = dir.path().join("equiv.c");
    std::fs::write(&c_path, &c_source).unwrap();

    println!("# Backend prototype comparison (synthetic LIR)\n");
    println!(
        "- LIR functions: {}, statements: {}",
        lir.functions.len(),
        lir.functions
            .iter()
            .map(|(_, f)| f.stmts.len())
            .sum::<usize>()
    );
    println!(
        "- Workload: `hot(40000)` = sum of `h0(i)` for `0..40000`, called {HOT_REPEATS} times in the timing driver; median of {ITERATIONS} process runs."
    );
    println!(
        "- Lowering/object times: median of {ITERATIONS} compilations of the full {HELPERS}-helper module.\n"
    );
    println!(
        "| Backend | Lowering only (ms) | Full compile + object (ms) | Object size (B) | Workload result | Execution (ms) |"
    );
    println!("|---|---:|---:|---:|---:|---:|");

    let mut rows: Vec<(String, f64, f64, usize, u32, f64)> = Vec::new();

    let (llvm_ir, _) = time(ITERATIONS, || emela_codegen_llvm::compile_ir(&lir).unwrap());
    for (label, opt, tag) in [
        (
            "LLVM (O0, inkwell 23)",
            emela_codegen_llvm::OptLevel::None,
            "llvm_o0",
        ),
        (
            "LLVM (O2, inkwell 23)",
            emela_codegen_llvm::OptLevel::Default,
            "llvm_o2",
        ),
    ] {
        let (compile, object) = time(ITERATIONS, || {
            emela_codegen_llvm::compile_with_opt(&lir, opt).unwrap()
        });
        let (res, exec) = link_and_run(dir.path(), Some(&object.object), &c_source, tag);
        rows.push((
            label.into(),
            ms(llvm_ir),
            ms(compile),
            object.object.len(),
            res,
            ms(exec),
        ));
    }

    let (cr_ir, _) = time(ITERATIONS, || {
        emela_codegen_cranelift::compile_ir(&lir).unwrap()
    });
    for (label, opt, tag) in [
        (
            "Cranelift (none)",
            emela_codegen_cranelift::OptLevel::None,
            "cr_none",
        ),
        (
            "Cranelift (speed)",
            emela_codegen_cranelift::OptLevel::Speed,
            "cr_speed",
        ),
    ] {
        let (compile, object) = time(ITERATIONS, || {
            emela_codegen_cranelift::compile_with_opt(&lir, opt).unwrap()
        });
        let (res, exec) = link_and_run(dir.path(), Some(&object.object), &c_source, tag);
        rows.push((
            label.into(),
            ms(cr_ir),
            ms(compile),
            object.object.len(),
            res,
            ms(exec),
        ));
    }

    for (label, flag) in [
        ("C baseline (cc -O0)", "-O0"),
        ("C baseline (cc -O2)", "-O2"),
    ] {
        let (compile_c, ()) = time(ITERATIONS, || {
            let out = Command::new("cc")
                .arg(flag)
                .arg("-c")
                .arg(&c_path)
                .arg("-o")
                .arg(dir.path().join("equiv.o"))
                .output()
                .unwrap();
            assert!(out.status.success());
        });
        let (res, exec) = link_and_run(
            dir.path(),
            None,
            &c_source,
            &format!("c{}", flag.trim_start_matches('-')),
        );
        rows.push((label.into(), 0.0, ms(compile_c), 0, res, ms(exec)));
    }

    let first = rows[0].4;
    assert!(
        rows.iter().all(|r| r.4 == first),
        "all backends must agree on the result"
    );
    for (name, ir, full, obj, res, exec) in rows {
        let lower_cell = if ir == 0.0 {
            "-".to_string()
        } else {
            format!("{ir:.2}")
        };
        let obj_cell = if obj == 0 {
            "-".to_string()
        } else {
            obj.to_string()
        };
        println!("| {name} | {lower_cell} | {full:.2} | {obj_cell} | {res} | {exec:.2} |");
    }
}
