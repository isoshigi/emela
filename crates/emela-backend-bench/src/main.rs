//! Compares the LLVM and Cranelift NIR backends on the same NIR module.
//!
//! Both modes measure the real shared pipeline: LIR → NIR (`emela-nir::lower`) → ELF object
//! (each backend and optimisation level) → link with the fixed runtime → execution with
//! `EMELA_LEAK_CHECK=1`.
//!
//! - `cargo run -p emela-backend-bench --release`: synthetic LIR module (all backends plus a C
//!   baseline).
//! - `cargo run -p emela-backend-bench --release -- real`: real Emela programs at every LLVM and
//!   Cranelift optimisation level; `BENCH_PROGRAMS` selects corpus names or `.emel` paths.
//!
//! Paste the Markdown output into `docs/backend-evaluation.md`. All timings are host-dependent;
//! record the machine, versions and load.

use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use emela_core::TypeId;
use emela_lir::{Const, FnBuilder, Module, PrimOp, PrimTy, Stage, Term, Value};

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
                        let one = Const::Int(1);
                        let next_i = b.assign(
                            "next_i",
                            TypeId::INT,
                            Value::Prim {
                                op: PrimOp::Add,
                                ty: PrimTy::I32,
                                args: vec![i.into(), one.into()],
                            },
                        );
                        b.term(Term::Recur(vec![next_i.into(), next_acc.into()]));
                    },
                );
                b.term(Term::Return(Some(exit.into())));
            },
        );
        b.term(Term::Return(Some(res.into())));
        lir.add(b.finish());
    }
    lir.stage = Stage::RefCounted;
    lir
}

fn equivalent_c(helpers: usize) -> String {
    let mut s = String::new();
    s.push_str("#include <stdint.h>\n#include <stdio.h>\nconst void *const em_sched = 0;\n");
    for k in 0..helpers {
        let limit = k % 13 + 1;
        s.push_str(&format!(
            "static int32_t h{k}(int32_t x) {{ return x < {limit} ? x * (x + 1) : x - {limit}; }}\n"
        ));
    }
    s.push_str("int32_t hot(int32_t n) {\n  int32_t acc = 0;\n  for (int32_t i = 0; i < n; i++) acc += h0(i);\n  return acc;\n}\n");
    s
}

fn driver_c() -> String {
    format!(
        "#include <stdint.h>\n#include <stdio.h>\nextern int32_t hot(int32_t);\n\
         int main(void) {{\n  volatile int32_t sink = 0;\n  \
         for (int r = 0; r < {HOT_REPEATS}; r++) sink += hot({HOT_N});\n  \
         printf(\"%d\\n\", hot({HOT_N}));\n  return 0;\n}}\n"
    )
}

fn time<T>(n: usize, f: impl Fn() -> T) -> (Duration, T) {
    let mut best = Duration::MAX;
    let mut result = None;
    for _ in 0..n {
        let start = Instant::now();
        let r = f();
        let d = start.elapsed();
        if d < best {
            best = d;
        }
        result = Some(r);
    }
    (best, result.unwrap())
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1000.0
}

fn link_and_run(
    dir: &Path,
    object: Option<&Path>,
    runtime_obj: &Path,
    label: &str,
) -> (u32, Duration, Duration) {
    let driver = dir.join(format!("{label}_driver.c"));
    std::fs::write(&driver, driver_c()).unwrap();
    let exe = dir.join(format!("{label}.bin"));
    let link_start = Instant::now();
    let mut cmd = Command::new("cc");
    cmd.arg("-O2").arg("-lm").arg(&driver);
    if let Some(obj) = object {
        cmd.arg(obj).arg(runtime_obj);
    }
    let out = cmd.arg("-o").arg(&exe).output().unwrap();
    assert!(
        out.status.success(),
        "cc failed for {label}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let link_time = link_start.elapsed();

    let mut samples = Vec::with_capacity(ITERATIONS);
    let mut result = 0;
    for _ in 0..ITERATIONS {
        let start = Instant::now();
        let run = Command::new(&exe).output().unwrap();
        samples.push(start.elapsed());
        assert!(run.status.success(), "run failed for {label}");
        result = String::from_utf8_lossy(&run.stdout)
            .trim()
            .parse()
            .unwrap_or_else(|e| {
                panic!(
                    "bad output for {label}: {:?} stderr={:?} ({e})",
                    String::from_utf8_lossy(&run.stdout),
                    String::from_utf8_lossy(&run.stderr)
                )
            });
    }
    samples.sort();
    (result, link_time, samples[samples.len() / 2])
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("real") {
        real_programs();
        return;
    }
    let lir = build_module(HELPERS);
    let c_source = equivalent_c(HELPERS);
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("emela_runtime.c"),
        emela_codegen_native::RUNTIME_C,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("emela_runtime.h"),
        emela_codegen_native::RUNTIME_H,
    )
    .unwrap();
    std::fs::write(dir.path().join("emela.h"), emela_codegen_native::EMELA_H).unwrap();
    std::fs::write(
        dir.path().join("emela_native_rt.c"),
        emela_codegen_native::SHIM_C,
    )
    .unwrap();
    // Compile the fixed runtime and shim once, so the Link column measures linking only.
    let runtime_obj = dir.path().join("libemela_rt.a");
    let compile_obj = |src: &str, out: &Path| {
        let r = Command::new("cc")
            .arg("-std=c11")
            .arg("-fno-strict-aliasing")
            .arg("-pthread")
            .arg("-O2")
            .arg("-I")
            .arg(dir.path())
            .arg("-c")
            .arg(dir.path().join(src))
            .arg("-o")
            .arg(out)
            .output()
            .unwrap();
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    };
    let rt_obj = dir.path().join("runtime.o");
    compile_obj("emela_runtime.c", &rt_obj);
    let shim_obj = dir.path().join("shim.o");
    compile_obj("emela_native_rt.c", &shim_obj);
    let ar = Command::new("ar")
        .arg("crs")
        .arg(&runtime_obj)
        .arg(&rt_obj)
        .arg(&shim_obj)
        .output()
        .unwrap();
    assert!(ar.status.success());

    let hot_id = lir
        .functions
        .iter()
        .find(|(_, f)| f.name == "hot")
        .unwrap()
        .0;
    let (lower_time, nir) = time(ITERATIONS, || {
        let out = emela_nir::lower(
            &lir,
            &emela_nir::Run::Main(None, vec![(hot_id, vec!["hot".into()])]),
            &[],
        )
        .unwrap();
        let mut nir = out.nir;
        // The benchmark supplies its own timing `main`.
        nir.functions.retain(|f| f.name != "main");
        emela_nir::verify(&nir).unwrap();
        nir
    });

    let c_path = dir.path().join("equiv.c");
    std::fs::write(&c_path, &c_source).unwrap();
    let (c_compile, c_path) = {
        let t = Instant::now();
        let out = Command::new("cc")
            .arg("-O2")
            .arg("-c")
            .arg(&c_path)
            .arg("-o")
            .arg(dir.path().join("equiv.o"))
            .output()
            .unwrap();
        assert!(out.status.success());
        (t.elapsed(), dir.path().join("equiv.o"))
    };

    println!("# NIR backend comparison (synthetic LIR)\n");
    println!(
        "- LIR functions: {}, statements: {}",
        lir.functions.len(),
        lir.functions
            .iter()
            .map(|(_, f)| f.stmts.len())
            .sum::<usize>()
    );
    println!(
        "- NIR functions: {}, data objects: {}",
        nir.functions.len(),
        nir.data.len()
    );
    println!(
        "- Workload: `hot({HOT_N})` called {HOT_REPEATS} times; median of {ITERATIONS} process runs. Times are the best of {ITERATIONS} compilations.\n"
    );
    println!(
        "| Backend | LIR→NIR (ms) | NIR→object (ms) | Link (ms) | Object (B) | Result | Execution (ms) |"
    );
    println!("|---|---:|---:|---:|---:|---:|---:|");

    let mut rows: Vec<(String, f64, f64, f64, usize, u32, f64)> = Vec::new();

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
        let (t, bytes) = time(ITERATIONS, || {
            emela_codegen_llvm::emit(&nir, &emela_codegen_llvm::EmitOptions { opt }).unwrap()
        });
        let obj = dir.path().join(format!("{tag}.o"));
        std::fs::write(&obj, &bytes).unwrap();
        let (res, link_t, exec) = link_and_run(dir.path(), Some(&obj), &runtime_obj, tag);
        rows.push((
            label.into(),
            ms(lower_time),
            ms(t),
            ms(link_t),
            bytes.len(),
            res,
            ms(exec),
        ));
    }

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
        let (t, bytes) = time(ITERATIONS, || {
            emela_codegen_cranelift::emit(&nir, &emela_codegen_cranelift::EmitOptions { opt })
                .unwrap()
        });
        let obj = dir.path().join(format!("{tag}.o"));
        std::fs::write(&obj, &bytes).unwrap();
        let (res, link_t, exec) = link_and_run(dir.path(), Some(&obj), &runtime_obj, tag);
        rows.push((
            label.into(),
            ms(lower_time),
            ms(t),
            ms(link_t),
            bytes.len(),
            res,
            ms(exec),
        ));
    }

    let (c_res, c_link, c_exec) = link_and_run(dir.path(), Some(&c_path), &runtime_obj, "c_o2");
    rows.push((
        "C baseline (cc -O2)".into(),
        0.0,
        ms(c_compile),
        ms(c_link),
        0,
        c_res,
        ms(c_exec),
    ));

    for row in &rows {
        println!(
            "| {} | {:.2} | {:.2} | {:.2} | {} | {} | {:.2} |",
            row.0, row.1, row.2, row.3, row.4, row.5, row.6
        );
    }
    let first = rows[0].5;
    assert!(
        rows.iter().all(|r| r.5 == first),
        "all backends must agree on the result"
    );
}

/// Measures real Emela corpus programs at every optimisation level of both backends.
///
/// `cargo run -p emela-backend-bench --release -- real` (optionally `BENCH_PROGRAMS=a,b,c`).
/// Each program is lowered to NIR once; then every backend/opt-level combination emits an ELF
/// object, links against the fixed runtime archive and runs with `EMELA_LEAK_CHECK=1`.
fn real_programs() {
    use emela_codegen_native::{Entry, Options, testkit};

    let names: Vec<String> = std::env::var("BENCH_PROGRAMS")
        .unwrap_or_else(|_| "array,array_compose,suspend_resume,core_numeric,unsigned".to_owned())
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    let programs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../emela-codegen-c/tests/programs");
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("emela_runtime.c"),
        emela_codegen_native::RUNTIME_C,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("emela_runtime.h"),
        emela_codegen_native::RUNTIME_H,
    )
    .unwrap();
    std::fs::write(dir.path().join("emela.h"), emela_codegen_native::EMELA_H).unwrap();
    std::fs::write(
        dir.path().join("emela_native_rt.c"),
        emela_codegen_native::SHIM_C,
    )
    .unwrap();
    std::fs::write(dir.path().join("helper.c"), testkit::HELPER).unwrap();

    let archive = dir.path().join("libemela_rt.a");
    let compile_obj = |src: &str, out: &str| {
        let r = Command::new("cc")
            .arg("-std=c11")
            .arg("-fno-strict-aliasing")
            .arg("-pthread")
            .arg("-O2")
            .arg("-I")
            .arg(dir.path())
            .arg("-c")
            .arg(dir.path().join(src))
            .arg("-o")
            .arg(dir.path().join(out))
            .output()
            .unwrap();
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    };
    compile_obj("emela_runtime.c", "runtime.o");
    compile_obj("emela_native_rt.c", "shim.o");
    compile_obj("helper.c", "helper.o");
    let ar = Command::new("ar")
        .arg("crs")
        .arg(&archive)
        .arg(dir.path().join("runtime.o"))
        .arg(dir.path().join("shim.o"))
        .arg(dir.path().join("helper.o"))
        .output()
        .unwrap();
    assert!(ar.status.success());

    println!("# Real-program opt-level comparison (NIR backends)\n");
    println!(
        "- Workload: {} corpus programs, `EMELA_LEAK_CHECK=1`; compile times are the best of {}, execution is the median of {} runs.\n",
        names.len(),
        ITERATIONS,
        ITERATIONS
    );
    println!(
        "| Program | Backend | LIR→NIR (ms) | NIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Expected |"
    );
    println!("|---|---|---:|---:|---:|---:|---:|---|");

    let llvm_opts = [
        ("LLVM none", emela_codegen_llvm::OptLevel::None),
        ("LLVM less", emela_codegen_llvm::OptLevel::Less),
        ("LLVM default (O2)", emela_codegen_llvm::OptLevel::Default),
        (
            "LLVM aggressive (O3)",
            emela_codegen_llvm::OptLevel::Aggressive,
        ),
    ];
    let cr_opts = [
        ("Cranelift none", emela_codegen_cranelift::OptLevel::None),
        ("Cranelift speed", emela_codegen_cranelift::OptLevel::Speed),
        ("Cranelift size", emela_codegen_cranelift::OptLevel::Size),
    ];

    for name in &names {
        let path = if name.contains('/') {
            Path::new(name).to_owned()
        } else {
            programs.join(format!("{name}.emel"))
        };
        let src = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()))
            .replace(
                "@external(c, \"./print.c\", \"emela_test_print\")",
                "@external(c, \"emela_test_print\")",
            );
        let expected_output = std::fs::read_to_string(path.with_extension("expected"))
            .ok()
            .map(|expected| {
                let (head, rest) = expected.split_once("\n--- stdout\n").unwrap();
                let (stdout, stderr) = rest.split_once("--- stderr\n").unwrap();
                let code: i32 = head
                    .trim_start_matches("exit")
                    .trim_start_matches([':', ' '])
                    .parse()
                    .unwrap();
                (
                    code,
                    stdout.trim_end_matches('\n').to_owned(),
                    stderr.trim_end_matches('\n').to_owned(),
                )
            });

        let core = testkit::to_core(&src);
        let prepared =
            emela_codegen_native::prepare::prepare(&core, &Entry::Main, Options::default())
                .unwrap_or_else(|e| panic!("{name}: prepare: {e:#?}"));
        let (lower_t, nir) = time(ITERATIONS, || {
            emela_nir::lower(&prepared.lir, &prepared.entry, &prepared.scheduler)
                .unwrap_or_else(|e| panic!("{name}: lower: {e:?}"))
                .nir
        });

        let mut results: Vec<(String, f64, f64, usize, f64, bool)> = Vec::new();
        let mut run_one = |label: &str, compile_t: Duration, bytes: Vec<u8>| {
            let tag: String = label
                .chars()
                .filter(|c| c.is_ascii_alphanumeric())
                .collect();
            let obj = dir.path().join(format!("{name}_{tag}.o"));
            std::fs::write(&obj, &bytes).unwrap();
            let exe = dir.path().join(format!("{name}_{tag}.bin"));
            let link_start = Instant::now();
            let out = Command::new("cc")
                .arg("-O2")
                .arg("-lm")
                .arg(&obj)
                .arg(&archive)
                .arg("-o")
                .arg(&exe)
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "link {name}/{label}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let link_t = link_start.elapsed();

            let mut times = Vec::with_capacity(ITERATIONS);
            let mut got = None;
            for _ in 0..ITERATIONS {
                let start = Instant::now();
                let r = Command::new(&exe)
                    .env("EMELA_LEAK_CHECK", "1")
                    .output()
                    .unwrap();
                times.push(start.elapsed());
                got = Some((
                    r.status.code().unwrap_or(-1),
                    String::from_utf8_lossy(&r.stdout)
                        .trim_end_matches('\n')
                        .to_owned(),
                    String::from_utf8_lossy(&r.stderr)
                        .trim_end_matches('\n')
                        .to_owned(),
                ));
            }
            times.sort();
            let ok = match &expected_output {
                Some(e) => got.as_ref() == Some(e),
                None => true,
            };
            results.push((
                label.to_owned(),
                ms(compile_t),
                ms(link_t),
                bytes.len(),
                ms(times[ITERATIONS / 2]),
                ok,
            ));
        };

        for (label, opt) in llvm_opts {
            let (t, bytes) = time(ITERATIONS, || {
                emela_codegen_llvm::emit(&nir, &emela_codegen_llvm::EmitOptions { opt })
                    .unwrap_or_else(|e| panic!("{name}/{label}: emit: {e}"))
            });
            run_one(label, t, bytes);
        }
        for (label, opt) in cr_opts {
            let (t, bytes) = time(ITERATIONS, || {
                emela_codegen_cranelift::emit(&nir, &emela_codegen_cranelift::EmitOptions { opt })
                    .unwrap_or_else(|e| panic!("{name}/{label}: emit: {e}"))
            });
            run_one(label, t, bytes);
        }

        // C baseline: Core → C source (`emela_codegen_c::compile`) → `cc -O2 -c`. Its compile
        // column is the sum of both steps, unlike NIR's shared lowering plus backend emission.
        let (gen_t, c_out) = time(ITERATIONS, || {
            emela_codegen_c::compile(&core, &emela_codegen_c::Entry::Main)
                .unwrap_or_else(|e| panic!("{name}: C compile: {e:?}"))
        });
        let c_src = dir.path().join(format!("{name}_equiv.c"));
        std::fs::write(&c_src, &c_out.main).unwrap();
        let mut c_bundled_objs = Vec::new();
        for (i, (path, contents)) in c_out.bundled.iter().enumerate() {
            let target = dir.path().join("bundled").join(path);
            std::fs::create_dir_all(target.parent().unwrap()).unwrap();
            std::fs::write(&target, contents).unwrap();
            let obj = dir.path().join(format!("{name}_bundled{i}.o"));
            let r = Command::new("cc")
                .arg("-std=c11")
                .arg("-fno-strict-aliasing")
                .arg("-pthread")
                .arg("-O2")
                .arg("-I")
                .arg(dir.path())
                .arg("-c")
                .arg(&target)
                .arg("-o")
                .arg(&obj)
                .output()
                .unwrap();
            assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
            c_bundled_objs.push(obj);
        }
        let c_obj = dir.path().join(format!("{name}_CbaselineO2.o"));
        let (cc_t, _) = time(ITERATIONS, || {
            let r = Command::new("cc")
                .arg("-std=c11")
                .arg("-fno-strict-aliasing")
                .arg("-pthread")
                .arg("-O2")
                .arg("-I")
                .arg(dir.path())
                .arg("-c")
                .arg(&c_src)
                .arg("-o")
                .arg(&c_obj)
                .output()
                .unwrap();
            assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
        });
        let exe = dir.path().join(format!("{name}_CbaselineO2.bin"));
        let link_start = Instant::now();
        let mut cmd = Command::new("cc");
        cmd.arg("-O2").arg("-lm").arg(&c_obj);
        for obj in &c_bundled_objs {
            cmd.arg(obj);
        }
        cmd.arg(&archive).arg("-o").arg(&exe);
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "link {name}/C: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let link_t = link_start.elapsed();
        let mut times = Vec::with_capacity(ITERATIONS);
        let mut got = None;
        for _ in 0..ITERATIONS {
            let start = Instant::now();
            let r = Command::new(&exe)
                .env("EMELA_LEAK_CHECK", "1")
                .output()
                .unwrap();
            times.push(start.elapsed());
            got = Some((
                r.status.code().unwrap_or(-1),
                String::from_utf8_lossy(&r.stdout)
                    .trim_end_matches('\n')
                    .to_owned(),
                String::from_utf8_lossy(&r.stderr)
                    .trim_end_matches('\n')
                    .to_owned(),
            ));
        }
        times.sort();
        let ok = match &expected_output {
            Some(e) => got.as_ref() == Some(e),
            None => true,
        };
        results.push((
            format!("C baseline (gen {:.1} + cc {:.1})", ms(gen_t), ms(cc_t)),
            ms(gen_t) + ms(cc_t),
            ms(link_t),
            std::fs::metadata(&c_obj).unwrap().len() as usize,
            ms(times[ITERATIONS / 2]),
            ok,
        ));

        for (label, compile_t, link_t, size, exec, ok) in &results {
            println!(
                "| {} | {} | {:.2} | {:.2} | {:.2} | {} | {:.2} | {} |",
                name,
                label,
                ms(lower_t),
                compile_t,
                link_t,
                size,
                exec,
                if *ok { "ok" } else { "MISMATCH" }
            );
        }
        assert!(results.iter().all(|r| r.5), "{name}: output mismatch");
        if expected_output.is_none() {
            // Without a checked-in `.expected`, all backends must agree with each other.
            let baseline = Command::new(dir.path().join(format!("{name}_LLVMdefaultO2.bin")))
                .env("EMELA_LEAK_CHECK", "1")
                .output()
                .unwrap();
            let baseline = (
                baseline.status.code().unwrap_or(-1),
                String::from_utf8_lossy(&baseline.stdout)
                    .trim_end_matches('\n')
                    .to_owned(),
                String::from_utf8_lossy(&baseline.stderr)
                    .trim_end_matches('\n')
                    .to_owned(),
            );
            let tags = [
                "LLVMnone",
                "LLVMless",
                "LLVMdefaultO2",
                "LLVMaggressiveO3",
                "Craneliftnone",
                "Craneliftspeed",
                "Craneliftsize",
                "CbaselineO2",
            ];
            for tag in tags {
                let out = Command::new(dir.path().join(format!("{name}_{tag}.bin")))
                    .env("EMELA_LEAK_CHECK", "1")
                    .output()
                    .unwrap();
                let got = (
                    out.status.code().unwrap_or(-1),
                    String::from_utf8_lossy(&out.stdout)
                        .trim_end_matches('\n')
                        .to_owned(),
                    String::from_utf8_lossy(&out.stderr)
                        .trim_end_matches('\n')
                        .to_owned(),
                );
                assert_eq!(got, baseline, "{name}/{tag}: output mismatch");
            }
        }
    }
}
