//! Compares the C (`cc -O2`) and LLVM (`O0`/`O1`/`O2`/`O3`) native backends on the real pipeline:
//! Core IR → prepared `RefCounted` LIR (`emela_lir::prepare::prepare_with_check` with
//! `emela_runtime_c::check::unsupported`, or the backends' `compile*` API) → ELF object
//! (generated C + `cc -O2 -c` vs LLVM IR via `emela_codegen_llvm::emit`) → link with the fixed
//! runtime (`RUNTIME_C` compiled once to an archive) → run with `EMELA_LEAK_CHECK=1`.
//!
//! The C compile column includes Core → LIR preparation because `emela-codegen-c` only exposes
//! compilation from Core IR (`compile*`), not emission from already prepared LIR. The LLVM compile
//! column measures `emit_output` from the prepared LIR; the report labels the C row accordingly.
//!
//! - `cargo run -p emela-backend-bench --release`: synthetic LIR workload (hand-written `hot`
//!   compiled by LLVM at O0/O1/O2/O3 vs a hand-written C equivalent compiled with `cc -O2`, driven
//!   by a timing `main` and linked with the fixed runtime).
//! - `cargo run -p emela-backend-bench --release -- real`: real Emela programs at C (`cc -O2`) vs
//!   all 4 LLVM optimisation levels; `BENCH_PROGRAMS` selects corpus names or `.emel` paths.
//! - `cargo run -p emela-backend-bench --release -- variants`: the metadata-on/off x
//!   object/ThinLTO matrix on the compute-intensive workloads at LLVM O2, linked with the same
//!   Clang-compatible compiler (`EMELA_CC` or `clang`); `BENCH_PROGRAMS` selects programs.
//!
//! Paste the Markdown output into `docs/backend-evaluation.md`. All timings are host-dependent;
//! record the machine, compiler versions and load. Process startup dominates short programs: the
//! execution column is the median of `ITERATIONS` process runs, and compilation columns are the
//! best of `ITERATIONS` compilations.

#[path = "../../emela-core/tests/support/mod.rs"]
mod support;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

use emela_core::{Roots, TypeId};
use emela_lir::{Const, FnBuilder, Module, PrimOp, PrimTy, Stage, Term, Value};
use emela_runtime_c::{
    BUNDLED_DIR, EMELA_H, EMELA_H_FILE, RUNTIME_C, RUNTIME_C_FILE, RUNTIME_H, RUNTIME_H_FILE,
};

const HELPERS: usize = 64;
const HOT_N: i32 = 40_000;
const HOT_REPEATS: usize = 2000;
const ITERATIONS: usize = 5;

const LLVM_OPTS: [(&str, emela_codegen_llvm::OptLevel); 4] = [
    ("LLVM O0", emela_codegen_llvm::OptLevel::None),
    ("LLVM O1", emela_codegen_llvm::OptLevel::Less),
    ("LLVM O2", emela_codegen_llvm::OptLevel::Default),
    ("LLVM O3", emela_codegen_llvm::OptLevel::Aggressive),
];

/// The host side of `print` and `half32` (the same helpers as `emela-codegen-c`'s test suite).
const HELPER: &str = r#"#include <stdio.h>
#include <stdint.h>
#include "emela.h"
void emela_test_print(const char *s) { puts(s); }
uint8_t emela_test_half8(uint8_t n) { return n >> 1; }
uint32_t emela_test_half32(uint32_t n) { return n >> 1; }
uint64_t emela_test_half64(uint64_t n) { return n >> 1; }
uint8_t emela_test_odd8(uint8_t n) { return (uint8_t)(n * 2 + 1); }
uint32_t emela_test_odd32(uint32_t n) { return n * 2 + 1; }
uint64_t emela_test_odd64(uint64_t n) { return n * 2 + 1; }
void emela_test_later8(uint8_t n, em_task *task) { em_complete_uint8(task, n); }
void emela_test_later32(uint32_t n, em_task *task) { em_complete_uint(task, n); }
void emela_test_later64(uint64_t n, em_task *task) { em_complete_uint64(task, n); }
static void emela_test_wake(em_task *task, void *ctx) { em_complete_int(task, (int32_t)(intptr_t)ctx); }
void emela_test_sleep(int32_t ms, em_task *task) {
  em_after(ms, task, emela_test_wake, (void *)(intptr_t)ms);
  em_on_cancel(task, emela_test_wake, (void *)(intptr_t)ms);
}
void emela_test_never(em_task *task) { (void)task; }
"#;

#[derive(Debug, Clone, PartialEq, Eq)]
struct RunOut {
    code: i32,
    stdout: String,
    stderr: String,
}

impl RunOut {
    fn of(output: &Output) -> Self {
        RunOut {
            code: output.status.code().unwrap_or(-1),
            stdout: String::from_utf8_lossy(&output.stdout)
                .trim_end_matches('\n')
                .to_owned(),
            stderr: String::from_utf8_lossy(&output.stderr)
                .trim_end_matches('\n')
                .to_owned(),
        }
    }
}

#[derive(Debug, Clone)]
struct Row {
    program: String,
    group: &'static str,
    backend: String,
    compile_ms: f64,
    link_ms: f64,
    object_bytes: usize,
    exec_ms: f64,
    result: String,
    is_c: bool,
}

fn cc() -> String {
    std::env::var("EMELA_CC")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "cc".to_owned())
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

/// The fixed flags of a native build (`CC_FLAGS` in `emela-driver`), with `-O2` as this C baseline's
/// optimisation level. `-ffp-contract=off` keeps Float multiply-add rounding identical to the
/// other targets, the driver and the LLVM backend.
const CC_FLAGS: [&str; 5] = [
    "-std=c11",
    "-O2",
    "-ffp-contract=off",
    "-fno-strict-aliasing",
    "-pthread",
];

fn cc_compile(dir: &Path, src: &Path, obj: &Path) -> Duration {
    let start = Instant::now();
    let out = Command::new(cc())
        .args(CC_FLAGS)
        .arg("-I")
        .arg(dir)
        .arg("-c")
        .arg(src)
        .arg("-o")
        .arg(obj)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "cc -c {} failed:\n{}",
        src.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    start.elapsed()
}

fn best_cc_compile(dir: &Path, src: &Path, obj: &Path) -> Duration {
    time(ITERATIONS, || cc_compile(dir, src, obj)).0
}

/// Compiles the fixed C runtime and test helpers once into a static archive, so that the Link
/// column measures linking only.
fn runtime_archive(dir: &Path) -> PathBuf {
    std::fs::write(dir.join(RUNTIME_C_FILE), RUNTIME_C).unwrap();
    std::fs::write(dir.join(RUNTIME_H_FILE), RUNTIME_H).unwrap();
    std::fs::write(dir.join(EMELA_H_FILE), EMELA_H).unwrap();
    std::fs::write(dir.join("helper.c"), HELPER).unwrap();
    let rt_obj = dir.join("emela_runtime.o");
    cc_compile(dir, &dir.join(RUNTIME_C_FILE), &rt_obj);
    let helper_obj = dir.join("helper.o");
    cc_compile(dir, &dir.join("helper.c"), &helper_obj);
    let archive = dir.join("libemela_rt.a");
    let out = Command::new("ar")
        .arg("crs")
        .arg(&archive)
        .arg(&rt_obj)
        .arg(&helper_obj)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "ar failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    archive
}

fn link(exe: &Path, objects: &[&Path], archive: &Path) -> Duration {
    let start = Instant::now();
    let mut cmd = Command::new(cc());
    cmd.arg("-O2").arg("-lm");
    for obj in objects {
        cmd.arg(*obj);
    }
    cmd.arg(archive).arg("-o").arg(exe);
    let out = cmd.output().unwrap();
    assert!(
        out.status.success(),
        "cc link {} failed:\n{}",
        exe.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    start.elapsed()
}

fn run_five(exe: &Path, expected: Option<&RunOut>) -> (f64, RunOut) {
    let mut samples = Vec::with_capacity(ITERATIONS);
    let mut last = None;
    for _ in 0..ITERATIONS {
        let start = Instant::now();
        let r = Command::new(exe)
            .env("EMELA_LEAK_CHECK", "1")
            .output()
            .unwrap();
        samples.push(start.elapsed());
        last = Some(RunOut::of(&r));
    }
    samples.sort();
    let got = last.unwrap();
    if let Some(expected) = expected {
        assert_eq!(&got, expected, "output mismatch for {}", exe.display());
    }
    (ms(samples[ITERATIONS / 2]), got)
}

fn print_table(rows: &[Row], extra_header: &str) {
    println!("{extra_header}");
    println!(
        "| Program | Backend | LIR→object (ms) | Link (ms) | Object (B) | Exec (ms) | Result |"
    );
    println!("|---|---|---:|---:|---:|---:|---|");
    for row in rows {
        println!(
            "| {} | {} | {:.2} | {:.2} | {} | {:.2} | {} |",
            row.program,
            row.backend,
            row.compile_ms,
            row.link_ms,
            row.object_bytes,
            row.exec_ms,
            row.result
        );
    }
    println!(
        "\nCompile times: best of {ITERATIONS}; execution: median of {ITERATIONS} process runs \
         (`EMELA_LEAK_CHECK=1`). Process startup dominates short corpus programs."
    );
}

/// Geometric mean of `backend / C` ratios per program group (compute workloads, corpus,
/// synthetic) across all programs that have a C baseline.
fn print_summary(rows: &[Row]) {
    println!("\n## Ratio vs C (`cc -O2`, geometric mean over programs)\n");
    let mut groups: Vec<&str> = Vec::new();
    for row in rows {
        if !groups.contains(&row.group) {
            groups.push(row.group);
        }
    }
    for group in groups {
        let heading = match group {
            "workload" => "### Compute-intensive workloads",
            "corpus" => "### Corpus programs (startup-dominated; compile and size reference)",
            "synthetic" => "### Synthetic LIR",
            other => other,
        };
        let group_rows: Vec<&Row> = rows.iter().filter(|r| r.group == group).collect();
        let mut order: Vec<String> = Vec::new();
        let mut ratios: std::collections::BTreeMap<String, Vec<(f64, f64)>> =
            std::collections::BTreeMap::new();
        for program in group_rows
            .iter()
            .map(|r| r.program.as_str())
            .collect::<std::collections::BTreeSet<_>>()
        {
            let program_rows: Vec<&&Row> =
                group_rows.iter().filter(|r| r.program == program).collect();
            let c = program_rows.iter().find(|r| r.is_c);
            let Some(c) = c else { continue };
            let (c_compile, c_exec) = (c.compile_ms, c.exec_ms);
            if c_compile <= 0.0 || c_exec <= 0.0 {
                continue;
            }
            for row in program_rows {
                if !order.contains(&row.backend) {
                    order.push(row.backend.clone());
                }
                if !row.is_c {
                    ratios
                        .entry(row.backend.clone())
                        .or_default()
                        .push((row.compile_ms / c_compile, row.exec_ms / c_exec));
                }
            }
        }
        if ratios.is_empty() {
            continue;
        }
        let geomean = |xs: &[f64]| {
            xs.iter()
                .copied()
                .product::<f64>()
                .powf(1.0 / xs.len() as f64)
        };
        println!("{}\n", heading);
        println!("| Backend | Compile / C | Exec / C |");
        println!("|---|---:|---:|");
        for backend in order {
            let Some(rs) = ratios.get(&backend) else {
                continue;
            };
            println!(
                "| {} | {:.2}x | {:.2}x |",
                backend,
                geomean(&rs.iter().map(|(c, _)| *c).collect::<Vec<_>>()),
                geomean(&rs.iter().map(|(_, e)| *e).collect::<Vec<_>>())
            );
        }
    }
}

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
    s.push_str("#include <stdint.h>\nconst void *const em_sched = 0;\n");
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
        "#include <stdint.h>\n#include <stdio.h>\n\
         void em_start(int, char **);\nint em_exit(void (*)(void));\n\
         extern int32_t hot(int32_t);\n\
         int main(void) {{\n  em_start(0, NULL);\n  volatile int32_t sink = 0;\n  \
         for (int r = 0; r < {HOT_REPEATS}; r++) sink += hot({HOT_N});\n  \
         printf(\"%d\\n\", hot({HOT_N}));\n  return em_exit(NULL);\n}}\n"
    )
}

/// Synthetic LIR workload: hand-written LIR (`hot`) emitted by LLVM at O0..O3 vs a hand-written
/// C equivalent compiled with `cc -O2`, both linked once against the fixed runtime archive.
fn synthetic() {
    let lir = build_module(HELPERS);
    let hot_id = lir
        .functions
        .iter()
        .find(|(_, f)| f.name == "hot")
        .unwrap()
        .0;
    let entry = emela_lir::prepare::Run::Main(None, vec![(hot_id, vec!["hot".into()])]);
    let dir = tempfile::tempdir().unwrap();
    let archive = runtime_archive(dir.path());

    let driver = dir.path().join("driver.c");
    std::fs::write(&driver, driver_c()).unwrap();
    let driver_obj = dir.path().join("driver.o");
    cc_compile(dir.path(), &driver, &driver_obj);

    let c_path = dir.path().join("equiv.c");
    std::fs::write(&c_path, format!("{}{}", equivalent_c(HELPERS), driver_c())).unwrap();
    let c_obj = dir.path().join("equiv.o");
    let c_compile = best_cc_compile(dir.path(), &c_path, &c_obj);
    let c_exe = dir.path().join("CbaselineO2.bin");
    let c_link = link(&c_exe, &[&c_obj], &archive);
    let (c_exec, c_result) = run_five(&c_exe, None);
    assert!(
        c_result.stdout.parse::<i32>().is_ok(),
        "bad C result: {:?}",
        c_result.stdout
    );

    let mut rows = vec![Row {
        program: "synthetic".into(),
        group: "synthetic",
        backend: "C baseline (cc -O2)".into(),
        compile_ms: ms(c_compile),
        link_ms: ms(c_link),
        object_bytes: std::fs::metadata(&c_obj).unwrap().len() as usize,
        exec_ms: c_exec,
        result: c_result.stdout.clone(),
        is_c: true,
    }];

    for (label, opt) in LLVM_OPTS {
        let tag = label.replace(' ', "_");
        let (compile, bytes) = time(ITERATIONS, || {
            emela_codegen_llvm::emit(
                &lir,
                &entry,
                &[],
                &emela_codegen_llvm::EmitOptions {
                    opt,
                    ..Default::default()
                },
            )
            .unwrap()
        });
        let obj = dir.path().join(format!("{tag}.o"));
        std::fs::write(&obj, &bytes).unwrap();
        // `emit` generates its own `main`; rename it so the timing driver's `main` is used.
        let stripped = dir.path().join(format!("{tag}_driver.o"));
        let out = Command::new("objcopy")
            .arg("--redefine-sym")
            .arg("main=emela_synth_main")
            .arg(&obj)
            .arg(&stripped)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "objcopy failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let exe = dir.path().join(format!("{tag}.bin"));
        let link_t = link(&exe, &[&driver_obj, &stripped], &archive);
        let (exec, got) = run_five(&exe, Some(&c_result));
        rows.push(Row {
            program: "synthetic".into(),
            group: "synthetic",
            backend: label.into(),
            compile_ms: ms(compile),
            link_ms: ms(link_t),
            object_bytes: bytes.len(),
            exec_ms: exec,
            result: got.stdout,
            is_c: false,
        });
    }

    let header = format!(
        "# C vs LLVM backend comparison (synthetic LIR)\n\n\
         - LIR functions: {}, statements: {}\n\
         - Workload: `hot({HOT_N})` called {HOT_REPEATS} times, hand-written C equivalent vs \
         LLVM IR emitted from the same LIR; `EMELA_LEAK_CHECK=1`.\n",
        lir.functions.len(),
        lir.functions
            .iter()
            .map(|(_, f)| f.stmts.len())
            .sum::<usize>()
    );
    print_table(&rows, &header);
    print_summary(&rows);
}

fn expected_of(path: &Path) -> Option<RunOut> {
    let text = std::fs::read_to_string(path.with_extension("expected")).ok()?;
    let (head, rest) = text.split_once("\n--- stdout\n").unwrap();
    let (stdout, stderr) = rest.split_once("--- stderr\n").unwrap();
    let code: i32 = head
        .trim_start_matches("exit")
        .trim_start_matches([':', ' '])
        .parse()
        .unwrap();
    Some(RunOut {
        code,
        stdout: stdout.trim_end_matches('\n').to_owned(),
        stderr: stderr.trim_end_matches('\n').to_owned(),
    })
}

fn safe_stem(name: &str) -> String {
    let stem = Path::new(name)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("program");
    let s: String = stem
        .chars()
        .filter(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '-')
        .collect();
    if s.is_empty() { "program".into() } else { s }
}

/// Compiles bundled and host C sources referenced by the program's external functions.
fn extra_objects(
    dir: &Path,
    bundled: &[(String, String)],
    host_files: &[String],
    stem: &str,
) -> Vec<PathBuf> {
    let mut objects = Vec::new();
    for (i, (path, contents)) in bundled.iter().enumerate() {
        let target = dir.join(BUNDLED_DIR).join(path);
        std::fs::create_dir_all(target.parent().unwrap()).unwrap();
        std::fs::write(&target, contents).unwrap();
        let obj = dir.join(format!("{stem}_bundled{i}.o"));
        cc_compile(dir, &target, &obj);
        objects.push(obj);
    }
    for (i, source) in host_files.iter().enumerate() {
        let obj = dir.join(format!("{stem}_host{i}.o"));
        cc_compile(dir, Path::new(source), &obj);
        objects.push(obj);
    }
    objects
}

/// Measures real Emela programs at C (`cc -O2`) vs all 4 LLVM optimisation levels.
///
/// `cargo run -p emela-backend-bench --release -- real` (optionally `BENCH_PROGRAMS=a,b,c`).
/// Names are resolved against `programs/` first and then the C backend's corpus; paths containing
/// `/` are taken verbatim. Programs without a checked-in `.expected` must match the C baseline's
/// output at every LLVM opt level.
/// The compute-intensive workloads measured by default by `real` and `variants`.
const BENCH_STEMS: &[&str] = &[
    "matmul",
    "records3",
    "string_append",
    "array_pipeline",
    "tree",
    "bench_loops",
    "bench_arrays",
    "bench_records",
    "body_array",
];

fn real_programs() {
    const CORPUS_STEMS: &[&str] = &[
        "array",
        "array_compose",
        "suspend_resume",
        "core_numeric",
        "unsigned",
    ];
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let bench_dir = manifest.join("programs");
    let corpus = manifest.join("../emela-codegen-c/tests/programs");
    // `programs/*.emel` are discovered automatically, so adding a workload file includes it in
    // the default run without editing this list. The explicit stems keep the established order.
    let mut default_stems: Vec<String> = BENCH_STEMS.iter().map(|s| (*s).to_owned()).collect();
    let mut discovered: Vec<String> = std::fs::read_dir(&bench_dir)
        .unwrap()
        .filter_map(|entry| {
            let path = entry.ok()?.path();
            if path.extension().and_then(|e| e.to_str()) != Some("emel") {
                return None;
            }
            Some(path.file_stem()?.to_str()?.to_owned())
        })
        .collect();
    discovered.sort();
    for stem in discovered {
        if !default_stems.contains(&stem) {
            default_stems.push(stem);
        }
    }
    let default_names = default_stems
        .iter()
        .map(String::as_str)
        .chain(CORPUS_STEMS.iter().copied())
        .collect::<Vec<_>>()
        .join(",");
    let names: Vec<String> = std::env::var("BENCH_PROGRAMS")
        .unwrap_or(default_names)
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    let dir = tempfile::tempdir().unwrap();
    let archive = runtime_archive(dir.path());

    let mut rows = Vec::new();
    let mut prepare_times = Vec::new();
    let mut lir_counts = Vec::new();

    for (idx, name) in names.iter().enumerate() {
        let path = if name.contains('/') {
            PathBuf::from(name)
        } else {
            let candidate = bench_dir.join(format!("{name}.emel"));
            if candidate.exists() {
                candidate
            } else {
                corpus.join(format!("{name}.emel"))
            }
        };
        let stem = format!("p{idx}_{}", safe_stem(name));
        let group: &'static str = if path.starts_with(&bench_dir) {
            "workload"
        } else if path.starts_with(&corpus) {
            "corpus"
        } else {
            "other"
        };
        let src = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()))
            .replace(
                "@external(c, \"./print.c\", \"emela_test_print\")",
                "@external(c, \"emela_test_print\")",
            );
        let expected = expected_of(&path);
        let core = support::try_lower_for(&[("main.emel", &src)], Roots::Exported, "c", true)
            .unwrap_or_else(|e| panic!("{}: lowering failed: {e:#?}", path.display()));

        let lir_options = emela_lir::opt::Options::default();
        let (prepare_t, prepared) = time(ITERATIONS, || {
            emela_lir::prepare::prepare_with_check(
                &core,
                &emela_codegen_c::Entry::Main,
                emela_lir::prepare::Options {
                    optimize: true,
                    lir_options,
                },
                emela_runtime_c::check::unsupported,
            )
            .unwrap_or_else(|e| panic!("{}: prepare: {e:#?}", path.display()))
        });
        prepare_times.push(ms(prepare_t));
        lir_counts.push(prepared.lir.functions.len());

        // Emit every LLVM optimisation level first; the first output also carries the bundled and
        // host C sources both backends link (no separate `compile_with_lir` call is needed).
        let mut llvm_emitted = Vec::new();
        for (label, opt) in LLVM_OPTS {
            let tag: String = label
                .chars()
                .filter(|c| c.is_ascii_alphanumeric())
                .collect();
            let (compile, out) = time(ITERATIONS, || {
                emela_codegen_llvm::emit_output(
                    &prepared.lir,
                    &prepared.entry,
                    &prepared.scheduler,
                    &emela_codegen_llvm::EmitOptions {
                        opt,
                        ..Default::default()
                    },
                )
                .unwrap_or_else(|e| panic!("{name}/{label}: emit: {e:?}"))
            });
            let obj = dir.path().join(format!("{stem}_{tag}.o"));
            std::fs::write(&obj, &out.object).unwrap();
            llvm_emitted.push((label, ms(compile), obj, out));
        }
        let first = &llvm_emitted[0].3;
        let extra = extra_objects(dir.path(), &first.bundled, &first.host_files, &stem);
        let extra_refs: Vec<&Path> = extra.iter().map(PathBuf::as_path).collect();

        let mut program_rows: Vec<Row> = Vec::new();
        let mut run_one = |label: &str, compile_t: f64, object: &Path, size: usize, is_c: bool| {
            let tag: String = label
                .chars()
                .filter(|c| c.is_ascii_alphanumeric())
                .collect();
            let exe = dir.path().join(format!("{stem}_{tag}.bin"));
            let mut objs = vec![object];
            objs.extend(extra_refs.iter().copied());
            let link_t = link(&exe, &objs, &archive);
            let (exec, got) = run_five(&exe, expected.as_ref());
            program_rows.push(Row {
                program: name.clone(),
                group,
                backend: label.to_owned(),
                compile_ms: compile_t,
                link_ms: ms(link_t),
                object_bytes: size,
                exec_ms: exec,
                result: if expected.is_some() {
                    "ok".into()
                } else {
                    got.stdout.clone()
                },
                is_c,
            });
            got
        };

        for (label, compile, obj, out) in &llvm_emitted {
            let _ = run_one(label, *compile, obj, out.object.len(), false);
        }

        // C baseline: Core → C source (`emela_codegen_c::compile_with_lir`) → `cc -O2 -c`.
        // `emela-codegen-c` exposes no public API to emit C from the already prepared LIR (`emit`
        // is private), so `compile_with_lir` repeats Core → LIR preparation here. This `gen_t`
        // therefore includes LIR preparation, unlike LLVM's `emit_output` column measured above.
        let (gen_t, c_out) = time(ITERATIONS, || {
            emela_codegen_c::compile_with_lir(
                &core,
                &emela_codegen_c::Entry::Main,
                true,
                lir_options,
            )
            .unwrap_or_else(|e| panic!("{name}: C compile: {e:?}"))
        });
        let c_src = dir.path().join(format!("{stem}_equiv.c"));
        std::fs::write(&c_src, &c_out.main).unwrap();
        for (path, contents) in &c_out.bundled {
            let target = dir.path().join(BUNDLED_DIR).join(path);
            std::fs::create_dir_all(target.parent().unwrap()).unwrap();
            std::fs::write(&target, contents).unwrap();
        }
        let c_obj = dir.path().join(format!("{stem}_CbaselineO2.o"));
        let cc_t = best_cc_compile(dir.path(), &c_src, &c_obj);
        let label = format!(
            "C baseline (gen incl. LIR {:.1} + cc {:.1})",
            ms(gen_t),
            ms(cc_t)
        );
        let c_got = run_one(
            &label,
            ms(gen_t) + ms(cc_t),
            &c_obj,
            std::fs::metadata(&c_obj).unwrap().len() as usize,
            true,
        );

        if expected.is_none() {
            // Without a checked-in `.expected`, all backends must agree with the C baseline.
            for row in &program_rows {
                assert_eq!(
                    row.result, c_got.stdout,
                    "{name}/{}: output mismatch",
                    row.backend
                );
            }
        }
        rows.extend(program_rows);
    }

    let header = format!(
        "# Real-program backend comparison (C vs LLVM)\n\n\
         - Programs: {}; LIR functions: [{}]; Core → LIR prepare best of {ITERATIONS}: \
         [{}] ms; `EMELA_LEAK_CHECK=1`.\n\
         - C's LIR→object column includes Core→LIR preparation (repeated inside \
         `emela-codegen-c::compile_with_lir`, whose public API takes Core IR only) + C source \
         generation + `cc -O2 -c` with `-ffp-contract=off`; LLVM's column is `emit_output` from \
         the already prepared LIR (`prepare` above).\n",
        names.len(),
        lir_counts
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(", "),
        prepare_times
            .iter()
            .map(|t| format!("{t:.2}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    print_table(&rows, &header);
    print_summary(&rows);
}

fn resolve_program_path(name: &str, bench_dir: &Path, corpus: &Path) -> PathBuf {
    if name.contains('/') {
        PathBuf::from(name)
    } else {
        let candidate = bench_dir.join(format!("{name}.emel"));
        if candidate.exists() {
            candidate
        } else {
            corpus.join(format!("{name}.emel"))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Clang {
    cc: String,
    extra_args: Vec<String>,
    version: String,
}

/// Selects the Clang-compatible compiler used for both link paths so the object and ThinLTO
/// comparison uses identical C compilation and linking. `EMELA_CC` overrides `clang`;
/// `EMELA_CC_ARGS` adds whitespace-separated flags.
fn clang_for_variants() -> Clang {
    let cc = std::env::var("EMELA_CC")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "clang".to_owned());
    let probe = Command::new(&cc).arg("--version").output();
    let out = match probe {
        Ok(out) => out,
        Err(e) => panic!(
            "variants requires a Clang-compatible C compiler: could not start `{cc}` ({e}); \
             set EMELA_CC to a clang binary or put clang on PATH"
        ),
    };
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    if !out.status.success() || !combined.to_ascii_lowercase().contains("clang") {
        panic!(
            "variants requires a Clang-compatible C compiler: `{cc} --version` failed or did \
             not report clang (status {:?}); set EMELA_CC to a clang binary",
            out.status.code()
        );
    }
    let version = combined
        .lines()
        .next()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .unwrap_or("clang")
        .to_owned();
    let extra_args = std::env::var("EMELA_CC_ARGS")
        .map(|args| {
            args.split_whitespace()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    Clang {
        cc,
        extra_args,
        version,
    }
}

/// Bundled/host C sources linked with the program on both link paths.
struct ProgramSources {
    /// Paths relative to the program directory (under [`BUNDLED_DIR`]).
    bundled: Vec<String>,
    /// Absolute host C file paths from the program's external declarations.
    host: Vec<String>,
}

fn write_bundled(dir: &Path, bundled: &[(String, String)]) -> Vec<String> {
    let mut paths = Vec::new();
    for (path, contents) in bundled {
        let target = dir.join(BUNDLED_DIR).join(path);
        std::fs::create_dir_all(target.parent().unwrap()).unwrap();
        std::fs::write(&target, contents).unwrap();
        let rel = Path::new(BUNDLED_DIR)
            .join(path)
            .to_string_lossy()
            .into_owned();
        if !paths.contains(&rel) {
            paths.push(rel);
        }
    }
    paths
}

/// Runs one Clang invocation that compiles and links `main_input` (an object file for the
/// object path, ThinLTO bitcode for the ThinLTO path, or the C baseline source) together with
/// the fixed runtime, test helper, bundled and host C sources.
fn clang_build(
    clang: &Clang,
    dir: &Path,
    main_input: &str,
    sources: &ProgramSources,
    exe: &str,
    thinlto: bool,
) {
    let mut cmd = Command::new(&clang.cc);
    cmd.args(CC_FLAGS).arg("-I.");
    for arg in &clang.extra_args {
        cmd.arg(arg);
    }
    if thinlto {
        cmd.arg("-flto=thin");
    }
    cmd.arg("-o")
        .arg(exe)
        .arg(main_input)
        .arg(RUNTIME_C_FILE)
        .arg("helper.c");
    for source in &sources.bundled {
        cmd.arg(source);
    }
    for source in &sources.host {
        cmd.arg(source);
    }
    cmd.arg("-lm").current_dir(dir);
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("could not start `{}`: {e}", clang.cc));
    assert!(
        out.status.success(),
        "{} build (thinlto={thinlto}) for {main_input} failed:\n{}",
        clang.cc,
        String::from_utf8_lossy(&out.stderr)
    );
}

fn run_once(exe: &Path) -> (f64, RunOut) {
    let start = Instant::now();
    let out = Command::new(exe)
        .env("EMELA_LEAK_CHECK", "1")
        .output()
        .unwrap();
    (ms(start.elapsed()), RunOut::of(&out))
}

struct VariantRow {
    program: String,
    metadata: &'static str,
    link: &'static str,
    codegen_ms: f64,
    link_ms: f64,
    object_bytes: usize,
    bitcode_bytes: usize,
    exe_bytes: usize,
    exec_ms: f64,
    result: String,
}

fn print_variant_table(rows: &[VariantRow], header: &str) {
    println!("{header}");
    println!(
        "| Program | Metadata | Link | Codegen (ms) | Link (ms) | Object (B) | Bitcode (B) | Exe (B) | Exec (ms) | Result |"
    );
    println!("|---|---|---|---:|---:|---:|---:|---:|---:|---|");
    for row in rows {
        println!(
            "| {} | {} | {} | {:.2} | {:.2} | {} | {} | {} | {:.2} | {} |",
            row.program,
            row.metadata,
            row.link,
            row.codegen_ms,
            row.link_ms,
            row.object_bytes,
            row.bitcode_bytes,
            row.exe_bytes,
            row.exec_ms,
            row.result
        );
    }
    println!(
        "\nCodegen: best of {ITERATIONS} `emit_output` calls from prepared LIR (emits both the \
         object and ThinLTO bitcode for every variant). Link: best of {ITERATIONS} whole Clang \
         compile-and-link invocations (runtime, helper, bundled/host C compiled each time, \
         `-lm`); object rows link the object, ThinLTO rows link the bitcode with `-flto=thin`. \
         Execution: median of {ITERATIONS} runs with `EMELA_LEAK_CHECK=1`. Object/Bitcode are \
         the emitted main files for the row's metadata mode; Exe is the resulting executable."
    );
}

fn print_variant_summary(rows: &[VariantRow]) {
    let geomean = |xs: &[f64]| {
        if xs.is_empty() {
            f64::NAN
        } else {
            xs.iter()
                .copied()
                .product::<f64>()
                .powf(1.0 / xs.len() as f64)
        }
    };
    let find = |program: &str, metadata: &str, link: &str| {
        rows.iter()
            .find(|r| r.program == program && r.metadata == metadata && r.link == link)
    };
    let mut programs: Vec<&str> = Vec::new();
    for row in rows {
        if !programs.contains(&row.program.as_str()) {
            programs.push(&row.program);
        }
    }
    let mut metadata_ratios: Vec<[f64; 4]> = Vec::new();
    let mut thinlto_ratios: Vec<[f64; 4]> = Vec::new();
    for program in &programs {
        for link in ["object", "ThinLTO"] {
            if let (Some(on), Some(off)) = (find(program, "on", link), find(program, "off", link)) {
                let ratios = [
                    off.codegen_ms / on.codegen_ms,
                    off.link_ms / on.link_ms,
                    off.exe_bytes as f64 / on.exe_bytes as f64,
                    off.exec_ms / on.exec_ms,
                ];
                if ratios.iter().all(|v| v.is_finite() && *v > 0.0) {
                    metadata_ratios.push(ratios);
                }
            }
        }
        for metadata in ["on", "off"] {
            if let (Some(obj), Some(lto)) = (
                find(program, metadata, "object"),
                find(program, metadata, "ThinLTO"),
            ) {
                let ratios = [
                    lto.codegen_ms / obj.codegen_ms,
                    lto.link_ms / obj.link_ms,
                    lto.exe_bytes as f64 / obj.exe_bytes as f64,
                    lto.exec_ms / obj.exec_ms,
                ];
                if ratios.iter().all(|v| v.is_finite() && *v > 0.0) {
                    thinlto_ratios.push(ratios);
                }
            }
        }
    }
    if metadata_ratios.is_empty() && thinlto_ratios.is_empty() {
        return;
    }
    println!("\n## Variant ratios (geometric mean over programs)\n");
    println!("| Comparison | Codegen | Link | Exe size | Exec |");
    println!("|---|---:|---:|---:|---:|");
    for (label, ratios) in [
        ("metadata off / on", &metadata_ratios),
        ("ThinLTO / object", &thinlto_ratios),
    ] {
        if ratios.is_empty() {
            continue;
        }
        let columns: Vec<f64> = (0..4)
            .map(|i| geomean(&ratios.iter().map(|r| r[i]).collect::<Vec<_>>()))
            .collect();
        println!(
            "| {label} | {:.2}x | {:.2}x | {:.2}x | {:.2}x |",
            columns[0], columns[1], columns[2], columns[3]
        );
    }
}

/// Evaluates selected real programs across the metadata on/off x object/ThinLTO matrix at LLVM
/// O2, using one Clang-compatible compiler for both link paths.
fn variants() {
    let clang = clang_for_variants();
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let bench_dir = manifest.join("programs");
    let corpus = manifest.join("../emela-codegen-c/tests/programs");
    let default_names = BENCH_STEMS.join(",");
    let names: Vec<String> = std::env::var("BENCH_PROGRAMS")
        .unwrap_or(default_names)
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect();
    let dir = tempfile::tempdir().unwrap();
    let lir_options = emela_lir::opt::Options::default();
    let mut rows = Vec::new();

    for (idx, name) in names.iter().enumerate() {
        let path = resolve_program_path(name, &bench_dir, &corpus);
        let stem = format!("p{idx}_{}", safe_stem(name));
        let program_dir = dir.path().join(&stem);
        std::fs::create_dir_all(&program_dir).unwrap();
        std::fs::write(program_dir.join(RUNTIME_C_FILE), emela_runtime_c::RUNTIME_C).unwrap();
        std::fs::write(program_dir.join(RUNTIME_H_FILE), emela_runtime_c::RUNTIME_H).unwrap();
        std::fs::write(program_dir.join(EMELA_H_FILE), emela_runtime_c::EMELA_H).unwrap();
        std::fs::write(program_dir.join("helper.c"), HELPER).unwrap();

        let src = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()))
            .replace(
                "@external(c, \"./print.c\", \"emela_test_print\")",
                "@external(c, \"emela_test_print\")",
            );
        let expected = expected_of(&path);
        let core = support::try_lower_for(&[("main.emel", &src)], Roots::Exported, "c", true)
            .unwrap_or_else(|e| panic!("{}: lowering failed: {e:#?}", path.display()));
        let prepared = emela_lir::prepare::prepare_with_check(
            &core,
            &emela_codegen_c::Entry::Main,
            emela_lir::prepare::Options {
                optimize: true,
                lir_options,
            },
            emela_runtime_c::check::unsupported,
        )
        .unwrap_or_else(|e| panic!("{}: prepare: {e:#?}", path.display()));

        // Emit both metadata modes once per timing iteration; object and bitcode of a mode come
        // from the same `emit_output` call and are both included in the Codegen column.
        let mut emitted = Vec::new();
        for (label, tag, metadata) in [
            ("on", "on", emela_codegen_llvm::MetadataMode::On),
            ("off", "off", emela_codegen_llvm::MetadataMode::Off),
        ] {
            let (compile, out) = time(ITERATIONS, || {
                emela_codegen_llvm::emit_output(
                    &prepared.lir,
                    &prepared.entry,
                    &prepared.scheduler,
                    &emela_codegen_llvm::EmitOptions {
                        opt: emela_codegen_llvm::OptLevel::Default,
                        metadata,
                        ..Default::default()
                    },
                )
                .unwrap_or_else(|e| panic!("{name}/metadata {label}: emit: {e:?}"))
            });
            assert!(out.object.starts_with(b"\x7fELF"));
            assert!(out.bitcode.starts_with(b"BC\xc0\xde"));
            std::fs::write(program_dir.join(format!("main_{tag}.o")), &out.object).unwrap();
            std::fs::write(program_dir.join(format!("main_{tag}.bc")), &out.bitcode).unwrap();
            emitted.push((label, tag, ms(compile), out));
        }

        let first = &emitted[0].3;
        let mut sources = ProgramSources {
            bundled: write_bundled(&program_dir, &first.bundled),
            host: first.host_files.clone(),
        };

        // The C baseline supplies the expected result when no `.expected` file is checked in.
        let reference = if let Some(expected) = expected {
            expected
        } else {
            let c_out = emela_codegen_c::compile_with_lir(
                &core,
                &emela_codegen_c::Entry::Main,
                true,
                lir_options,
            )
            .unwrap_or_else(|e| panic!("{name}: C baseline compile: {e:?}"));
            let c_src = "c_baseline.c";
            std::fs::write(program_dir.join(c_src), &c_out.main).unwrap();
            for bundled in write_bundled(&program_dir, &c_out.bundled) {
                if !sources.bundled.contains(&bundled) {
                    sources.bundled.push(bundled);
                }
            }
            clang_build(
                &clang,
                &program_dir,
                c_src,
                &sources,
                "c_baseline.bin",
                false,
            );
            let (_, got) = run_once(&program_dir.join("c_baseline.bin"));
            got
        };

        for (link_label, thinlto) in [("object", false), ("ThinLTO", true)] {
            for (label, tag, codegen_ms, out) in &emitted {
                let input = if thinlto {
                    format!("main_{tag}.bc")
                } else {
                    format!("main_{tag}.o")
                };
                let exe_name = format!("{stem}_{tag}_{link_label}.bin");
                let (link_time, ()) = time(ITERATIONS, || {
                    clang_build(&clang, &program_dir, &input, &sources, &exe_name, thinlto);
                });
                let exe = program_dir.join(&exe_name);
                let exe_bytes = std::fs::metadata(&exe).unwrap().len() as usize;
                let (exec_ms, got) = run_five(&exe, Some(&reference));
                assert_eq!(
                    got, reference,
                    "{name}/metadata {label}/{link_label}: output mismatch"
                );
                rows.push(VariantRow {
                    program: name.clone(),
                    metadata: label,
                    link: link_label,
                    codegen_ms: *codegen_ms,
                    link_ms: ms(link_time),
                    object_bytes: out.object.len(),
                    bitcode_bytes: out.bitcode.len(),
                    exe_bytes,
                    exec_ms,
                    result: "ok".into(),
                });
            }
        }
    }

    let header = format!(
        "# Metadata and ThinLTO variant comparison (LLVM O2)\n\n\
         - Programs: {}; compiler: `{}` ({}); `EMELA_LEAK_CHECK=1`.\n\
         - Matrix: metadata on/off x link path object (`main.o` + runtime/bundled/host C) / \
         ThinLTO (`main.bc` + runtime/bundled/host C with `-flto=thin`), both linked with the \
         same Clang-compatible compiler and driver flags `-std=c11 -O2 -ffp-contract=off \
         -fno-strict-aliasing -pthread -I.` plus `-lm`.\n\
         - Expected results come from the checked-in `.expected` or the C baseline (same C \
         backend and compiler) and every variant is checked against them.",
        names.len(),
        clang.cc,
        clang.version
    );
    print_variant_table(&rows, &header);
    print_variant_summary(&rows);
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("real") => real_programs(),
        Some("variants") => variants(),
        _ => synthetic(),
    }
}
