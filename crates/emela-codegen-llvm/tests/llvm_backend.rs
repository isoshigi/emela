//! End-to-end tests of the direct LIR → LLVM backend.
//!
//! Every program of `crates/emela-codegen-c/tests/programs/*.emel` is compiled from lowered Core
//! IR through the shared `emela_lir::prepare` pipeline into an ELF object and linked with the
//! fixed C runtime, its bundled/host C files and the test helper. Its exit status, stdout and
//! stderr are compared with the corpus `.expected` at both `OptLevel::None` and
//! `OptLevel::Default`, with `EMELA_LEAK_CHECK=1`.

#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

use emela_codegen_llvm::{EmitOptions, Entry, LlvmOutput, OptLevel, compile_with, emit};
use emela_core::Roots;

#[path = "../../emela-core/tests/support/mod.rs"]
mod support;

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

fn programs_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../emela-codegen-c/tests/programs")
}

fn test_dir() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("codegen-llvm")
        .join(format!("p{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Compiles the fixed C runtime and the test helper once into shared objects.
fn shared_objects() -> &'static (PathBuf, PathBuf) {
    static SHARED: OnceLock<(PathBuf, PathBuf)> = OnceLock::new();
    SHARED.get_or_init(|| {
        let dir = test_dir();
        std::fs::write(
            dir.join(emela_runtime_c::RUNTIME_H_FILE),
            emela_runtime_c::RUNTIME_H,
        )
        .unwrap();
        std::fs::write(
            dir.join(emela_runtime_c::EMELA_H_FILE),
            emela_runtime_c::EMELA_H,
        )
        .unwrap();
        std::fs::write(
            dir.join(emela_runtime_c::RUNTIME_C_FILE),
            emela_runtime_c::RUNTIME_C,
        )
        .unwrap();
        std::fs::write(dir.join("helper.c"), HELPER).unwrap();
        let build = |src: &str, obj: &str| {
            let out = Command::new("cc")
                .args([
                    "-std=c11",
                    "-fno-strict-aliasing",
                    "-pthread",
                    "-O1",
                    "-I.",
                    "-c",
                ])
                .arg(src)
                .arg("-o")
                .arg(obj)
                .current_dir(&dir)
                .output()
                .expect("start cc");
            assert!(
                out.status.success(),
                "cc failed on {src}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
        };
        build(emela_runtime_c::RUNTIME_C_FILE, "runtime.o");
        build("helper.c", "helper.o");
        (dir.join("runtime.o"), dir.join("helper.o"))
    })
}

fn to_core(src: &str) -> emela_core::Module {
    support::try_lower_for(&[("main.emel", src)], Roots::Exported, "c", true)
        .unwrap_or_else(|e| panic!("lowering failed: {e:#?}"))
}

fn prepare(core: &emela_core::Module) -> emela_lir::prepare::Prepared {
    emela_lir::prepare::prepare_with_check(
        core,
        &Entry::Main,
        emela_lir::prepare::Options::default(),
        emela_runtime_c::check::unsupported,
    )
    .unwrap()
}

fn output_for(
    prepared: &emela_lir::prepare::Prepared,
    base: &LlvmOutput,
    opt: OptLevel,
) -> LlvmOutput {
    if opt == OptLevel::Default {
        return base.clone();
    }
    let object = emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions { opt },
    )
    .unwrap_or_else(|e| panic!("emit ({opt:?}) failed: {e}"));
    LlvmOutput {
        object,
        bundled: base.bundled.clone(),
        host_files: base.host_files.clone(),
    }
}

struct RunResult {
    code: i32,
    stdout: String,
    stderr: String,
}

/// Links `out` and runs it with `EMELA_LEAK_CHECK=1` in a private directory that is removed.
fn link_and_run(name: &str, out: &LlvmOutput) -> RunResult {
    static LINK: Mutex<()> = Mutex::new(());
    let _guard = LINK.lock().unwrap();
    let (runtime_obj, helper_obj) = shared_objects();
    let dir = test_dir().join(format!("{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("program.o"), &out.object).unwrap();
    let mut sources: Vec<String> = Vec::new();
    for (path, contents) in &out.bundled {
        let target = dir.join(emela_runtime_c::BUNDLED_DIR).join(path);
        std::fs::create_dir_all(target.parent().unwrap()).unwrap();
        std::fs::write(&target, contents).unwrap();
        sources.push(target.to_string_lossy().into_owned());
    }
    sources.extend(out.host_files.iter().cloned());
    let mut cmd = Command::new("cc");
    cmd.args(["-std=c11", "-fno-strict-aliasing", "-pthread", "-I"])
        .arg(&dir)
        .arg("-I")
        .arg(runtime_obj.parent().unwrap())
        .arg("-o")
        .arg(dir.join("program.bin"));
    cmd.arg(dir.join("program.o"));
    for source in &sources {
        cmd.arg(source);
    }
    cmd.arg(&runtime_obj).arg(&helper_obj).arg("-lm");
    let built = cmd.output().expect("start cc");
    assert!(
        built.status.success(),
        "{name}: link failed: {}",
        String::from_utf8_lossy(&built.stderr)
    );
    let mut child = Command::new(dir.join("program.bin"))
        .env("EMELA_LEAK_CHECK", "1")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn program");
    let start = Instant::now();
    let output = loop {
        match child.try_wait() {
            Ok(Some(_)) => break child.wait_with_output().unwrap(),
            Ok(None) if start.elapsed() < Duration::from_secs(30) => {
                std::thread::sleep(Duration::from_millis(5));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("{name}: program timed out");
            }
        }
    };
    let _ = std::fs::remove_dir_all(&dir);
    RunResult {
        code: output.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

struct Expected {
    code: i32,
    stdout: String,
    stderr: String,
}

fn parse_expected(text: &str) -> Expected {
    let (head, rest) = text
        .split_once("\n--- stdout\n")
        .expect("an exit line and stdout section");
    let (stdout, stderr) = rest.split_once("--- stderr\n").expect("a stderr section");
    Expected {
        code: head
            .trim_start_matches("exit")
            .trim_start_matches([':', ' '])
            .parse()
            .expect("an exit code"),
        stdout: stdout.to_owned(),
        stderr: stderr.to_owned(),
    }
}

fn corpus_files() -> Vec<(String, PathBuf)> {
    let mut files: Vec<_> = std::fs::read_dir(programs_dir())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "emel"))
        .map(|p| (p.file_stem().unwrap().to_str().unwrap().to_owned(), p))
        .collect();
    files.sort();
    files
}

#[test]
fn full_corpus_parity_at_none_and_default() {
    let files = corpus_files();
    assert_eq!(files.len(), 188, "the corpus has 188 programs");
    let mut failures = Vec::new();
    let mut checked = 0usize;
    for (name, path) in &files {
        let src = std::fs::read_to_string(path).unwrap();
        let expected =
            parse_expected(&std::fs::read_to_string(path.with_extension("expected")).unwrap());
        let core = to_core(&src);
        let base = compile_with(&core, &Entry::Main, true)
            .unwrap_or_else(|e| panic!("{name}: compile failed: {e:#?}"));
        let prepared = prepare(&core);
        for opt in [OptLevel::None, OptLevel::Default] {
            let out = output_for(&prepared, &base, opt);
            let got = link_and_run(&format!("{name}-{opt:?}"), &out);
            checked += 1;
            if (got.code, &got.stdout, &got.stderr)
                != (expected.code, &expected.stdout, &expected.stderr)
            {
                failures.push(format!(
                    "{name} ({opt:?}): expected exit {}\nstdout:\n{}\nstderr:\n{}\ngot exit {}\nstdout:\n{}\nstderr:\n{}",
                    expected.code, expected.stdout, expected.stderr,
                    got.code, got.stdout, got.stderr
                ));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{}/{} failed:\n{}",
        failures.len(),
        checked,
        failures.join("\n---\n")
    );
    assert_eq!(checked, 376);
}

const IR_SAMPLE: &str = r#"
import Std.Array.{Array}

@external(js, "console.log")
@external(c, "emela_test_print")
pure fn print(s: String) -> ()

type Point(x: Int, y: Int, z: Int, w: Float)
fn sum(p: Point) -> Float {
  Float.from_int(p.x) + Float.from_int(p.y) + Float.from_int(p.z) + p.w
}
fn main() {
  a = Array.from_list([1, 2, 3, 4, 5])
  p = Point(Option.or(Array.get(a, 1), 0), Option.or(Array.get(a, 2), 0),
            Option.or(Array.get(a, 3), 0), 1.25)
  print(Float.to_string(sum(p)))
}
"#;

/// A helper test invoked as a subprocess by `direct_emit_verifier_dump_and_relocations` so the
/// `EMELA_LLVM_DUMP*` output is captured on stderr without polluting the parent test.
#[test]
#[ignore = "invoked as a subprocess by direct_emit_verifier_dump_and_relocations"]
fn dump_ir_child() {
    let core = to_core(IR_SAMPLE);
    let prepared = prepare(&core);
    let object = emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
        },
    )
    .expect("emit");
    assert!(object.starts_with(b"\x7fELF"));
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
    assert!(std::env::var_os("EMELA_LLVM_DUMP").is_some());
}

/// The generated object has no external `em_nrt_*` calls, and the LLVM IR carries `constant`
/// globals, proper alignment, `inbounds` GEPs and function attributes.
#[test]
fn direct_emit_verifier_dump_and_relocations() {
    if std::env::var_os("DUMP_IR").is_some() {
        let path = std::env::var("DUMP_IR").unwrap();
        let src = std::fs::read_to_string(programs_dir().join(format!(
            "{}.emel",
            std::env::var("DEBUG_PROG").unwrap_or_else(|_| "array".into())
        )))
        .unwrap();
        let core = to_core(&src);
        let prepared = prepare(&core);
        let _ = emit(
            &prepared.lir,
            &prepared.entry,
            &prepared.scheduler,
            &EmitOptions {
                opt: OptLevel::Default,
            },
        );
        std::fs::write(path, "done").unwrap();
        return;
    }
    let core = to_core(IR_SAMPLE);
    let prepared = prepare(&core);
    for opt in [
        OptLevel::None,
        OptLevel::Less,
        OptLevel::Default,
        OptLevel::Aggressive,
    ] {
        let object = emit(
            &prepared.lir,
            &prepared.entry,
            &prepared.scheduler,
            &EmitOptions { opt },
        )
        .expect("emit succeeds and LLVM verifies before and after passes");
        assert!(object.starts_with(b"\x7fELF"));
        let dir = test_dir().join(format!("obj-{opt:?}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let obj = dir.join("program.o");
        std::fs::write(&obj, &object).unwrap();
        let dump = Command::new("objdump")
            .arg("-dr")
            .arg(&obj)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&dump.stdout);
        assert!(
            !text.contains("em_nrt_"),
            "{opt:?}: external shim call remains in object:\n{}",
            text.lines()
                .filter(|l| l.contains("em_nrt_"))
                .collect::<Vec<_>>()
                .join("\n")
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }
    let dump = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg("dump_ir_child")
        .arg("--ignored")
        .arg("--nocapture")
        .env("EMELA_LLVM_DUMP_PRE", "1")
        .env("EMELA_LLVM_DUMP", "1")
        .output()
        .unwrap();
    assert!(
        dump.status.success(),
        "{}",
        String::from_utf8_lossy(&dump.stderr)
    );
    let ir = String::from_utf8_lossy(&dump.stderr);
    assert!(ir.contains("constant"), "expected constant globals");
    assert!(ir.contains("align 8"), "expected 8-byte alignment");
    assert!(
        ir.contains("getelementptr inbounds"),
        "expected inbounds GEP"
    );
    assert!(ir.contains("nounwind"), "expected nounwind attribute");
    assert!(ir.contains("noalias"), "expected noalias attribute");
    assert!(!ir.contains("em_nrt_"), "no em_nrt_* symbol in IR");
}
