//! End-to-end tests of the direct LIR → LLVM backend.
//!
//! Every program of `crates/emela-codegen-c/tests/programs/*.emel` is compiled from lowered Core
//! IR through the shared `emela_lir::prepare` pipeline into an ELF object and linked with the
//! fixed C runtime, its bundled/host C files and the test helper. Its exit status, stdout and
//! stderr are compared with the corpus `.expected` at both `OptLevel::None` and
//! `OptLevel::Default`, with `EMELA_LEAK_CHECK=1`.

use std::collections::HashMap;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

use emela_codegen_llvm::{
    AllocGuard, EmitOptions, Entry, LlvmOutput, MetadataMode, OptLevel, compile_with,
    compile_with_options, emit, emit_bitcode, emit_output,
};
use emela_core::Roots;

#[path = "../../emela-core/tests/support/mod.rs"]
mod support;

const HELPER: &str = r#"#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "emela.h"
void emela_test_print(const char *s) { puts(s); }
char *emela_test_nul_host_string(const char *s) { (void)s; abort(); }
em_bytes emela_test_nul_host_bytes(const char *s) { (void)s; abort(); }
void *emela_test_nul_host_handle(const char *s) { (void)s; abort(); }
char *emela_test_identity_string(const char *s) {
  size_t n = strlen(s);
  char *r = malloc(n + 1);
  memcpy(r, s, n + 1);
  return r;
}
bool emela_test_host_not(bool b) { return !b; }
int32_t emela_test_host_bytes_len(const uint8_t *data, size_t len) {
  return (int32_t)(data == NULL ? -1 : len);
}
em_bytes emela_test_host_bytes(const uint8_t *data, size_t len) {
  em_bytes r = {NULL, len};
  if (len > 0) {
    r.data = malloc(len);
    memcpy(r.data, data, len);
  }
  return r;
}
void *emela_test_host_new(void) { return (void *)(uintptr_t)0x1234; }
int32_t emela_test_host_is(void *h) { return h == (void *)(uintptr_t)0x1234; }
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
fn write_runtime_sources(dir: &Path) {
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
}

fn compile_c(dir: &Path, src: &str, obj: &str, extra: &[&str]) {
    let mut cmd = Command::new("cc");
    cmd.args([
        "-std=c11",
        "-fno-strict-aliasing",
        "-pthread",
        "-O1",
        "-I.",
        "-c",
    ]);
    cmd.args(extra);
    let out = cmd
        .arg(src)
        .arg("-o")
        .arg(obj)
        .current_dir(dir)
        .output()
        .expect("start cc");
    assert!(
        out.status.success(),
        "cc failed on {src}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn shared_objects() -> &'static (PathBuf, PathBuf) {
    static SHARED: OnceLock<(PathBuf, PathBuf)> = OnceLock::new();
    SHARED.get_or_init(|| {
        let dir = test_dir();
        write_runtime_sources(&dir);
        compile_c(&dir, emela_runtime_c::RUNTIME_C_FILE, "runtime.o", &[]);
        compile_c(&dir, "helper.c", "helper.o", &[]);
        (dir.join("runtime.o"), dir.join("helper.o"))
    })
}

/// The fixed runtime compiled as a measurement build (`-DEMELA_ALLOC_STATS`).
fn shared_stats_object() -> &'static PathBuf {
    static STATS: OnceLock<PathBuf> = OnceLock::new();
    STATS.get_or_init(|| {
        shared_objects();
        let dir = test_dir();
        compile_c(
            &dir,
            emela_runtime_c::RUNTIME_C_FILE,
            "runtime_stats.o",
            &["-DEMELA_ALLOC_STATS"],
        );
        dir.join("runtime_stats.o")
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
    let out = emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt,
            ..Default::default()
        },
    )
    .unwrap_or_else(|e| panic!("emit_output ({opt:?}) failed: {e}"));
    LlvmOutput {
        bundled: base.bundled.clone(),
        host_files: base.host_files.clone(),
        ..out
    }
}

struct RunResult {
    code: i32,
    stdout: String,
    stderr: String,
}

/// Links `out` and runs it with `EMELA_LEAK_CHECK=1` in a private directory that is removed.
fn link_and_run(name: &str, out: &LlvmOutput) -> RunResult {
    link_and_run_sources(name, out, &[])
}

/// [`link_and_run`] with extra C sources linked into the program (for export drivers).
fn link_and_run_sources(name: &str, out: &LlvmOutput, extra: &[(&str, &str)]) -> RunResult {
    link_and_run_with_runtime(name, out, extra, &shared_objects().0)
}

/// [`link_and_run_sources`] with the given runtime object file.
fn link_and_run_with_runtime(
    name: &str,
    out: &LlvmOutput,
    extra: &[(&str, &str)],
    runtime_obj: &Path,
) -> RunResult {
    static LINK: Mutex<()> = Mutex::new(());
    let _guard = LINK.lock().unwrap();
    let (_, helper_obj) = shared_objects();
    let dir = test_dir().join(format!("{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("program.o"), &out.object).unwrap();
    let mut sources: Vec<String> = Vec::new();
    for (i, (file, contents)) in extra.iter().enumerate() {
        let target = dir.join(format!("extra{i}_{file}"));
        std::fs::write(&target, contents).unwrap();
        sources.push(target.to_string_lossy().into_owned());
    }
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
    cmd.arg(runtime_obj).arg(&helper_obj).arg("-lm");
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
    // Drain both pipes while the child runs: its output can exceed the pipe buffer (8192 bytes
    // in this environment), which would otherwise block the child before it exits.
    let pipe = |pipe: Option<Box<dyn Read + Send>>| {
        std::thread::spawn(move || {
            let mut buf = Vec::new();
            pipe.unwrap().read_to_end(&mut buf).unwrap();
            buf
        })
    };
    let stdout = pipe(
        child
            .stdout
            .take()
            .map(|p| Box::new(p) as Box<dyn Read + Send>),
    );
    let stderr = pipe(
        child
            .stderr
            .take()
            .map(|p| Box::new(p) as Box<dyn Read + Send>),
    );
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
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
    let stdout = stdout.join().unwrap();
    let stderr = stderr.join().unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    RunResult {
        code: status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&stdout).into_owned(),
        stderr: String::from_utf8_lossy(&stderr).into_owned(),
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
            ..Default::default()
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
            &EmitOptions {
                opt,
                ..Default::default()
            },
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

/// The pre-optimisation IR of an `Array.set` on a scalar array uses the in-place fast path helper
/// (`emela_rt_array_owned_at`), not only the external `em_array_set` call.
const ARRAY_SET_SAMPLE: &str = r##"
import Std.Array.{Array}

@external(js, "console.log")
@external(c, "emela_test_print")
pure fn print(s: String) -> ()

@external(c, "emela_test_half32")
pure fn half32(n: UInt) -> UInt

fn put(a: Array[Int], i: Int, v: Int) -> Array[Int] {
  Array.set(a, i, v)
}

fn main() {
  i = Int64.to_int(UInt.to_int64(half32(2)))
  v = Int64.to_int(UInt.to_int64(half32(84)))
  a = put(Array.from_list([1, 2, 3]), i, v)
  print("#{Option.or(Array.get(a, 1), 0)}")
}
"##;

#[test]
#[ignore = "invoked as a subprocess by array_set_uses_the_owned_fast_path"]
fn array_set_ir_child() {
    let core = to_core(ARRAY_SET_SAMPLE);
    let prepared = prepare(&core);
    emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
            ..Default::default()
        },
    )
    .expect("emit");
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
}

#[test]
fn array_set_uses_the_owned_fast_path() {
    let dump = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg("array_set_ir_child")
        .arg("--ignored")
        .arg("--nocapture")
        .env("EMELA_LLVM_DUMP_PRE", "1")
        .output()
        .unwrap();
    assert!(
        dump.status.success(),
        "{}",
        String::from_utf8_lossy(&dump.stderr)
    );
    let ir = String::from_utf8_lossy(&dump.stderr);
    assert!(
        ir.contains("@emela_rt_array_owned_at") && ir.contains("call i32 @emela_rt_array_owned_at"),
        "the ArraySet fast path was not emitted:\n{}",
        ir.lines()
            .filter(|l| l.contains("array_"))
            .collect::<Vec<_>>()
            .join("\n")
    );
}

const EXPORT_SAMPLE: &str = r##"
import Std.Bytes.{Bytes}

@external
type Handle

@export(c, "add")
@export(c, "add_again")
fn add(a: Int, b: Int) -> Int { a + b }

@export(c, "greet")
fn greet(name: String) -> String { "hello, #{name}" }

@export(c, "concat_two")
fn concat_two(a: String, b: String) -> String { "#{a}/#{b}" }

@export(c, "is_even")
fn is_even(n: Int) -> Bool { n % 2 == 0 }

@export(c, "invert")
fn invert(b: Bool) -> Bool { !b }

@export(c, "widen")
fn widen(n: Int) -> Int64 { Int64.from_int(n) }

@export(c, "half")
fn half(x: Float) -> Float { x / 2.0 }

@export(c, "next_word")
fn next_word(n: UInt) -> UInt { n + 1 }

@export(c, "next_byte")
fn next_byte(n: UInt8) -> UInt8 { n + 1 }

@export(c, "halve_long")
fn halve_long(n: UInt64) -> UInt64 { n / 2 }

@export(c, "keep")
fn keep(h: Handle) -> Handle { h }

@export(c, "bytes_twice")
fn bytes_twice(b: Bytes) -> Bytes { Bytes.append(b, b) }

@export(c, "bytes_size")
fn bytes_size(b: Bytes) -> Int { Bytes.size(b) }

@export(c, "bytes_empty")
fn bytes_empty() -> Bytes { Bytes.empty() }

@export(c, "tick")
fn tick() -> () {
  dbg("tick")
  ()
}

fn main() {}
"##;

const EXPORT_DRIVER: &str = r#"#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "emela.h"

int32_t add(int32_t a, int32_t b);
int32_t add_again(int32_t a, int32_t b);
char *greet(const char *name);
char *concat_two(const char *a, const char *b);
bool is_even(int32_t n);
bool invert(bool b);
int64_t widen(int32_t n);
double half(double x);
uint32_t next_word(uint32_t n);
uint8_t next_byte(uint8_t n);
uint64_t halve_long(uint64_t n);
void *keep(void *h);
int32_t bytes_size(const uint8_t *data, size_t len);
em_bytes bytes_twice(const uint8_t *data, size_t len);
em_bytes bytes_empty(void);
void tick(void);

__attribute__((constructor)) static void before_main(void) {
  printf("%d %d\n", add(2, 3), add_again(4, 5));
  char *s = greet("c\xff");
  printf("%s\n", s);
  free(s);
  char *t = concat_two("a", "b");
  printf("%s\n", t);
  free(t);
  int x = 7;
  printf("%d %d %d %.1f %lld %d\n", is_even(3), is_even(4), invert(true),
         half(3.0), (long long)widen(3), keep(&x) == &x);
  printf("%lu %u %llu\n", (unsigned long)next_word(4294967294u),
         (unsigned)next_byte(255), (unsigned long long)halve_long(18446744073709551615ull));
  uint8_t b[] = {1, 2, 0};
  em_bytes r = bytes_twice(b, 3);
  for (size_t i = 0; i < r.len; i++) printf("%02x", r.data[i]);
  printf("\n");
  free(r.data);
  printf("%d %d\n", bytes_size(b, 3), bytes_size(NULL, 0));
  em_bytes e = bytes_empty();
  printf("%d %d\n", (int)e.len, e.data == NULL);
  fflush(stdout);
  tick();
}
"#;

const EXPORT_NULL_DRIVER: &str = r#"#include <stdint.h>
#include <stdio.h>
#include "emela.h"
char *concat_two(const char *a, const char *b);
__attribute__((constructor)) static void before_main(void) {
  concat_two("a", NULL);
}
"#;

#[test]
fn exported_functions_across_the_c_boundary() {
    let core = to_core(EXPORT_SAMPLE);
    let out = compile_with(&core, &Entry::Main, true).unwrap();
    let got = link_and_run_sources("llvm-export", &out, &[("driver.c", EXPORT_DRIVER)]);
    assert_eq!(got.code, 0, "stderr: {}", got.stderr);
    assert_eq!(
        got.stdout,
        "5 9\nhello, c\u{fffd}\na/b\n0 1 0 1.5 3 1\n4294967295 0 9223372036854775807\n010200010200\n3 0\n0 1\n"
    );
    assert_eq!(got.stderr, "\"tick\"\n");

    let got = link_and_run_sources(
        "llvm-export-null",
        &out,
        &[("driver.c", EXPORT_NULL_DRIVER)],
    );
    assert_eq!(
        got.code, 101,
        "stdout: {} stderr: {}",
        got.stdout, got.stderr
    );
    assert_eq!(
        got.stderr,
        "defect: exported function `concat_two` was given NULL\n"
    );
}

const EXTERNAL_NUL_SAMPLE: &str = r#"
import Std.Bytes.{Bytes}

@external
type Handle

@external(c, "emela_test_nul_host_string")
pure fn host_string(s: String) -> String

@external(c, "emela_test_nul_host_bytes")
pure fn host_bytes(s: String) -> Bytes

@external(c, "emela_test_nul_host_handle")
pure fn host_handle(s: String) -> Handle

fn which(k: Int) -> () {
  s = Option.or(String.from_code_point(0), "")
  if k == 0 {
    _ = host_string(s)
  } else if k == 1 {
    _ = host_bytes(s)
  } else {
    _ = host_handle(s)
  }
}

fn main() { which(WHICH) }
"#;

#[test]
fn external_string_with_nul_defects_without_converting_a_result() {
    for (k, msg) in [(0, "String"), (1, "Bytes"), (2, "Handle")] {
        let src = EXTERNAL_NUL_SAMPLE.replace("WHICH", &k.to_string());
        let core = to_core(&src);
        let out = compile_with(&core, &Entry::Main, true).unwrap();
        let got = link_and_run(&format!("llvm-nul-{msg}"), &out);
        assert_eq!(
            got.code, 101,
            "{msg}: stdout: {} stderr: {}",
            got.stdout, got.stderr
        );
        assert_eq!(got.stderr, "defect: a string passed to C contains U+0000\n");
    }
}

const TESTS_SAMPLE: &str = r#"
@external(c, "emela_test_print")
pure fn print(s: String) -> ()

@test
fn one() { print("one") }

@test
fn two() { panic("boom") }
"#;

#[test]
fn test_runner_protocol_and_entry_tests() {
    let core = support::lower_all(TESTS_SAMPLE, "c");
    let find = |name: &str| {
        core.functions
            .iter()
            .find(|(_, f)| f.name == name)
            .map(|(id, _)| id)
            .unwrap_or_else(|| panic!("missing test fn {name}"))
    };
    let tests = vec![
        emela_codegen_llvm::TestEntry {
            name: "one".into(),
            function: find("one"),
        },
        emela_codegen_llvm::TestEntry {
            name: "two".into(),
            function: find("two"),
        },
    ];
    let entry = Entry::Tests(tests);
    let out = compile_with(&core, &entry, true).unwrap();
    let got = link_and_run("llvm-tests", &out);
    assert_eq!(got.code, 0, "stderr: {}", got.stderr);
    assert!(
        !got.stdout.contains("\"event\":\"start\""),
        "a build without profiling must not write the start event: {}",
        got.stdout
    );
    assert!(got.stdout.contains("one\n"), "{}", got.stdout);
    assert!(
        got.stdout.contains("\"name\":\"one\",\"outcome\":\"ok\""),
        "{}",
        got.stdout
    );
    assert!(
        got.stdout
            .contains("\"name\":\"two\",\"outcome\":\"defect\""),
        "{}",
        got.stdout
    );
    assert!(got.stdout.contains("\"event\":\"done\""), "{}", got.stdout);
    assert_eq!(got.stderr, "");
}

/// A test runner built with profiling writes `em_test_start`, while an ordinary build does not,
/// matching the C emitter (`[cmd.profile]`).
#[test]
fn test_main_emits_start_only_when_profiling() {
    let core = support::lower_all(TESTS_SAMPLE, "c");
    let find = |name: &str| {
        core.functions
            .iter()
            .find(|(_, f)| f.name == name)
            .map(|(id, _)| id)
            .unwrap_or_else(|| panic!("missing test fn {name}"))
    };
    let entry = Entry::Tests(vec![
        emela_codegen_llvm::TestEntry {
            name: "one".into(),
            function: find("one"),
        },
        emela_codegen_llvm::TestEntry {
            name: "two".into(),
            function: find("two"),
        },
    ]);
    let options = |profiling| EmitOptions {
        opt: OptLevel::None,
        profiling,
        ..Default::default()
    };
    let plain = compile_with_options(
        &core,
        &entry,
        true,
        emela_lir::opt::Options::default(),
        options(false),
    )
    .unwrap();
    assert!(plain.symbols.is_empty());
    let plain_ir = parse_bitcode_ir(&plain.bitcode);
    assert!(
        !plain_ir.contains("@em_test_start"),
        "ordinary test build calls em_test_start:\n{plain_ir}"
    );
    let got = link_and_run("llvm-tests-plain", &plain);
    assert!(
        !got.stdout.contains("\"event\":\"start\""),
        "{}",
        got.stdout
    );

    let profiling = compile_with_options(
        &core,
        &entry,
        true,
        emela_lir::opt::Options::default(),
        options(true),
    )
    .unwrap();
    let profiling_ir = parse_bitcode_ir(&profiling.bitcode);
    assert!(
        profiling_ir.contains("call void @em_test_start"),
        "profiling test build does not call em_test_start:\n{profiling_ir}"
    );
    assert!(
        profiling_ir.contains("@Main.one$entry") || profiling_ir.contains("@\"Main.one$entry\""),
        "test entry thunk does not have its profiling symbol:\n{profiling_ir}"
    );
    let got = link_and_run("llvm-tests-profiling", &profiling);
    assert!(got.stdout.contains("\"event\":\"start\""), "{}", got.stdout);
}

const PROFILING_SAMPLE: &str = r##"
@external(c, "emela_test_print")
pure fn print(s: String) -> ()

const LIMIT = 3 * 7

@export(c, "answer")
fn answer() -> Int { LIMIT }

fn fib(n: Int) -> Int {
  if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}

fn main() {
  print("#{fib(6) + answer()}")
}
"##;

fn c_function_name(index: usize, name: &str) -> String {
    let mut out = format!("e{index}_");
    for c in name.chars().take(48) {
        out.push(if c.is_ascii_alphanumeric() { c } else { '_' });
    }
    out
}

fn expected_symbols(
    lir: &emela_lir::Module,
    entry: &emela_lir::prepare::Run,
) -> Vec<emela_lir::Symbol> {
    use emela_lir::{Stmt, Symbols};
    let is_machine = |f: &emela_lir::Function| {
        f.suspends
            && f.body.is_some()
            && f.stmts.iter().any(|(_, s)| {
                matches!(
                    s,
                    Stmt::Let {
                        on_suspend: Some(_),
                        ..
                    }
                )
            })
    };
    let names: Vec<String> = lir
        .functions
        .iter()
        .enumerate()
        .map(|(i, (_, f))| c_function_name(i, &f.name))
        .collect();
    let mut symbols = Symbols::default();
    for (i, (_, f)) in lir.functions.iter().enumerate() {
        let base = &names[i];
        let machine = is_machine(f);
        if f.constant {
            symbols.add(f, format!("{base}_init"), "init", false);
        }
        symbols.add(f, base.clone(), "", f.constant || machine);
        if machine {
            symbols.add(f, format!("{base}_sm"), "sm", false);
            symbols.add(f, format!("{base}_resume"), "resume", true);
        }
    }
    let entry_thunk = |symbols: &mut Symbols, lid: &emela_lir::FnId| {
        let index = u32::from((*lid).into_raw()) as usize;
        symbols.add(
            &lir.functions[*lid],
            format!("{}_entry", names[index]),
            "entry",
            true,
        );
    };
    match entry {
        emela_lir::prepare::Run::Main(main, exports) => {
            for (lid, _) in exports {
                let index = u32::from((*lid).into_raw()) as usize;
                symbols.add(
                    &lir.functions[*lid],
                    format!("{}_xthunk", names[index]),
                    "xthunk",
                    true,
                );
            }
            if let Some(lid) = main {
                entry_thunk(&mut symbols, lid);
            }
        }
        emela_lir::prepare::Run::Tests(tests) => {
            for (_, lid) in tests {
                entry_thunk(&mut symbols, lid);
            }
        }
    }
    symbols.finish()
}

/// A profiling build names every emitted function after the Emela function and its role, as the C
/// emitter does, and gives every definition the frame-pointer attribute. A build without profiling
/// keeps the plain LLVM names and has no symbols or frame-pointer attribute.
#[test]
fn profiling_symbols_and_frame_pointers() {
    let core = support::try_lower_for(
        &[("main.emel", PROFILING_SAMPLE)],
        Roots::Exported,
        "c",
        false,
    )
    .unwrap_or_else(|e| panic!("lowering failed: {e:#?}"));
    let prepared = emela_lir::prepare::prepare_with_check(
        &core,
        &Entry::Main,
        emela_lir::prepare::Options {
            optimize: false,
            ..Default::default()
        },
        emela_runtime_c::check::unsupported,
    )
    .unwrap();
    let profiling = emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::None,
            profiling: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(profiling.object.starts_with(b"\x7fELF"));
    assert!(profiling.bitcode.starts_with(b"BC\xc0\xde"));
    let expected = expected_symbols(&prepared.lir, &prepared.entry);
    assert!(!expected.is_empty());
    assert_eq!(profiling.symbols, expected);

    let by_symbol = |symbol: &str| {
        profiling
            .symbols
            .iter()
            .find(|s| s.symbol == symbol)
            .unwrap_or_else(|| panic!("no symbol {symbol} in {:#?}", profiling.symbols))
    };
    let fib = by_symbol("Main.fib");
    assert_eq!(fib.path, "Main.fib");
    assert!(!fib.wrapper);
    assert_eq!(fib.location.as_deref(), Some("src/main.emel:10"));
    assert!(fib.c_name.starts_with("e"));
    assert_ne!(fib.c_name, fib.symbol);

    let limit = by_symbol("Main.LIMIT");
    assert!(limit.wrapper, "the const primary is a wrapper: {limit:?}");
    let init = by_symbol("Main.LIMIT$init");
    assert!(!init.wrapper, "the const init is not a wrapper: {init:?}");
    assert!(init.c_name.ends_with("_init"), "{init:?}");
    assert_eq!(init.path, "Main.LIMIT");

    let answer = by_symbol("Main.answer");
    assert!(!answer.wrapper);
    let xthunk = by_symbol("Main.answer$xthunk");
    assert!(xthunk.wrapper);
    assert!(xthunk.c_name.ends_with("_xthunk"), "{xthunk:?}");
    let entry = by_symbol("Main.main$entry");
    assert!(entry.wrapper);
    assert!(entry.c_name.ends_with("_entry"), "{entry:?}");
    let xthunk_index = profiling
        .symbols
        .iter()
        .position(|s| s.symbol == "Main.answer$xthunk")
        .unwrap();
    let entry_index = profiling
        .symbols
        .iter()
        .position(|s| s.symbol == "Main.main$entry")
        .unwrap();
    assert!(
        xthunk_index < entry_index,
        "export thunks come before the entry thunk, as in the C emitter"
    );

    let ir = parse_bitcode_ir(&profiling.bitcode);
    let has_function =
        |symbol: &str| ir.contains(&format!("@{symbol}")) || ir.contains(&format!("@\"{symbol}\""));
    for symbol in [
        "Main.fib",
        "Main.LIMIT",
        "Main.LIMIT$init",
        "Main.answer",
        "Main.answer$xthunk",
        "Main.main",
        "Main.main$entry",
    ] {
        assert!(has_function(symbol), "missing @{symbol} in:\n{ir}");
    }
    let groups: HashMap<String, String> = ir
        .lines()
        .filter_map(|line| line.strip_prefix("attributes "))
        .filter_map(|line| line.split_once(" = "))
        .map(|(group, attrs)| (group.to_owned(), attrs.to_owned()))
        .collect();
    let defines: Vec<&str> = ir
        .lines()
        .filter(|line| line.starts_with("define "))
        .collect();
    assert!(!defines.is_empty());
    for define in &defines {
        let has_attr = define.contains("\"frame-pointer\"=\"all\"")
            || define
                .split_whitespace()
                .find(|word| word.starts_with('#'))
                .and_then(|group| groups.get(group))
                .is_some_and(|attrs| attrs.contains("\"frame-pointer\"=\"all\""));
        assert!(
            has_attr,
            "definition without the frame-pointer attribute: {define}"
        );
    }

    let plain = emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::None,
            profiling: false,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(plain.symbols.is_empty());
    let plain_ir = parse_bitcode_ir(&plain.bitcode);
    assert!(!plain_ir.contains("\"frame-pointer\""), "{plain_ir}");
    assert!(!plain_ir.contains("@Main.fib"), "{plain_ir}");
    assert!(!plain_ir.contains("@Main.main$entry"), "{plain_ir}");
    assert!(!plain_ir.contains("@\"Main.main$entry\""), "{plain_ir}");

    let optimized = emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
            profiling: true,
            ..Default::default()
        },
    )
    .unwrap();
    let optimized_ir = parse_bitcode_ir(&optimized.bitcode);
    assert!(
        optimized_ir.contains("\"frame-pointer\"=\"all\""),
        "{optimized_ir}"
    );
    assert!(optimized_ir.contains("noinline"), "{optimized_ir}");
    assert!(
        optimized_ir.contains("@Main.fib") || optimized_ir.contains("@\"Main.fib\""),
        "{optimized_ir}"
    );
}

const SUSPEND_PROFILING_SAMPLE: &str = r#"
@external(c, "emela_test_never")
suspend fn never() -> ()

effect Host {
  suspend fn wait() -> ()
}

handler HostImpl: Host {
  fn wait() { never() }
}

fn main() {
  with HostImpl {
    h <- Host
    h.wait()
  }
}
"#;

/// A state machine gets the `sm` and `resume` symbols with the C emitter's roles and wrapper
/// flags, and its primary function is a wrapper too.
#[test]
fn profiling_symbols_include_state_machine_roles() {
    let core = support::try_lower_for(
        &[("main.emel", SUSPEND_PROFILING_SAMPLE)],
        Roots::Exported,
        "c",
        false,
    )
    .unwrap_or_else(|e| panic!("lowering failed: {e:#?}"));
    let prepared = emela_lir::prepare::prepare_with_check(
        &core,
        &Entry::Main,
        emela_lir::prepare::Options {
            optimize: false,
            ..Default::default()
        },
        emela_runtime_c::check::unsupported,
    )
    .unwrap();
    let out = emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::None,
            profiling: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        out.symbols,
        expected_symbols(&prepared.lir, &prepared.entry)
    );
    let by_symbol = |symbol: &str| {
        out.symbols
            .iter()
            .find(|s| s.symbol == symbol)
            .unwrap_or_else(|| panic!("no symbol {symbol}"))
    };
    let primary = by_symbol("Main.main");
    assert!(primary.wrapper, "a state machine's primary is a wrapper");
    let sm = by_symbol("Main.main$sm");
    assert_eq!(sm.path, "Main.main");
    assert!(!sm.wrapper);
    assert!(sm.c_name.ends_with("_sm"), "{sm:?}");
    let resume = by_symbol("Main.main$resume");
    assert_eq!(resume.path, "Main.main");
    assert!(resume.wrapper);
    assert!(resume.c_name.ends_with("_resume"), "{resume:?}");
    let ir = parse_bitcode_ir(&out.bitcode);
    assert!(
        ir.contains("@Main.main$sm") || ir.contains("@\"Main.main$sm\""),
        "{ir}"
    );
}

const EXTERNAL_HOST_SAMPLE: &str = r##"
import Std.Bytes.{Bytes}

@external
type Handle

@external(c, "emela_test_print")
pure fn print(s: String) -> ()

@external(c, "emela_test_host_not")
pure fn host_not(b: Bool) -> Bool

@external(c, "emela_test_host_bytes_len")
pure fn host_len(b: Bytes) -> Int

@external(c, "emela_test_host_bytes")
pure fn host_bytes(b: Bytes) -> Bytes

@external(c, "emela_test_host_new")
pure fn host_new() -> Handle

@external(c, "emela_test_host_is")
pure fn host_is(h: Handle) -> Int

fn main() {
  b = Bytes.hex("010203")
  c = host_bytes(b)
  print("#{host_not(True)} #{host_len(b)} #{Bytes.size(c)} #{host_is(host_new())}")
}
"##;

#[test]
fn external_host_boundary_types_round_trip() {
    let core = to_core(EXTERNAL_HOST_SAMPLE);
    let out = compile_with(&core, &Entry::Main, true).unwrap();
    let got = link_and_run("llvm-host-boundary", &out);
    assert_eq!(got.code, 0, "stderr: {}", got.stderr);
    assert_eq!(got.stdout, "False 3 3 1\n");
    assert_eq!(got.stderr, "");
}

#[test]
fn compile_with_options_honors_the_opt_level() {
    let core = to_core(IR_SAMPLE);
    for opt in [OptLevel::None, OptLevel::Default] {
        let out = emela_codegen_llvm::compile_with_options(
            &core,
            &Entry::Main,
            true,
            emela_lir::opt::Options::default(),
            EmitOptions {
                opt,
                ..Default::default()
            },
        )
        .expect("compile_with_options");
        assert!(out.object.starts_with(b"\x7fELF"));
    }
}

const CONCAT_STACK_SAMPLE: &str = r##"
@external(c, "emela_test_print")
pure fn print(s: String) -> ()

@external(c, "emela_test_identity_string")
pure fn identity(s: String) -> String

fn join(a: String, b: String, c: String) -> String {
  "#{a}/#{b}/#{c}"
}

fn main() {
  a = identity("x")
  print(join(a, a, a))
}
"##;

#[test]
#[ignore = "invoked as a subprocess by concatenation_uses_a_stack_slot"]
fn concat_ir_child() {
    let core = to_core(CONCAT_STACK_SAMPLE);
    let prepared = prepare(&core);
    emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
            ..Default::default()
        },
    )
    .expect("emit");
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
}

/// `RuntimeOp::Concat` reserves a stack slot in the function's entry block and passes it to
/// `em_string_concat`; it does not allocate and drop a temporary heap array.
#[test]
fn concatenation_uses_a_stack_slot() {
    let dump = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg("concat_ir_child")
        .arg("--ignored")
        .arg("--nocapture")
        .env("EMELA_LLVM_DUMP_PRE", "1")
        .output()
        .unwrap();
    assert!(
        dump.status.success(),
        "{}",
        String::from_utf8_lossy(&dump.stderr)
    );
    let ir = String::from_utf8_lossy(&dump.stderr);
    let call = ir
        .find("call ptr @em_string_concat")
        .expect("a concat call");
    let start = ir[..call].rfind("define ").expect("the concat function");
    let rest = &ir[start..];
    let end = rest.find("\n}\n").expect("end of the concat function") + 3;
    let body = &rest[..end];
    assert!(
        body.contains("alloca ["),
        "no stack slot in the concat function:\n{body}"
    );
    assert!(
        !body.contains("@emela_rt_alloc") && !body.contains("@emela_rt_drop_block"),
        "concat still allocates a temporary heap array:\n{body}"
    );
    let lines: Vec<&str> = body.lines().collect();
    let alloca_line = lines
        .iter()
        .position(|line| line.contains("alloca ["))
        .expect("the concat alloca line");
    let first_branch = lines
        .iter()
        .position(|line| line.trim_start().starts_with("br "))
        .expect("a branch in the concat function");
    assert!(
        alloca_line < first_branch,
        "the concat alloca is not placed at the start of the entry block:\n{body}"
    );
}

const ALLOC_STATS_SAMPLE: &str = r##"
@external(c, "emela_test_print")
pure fn print(s: String) -> ()

@external(c, "emela_test_identity_string")
pure fn identity(s: String) -> String

@external(c, "emela_test_half32")
pure fn half32(n: UInt) -> UInt

fn go(i: Int, acc: Int, a: String, b: String, c: String) -> Int {
  if i == 0 {
    acc
  } else {
    s = "#{a}#{b}#{c}"
    go(i - 1, acc + String.byte_size(s), a, b, c)
  }
}

fn main() {
  n = Int64.to_int(UInt.to_int64(half32(20)))
  a = identity("é")
  b = identity("a")
  c = identity("b")
  print(Int.to_string(go(n, 0, a, b, c)))
  xs = List.map([n, n + 1, n + 2], |x| x + 1)
  print(Int.to_string(List.fold(xs, 0, |acc, x| acc + x)))
}
"##;

/// A `-DEMELA_ALLOC_STATS` runtime reports every allocation made by the emitted code, including
/// the allocations of the `emela_rt_alloc` fast path, and a concat allocates only its result
/// String (no `concat` temporary object).
#[test]
fn measurement_build_reports_fast_path_and_concat_allocations() {
    let core = to_core(ALLOC_STATS_SAMPLE);
    // The measurement runtime's guards are non-zero: the shims must keep reading them.
    let out = compile_with_options(
        &core,
        &Entry::Main,
        true,
        emela_lir::opt::Options::default(),
        EmitOptions {
            opt: OptLevel::Default,
            alloc_guard: AllocGuard::Runtime,
            profiling: false,
            ..Default::default()
        },
    )
    .unwrap();
    let got = link_and_run_with_runtime("llvm-alloc-stats", &out, &[], shared_stats_object());
    assert_eq!(
        got.code, 0,
        "stdout: {}\nstderr: {}",
        got.stdout, got.stderr
    );
    assert_eq!(got.stdout, "40\n36\n");
    let mut lines: Vec<&str> = got.stderr.lines().collect();
    let total: u64 = lines
        .pop()
        .unwrap_or_else(|| panic!("a total line in {:?}", got.stderr))
        .strip_prefix("emela-alloc-total ")
        .expect("the total last")
        .parse()
        .expect("a total");
    let mut counts = Vec::new();
    for line in &lines {
        let rest = line
            .strip_prefix("emela-alloc ")
            .unwrap_or_else(|| panic!("unexpected stderr line {line:?}"));
        let (name, count) = rest.rsplit_once(' ').expect("a name and a count");
        counts.push((name.to_owned(), count.parse::<u64>().expect("a count")));
    }
    assert_eq!(total, counts.iter().map(|(_, n)| n).sum::<u64>());
    let count = |name: &str| {
        counts
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, count)| *count)
    };
    assert!(
        count("cons").is_some(),
        "fast-path cons allocations were not counted: {counts:?}"
    );
    assert!(
        count("String").is_some_and(|n| n >= 12),
        "expected the concat and Int.to_string allocations: {counts:?}"
    );
    assert_eq!(
        count("concat"),
        None,
        "concat must not allocate a temp object"
    );
}

const ARRAY_E2_SAMPLE: &str = r##"
import Std.Array.{Array}

@external(c, "emela_test_print")
pure fn print(s: String) -> ()

type Point(x: Int, y: Int)
type Mixed(n: Int, f: Float)
type Pair(left: Point, right: Point)
type Body(x: Float, y: Float, mass: Float)

fn step(b: Body) -> Body { Body(x: b.x + 1.0, y: b.y, mass: b.mass) }

fn point_at(points: Array[Point], i: Int) -> Point {
  Array.get(points, i) |> Option.or(Point(x: -1, y: -1))
}

fn body_at(bodies: Array[Body], i: Int) -> Body {
  Array.get(bodies, i) |> Option.or(Body(x: 0.0, y: 0.0, mass: 0.0))
}

fn dbg_int(n: Int) -> Int { n }

fn get_point(points: Array[Point], i: Int) -> Option[Point] {
  Array.get(points, i)
}

fn main() {
  points = Array.from_list([Point(x: 1, y: 2), Point(x: 3, y: 4), Point(x: 5, y: 6)])
  print("#{point_at(points, 1).x} #{point_at(points, 1).y}")
  points = Array.set(points, 0, Point(x: 10, y: 20))
  print("#{point_at(points, 0).x} #{point_at(points, 0).y}")
  print("#{Option.or(Array.get(points, 2), Point(x: 0, y: 0)).x}")
  print("#{Array.size(Array.slice(points, 1, 3))}")
  print("#{Array.size(Array.concat([points, Array.from_list([Point(x: 7, y: 8)])]))}")
  print("#{List.length(Array.to_list(points))}")
  p = Array.get(points, 1) match {
    Some(q) -> q
    None -> Point(x: -1, y: -1)
  }
  print("#{p.x} #{p.y}")
  g = Option.or(Array.get(points, 9), Point(x: 99, y: 100))
  print("#{g.x} #{g.y}")
  opt = get_point(points, 0)
  p0 = opt match {
    Some(q) -> q
    None -> Point(x: 0, y: 0)
  }
  print("#{p0.x} #{p0.y}")

  pairs = Array.from_list([(1, 2), (3, 4)])
  (a, b) = Array.get(pairs, 1) |> Option.or((0, 0))
  print("#{a} #{b}")

  line = Array.from_list([Pair(left: Point(x: 1, y: 2), right: Point(x: 3, y: 4))])
  l = Array.get(line, 0) |> Option.or(Pair(left: Point(x: 0, y: 0), right: Point(x: 0, y: 0)))
  print("#{l.left.x + l.right.y}")

  m = Array.from_list([Mixed(n: 7, f: 1.5), Mixed(n: 8, f: 2.5)])
  mm = Option.or(Array.get(m, 1), Mixed(n: 0, f: 0.0))
  print("#{mm.n} #{mm.f}")

  one = dbg_int(1)
  rep = Array.repeat(Body(x: 1.0, y: 2.0, mass: 3.0), one + 2)
  print("#{Array.size(rep)} #{body_at(rep, 2).mass}")

  made = Array.from_list(List.map(List.range(0, 4), |i| Point(x: i, y: i * 2)))
  print("#{point_at(made, 3).x} #{point_at(made, 3).y}")

  bodies = Array.from_list([Body(x: 0.0, y: 0.0, mass: 1.0), Body(x: 1.0, y: 1.0, mass: 2.0)])
  bodies = List.fold(List.range(0, 10), from: bodies, f: |bs, i| Array.set(bs, i % 2, step(body_at(bs, i % 2))))
  print("#{body_at(bodies, 0).x} #{body_at(bodies, 1).mass}")
}
"##;

#[test]
fn inline_array_elements_round_trip_and_agree_with_the_boxed_form() {
    let core = to_core(ARRAY_E2_SAMPLE);
    let out = compile_with(&core, &Entry::Main, true).unwrap();
    let expected =
        "3 4\n10 20\n5\n2\n4\n3\n3 4\n99 100\n10 20\n3 4\n5\n8 2.5\n3 3.0\n3 6\n5.0 2.0\n";
    for opt in [OptLevel::None, OptLevel::Default] {
        let out = match opt {
            OptLevel::Default => out.clone(),
            _ => {
                let prepared = prepare(&core);
                output_for(&prepared, &out, opt)
            }
        };
        let got = link_and_run(&format!("llvm-e2-{opt:?}"), &out);
        assert_eq!(got.code, 0, "{opt:?}: stderr: {}", got.stderr);
        assert_eq!(got.stdout, expected, "{opt:?}");
        assert_eq!(got.stderr, "", "{opt:?}");
    }
}

const ARRAY_E2_ALLOC_SAMPLE: &str = r##"
import Std.Array.{Array}

@external(c, "emela_test_print")
pure fn print(s: String) -> ()

@external(c, "emela_test_half32")
pure fn half32(n: UInt) -> UInt

type Body(x: Float, y: Float, mass: Float)

fn step(b: Body) -> Body { Body(x: b.x + 1.0, y: b.y, mass: b.mass) }

fn body_at(bodies: Array[Body], i: Int) -> Body {
  Array.get(bodies, i) |> Option.or(Body(x: 0.0, y: 0.0, mass: 0.0))
}

fn main() {
  n = Int64.to_int(UInt.to_int64(half32(200)))
  made = Array.from_list(List.map(List.range(0, n), |i| Body(x: Float.from_int(i), y: 0.0, mass: 1.0)))
  print("#{Array.size(made)}")
  bodies = Array.from_list([Body(x: 0.0, y: 0.0, mass: 1.0), Body(x: 1.0, y: 1.0, mass: 2.0)])
  m = Int64.to_int(UInt.to_int64(half32(2000)))
  moved = List.fold(List.range(0, m), from: bodies, f: |bs, i| {
    Array.set(bs, i % 2, step(body_at(bs, i % 2)))
  })
  print("#{Array.size(moved)} #{body_at(moved, 0).x} #{body_at(moved, 0).mass}")
}
"##;

#[test]
fn inline_array_elements_allocate_no_object_per_element() {
    let core = to_core(ARRAY_E2_ALLOC_SAMPLE);
    let out = compile_with(&core, &Entry::Main, true).unwrap();
    let got = link_and_run_with_runtime("llvm-e2-alloc", &out, &[], shared_stats_object());
    assert_eq!(
        got.code, 0,
        "stdout: {}\nstderr: {}",
        got.stdout, got.stderr
    );
    assert_eq!(got.stdout, "100\n2 500.0 1.0\n");
    let count = |name: &str| {
        got.stderr
            .lines()
            .find(|line| line.starts_with(&format!("emela-alloc {name} ")))
            .map(|line| line.rsplit_once(' ').unwrap().1.parse::<u64>().unwrap())
    };
    assert_eq!(
        count("Body"),
        Some(2),
        "only the two list-literal elements box; map_range, reads and set stay inline:\n{}",
        got.stderr
    );
    assert_eq!(count("tuple"), None, "no tuple is allocated");
    assert!(
        count("Array").is_some_and(|n| n <= 6),
        "arrays and copy-on-write copies only:\n{}",
        got.stderr
    );
}

const ARRAY_E2_IR_SAMPLE: &str = r##"
import Std.Array.{Array}

@external(c, "emela_test_print")
pure fn print(s: String) -> ()

@external(c, "emela_test_half32")
pure fn half32(n: UInt) -> UInt

type Point(x: Int, y: Int)
type Body(x: Float, y: Float, mass: Float)

fn body_at(bodies: Array[Body], i: Int) -> Body {
  Array.get(bodies, i) |> Option.or(Body(x: 0.0, y: 0.0, mass: 0.0))
}

fn over_x(opt: Option[Point], n: Int) -> Int {
  if n == 0 {
    p = opt match {
      Some(q) -> q
      None -> Point(x: -1, y: -1)
    }
    p.x * 100 + p.y
  } else {
    over_x(opt, n - 1)
  }
}

fn main() {
  n = Int64.to_int(UInt.to_int64(half32(20)))
  a = Array.from_list([Point(x: n, y: n + 1), Point(x: n + 2, y: n + 3)])
  print("#{over_x(Array.get(a, 1), 1)}")
  rep = Array.repeat(Point(x: n, y: n + 5), n)
  print("#{Array.size(rep)} #{Option.or(Array.get(rep, n - 1), Point(x: 0, y: 0)).x}")
  print("#{List.length(Array.to_list(a))}")
  a = Array.set(a, 0, Point(x: n + 1, y: n + 2))
  print("#{Option.or(Array.get(a, 0), Point(x: 0, y: 0)).y}")
  made = Array.from_list(List.map(List.range(0, n), |i| Point(x: i, y: i * 2)))
  print("#{Option.or(Array.get(made, n - 1), Point(x: 0, y: 0)).y}")
  bodies = Array.from_list([Body(x: 0.0, y: 0.0, mass: 1.0), Body(x: 1.0, y: 1.0, mass: 2.0)])
  print("#{body_at(bodies, 1).mass}")
}
"##;

#[test]
fn inline_array_elements_runtime_operations_agree() {
    let core = to_core(ARRAY_E2_IR_SAMPLE);
    let out = compile_with(&core, &Entry::Main, true).unwrap();
    let got = link_and_run("llvm-e2-ir-runtime", &out);
    assert_eq!(got.code, 0, "stderr: {}", got.stderr);
    assert_eq!(got.stdout, "1213\n10 10\n2\n12\n18\n2.0\n");
    assert_eq!(got.stderr, "");
}

#[test]
#[ignore = "invoked as a subprocess by inline_array_elements_use_the_shared_runtime_contract"]
fn array_e2_ir_child() {
    let core = to_core(ARRAY_E2_IR_SAMPLE);
    let prepared = emela_lir::prepare::prepare_with_check(
        &core,
        &Entry::Main,
        emela_lir::prepare::Options {
            optimize: false,
            ..Default::default()
        },
        emela_runtime_c::check::unsupported,
    )
    .unwrap();
    emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
            ..Default::default()
        },
    )
    .expect("emit");
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
}

#[test]
fn inline_array_elements_use_the_shared_runtime_contract() {
    let dump = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg("array_e2_ir_child")
        .arg("--ignored")
        .arg("--nocapture")
        .env("EMELA_LLVM_DUMP_PRE", "1")
        .output()
        .unwrap();
    assert!(
        dump.status.success(),
        "{}",
        String::from_utf8_lossy(&dump.stderr)
    );
    let ir = String::from_utf8_lossy(&dump.stderr);
    for call in [
        "call ptr @em_array_get_agg",
        "call ptr @em_array_to_list_agg",
        "call ptr @em_array_fill_agg",
        "call ptr @em_array_set_agg",
    ] {
        assert!(ir.contains(call), "missing `{call}` in the E2 IR");
    }
    for helper in [
        "@em_array_get_or_agg",
        "@em_array_load_unchecked_agg",
        "@em_box_value",
    ] {
        assert!(
            !ir.contains(helper),
            "a by-value E2 read must load or store leaves directly, not use `{helper}`:\n{}",
            ir.lines()
                .filter(|l| l.contains("array_"))
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
}

const ARRAY_E2_BOXED_SAMPLE: &str = r##"
import Std.Array.{Array}
import Std.State.{State}

@external(c, "emela_test_print")
pure fn print(s: String) -> ()

type Point(x: Int, y: Int)
type Pair(left: Point, right: Point)

fn main() {
  with st = State(Point(x: 1, y: 2)) {
    a = Array.from_list([Point(x: st.get().x, y: 3), Point(x: 4, y: st.get().y)])
    print("#{Array.size(a)} #{Option.or(Array.get(a, 1), Point(x: 0, y: 0)).y}")
    a = Array.set(a, 0, Point(x: 9, y: 8))
    print("#{Option.or(Array.get(a, 0), Point(x: 0, y: 0)).x}")
    print("#{List.length(Array.to_list(a))}")
    r = Array.repeat(Point(x: st.get().x, y: 5), 2)
    print("#{Array.size(r)} #{Option.or(Array.get(r, 1), Point(x: 0, y: 0)).x}")
    made = Array.from_list(List.map(List.range(0, 3), |i| Point(x: i, y: i + st.get().x)))
    print("#{Option.or(Array.get(made, 2), Point(x: 0, y: 0)).y}")
    pairs = Array.from_list([Pair(left: Point(x: st.get().x, y: 2), right: Point(x: 3, y: st.get().y))])
    pair = Option.or(Array.get(pairs, 0), Pair(left: Point(x: 0, y: 0), right: Point(x: 0, y: 0)))
    print("#{Array.size(pairs)} #{pair.left.x} #{pair.right.y}")
  }
}
"##;

/// The element type is boxed because a cell holds it (LLVM excludes the cell subtree), while
/// the array still stores the flat inline element. Reads and writes go through the boxed paths
/// (`ArrayGetOrAgg`/`BoxValue`) and must agree with C and release every box.
#[test]
fn inline_array_elements_work_when_the_element_type_is_boxed_elsewhere() {
    let core = to_core(ARRAY_E2_BOXED_SAMPLE);
    let out = compile_with(&core, &Entry::Main, true).unwrap();
    for opt in [OptLevel::None, OptLevel::Default] {
        let out = match opt {
            OptLevel::Default => out.clone(),
            _ => {
                let prepared = prepare(&core);
                output_for(&prepared, &out, opt)
            }
        };
        let got = link_and_run(&format!("llvm-e2-boxed-{opt:?}"), &out);
        assert_eq!(got.code, 0, "{opt:?}: stderr: {}", got.stderr);
        assert_eq!(got.stdout, "2 2\n9\n2\n2 1\n3\n1 1 2\n", "{opt:?}");
        assert_eq!(got.stderr, "", "{opt:?}");
    }
}

/// A bundled core module exposing `Rootstock.Kernel`'s `recast` with `Value` (`Any`) so the
/// aggregate round-trip tests exercise `LirValue::Coerce` in both directions.
const TEST_BOX: &str = r#"
import Rootstock.Kernel.{Value, cell, read, recast}

fn unbox_value[A](v: Value) -> A {
  recast(v)
}

pub fn round_trip[A](value: A) -> A {
  v: Value = recast(value)
  c = cell(v)
  r = read(c)
  out: A = recast(r)
  out
}

pub fn round_trip_direct[A](value: A) -> A {
  v: Value = recast(value)
  out: A = unbox_value(v)
  out
}

pub fn round_trip_return[A](value: A) -> A {
  v: Value = recast(value)
  unbox_value(v)
}

pub fn round_trip_list[A](value: A) -> A {
  v: Value = recast(value)
  xs = [v]
  first = xs match {
    [x, ..rest] -> x
    [] -> panic("empty list")
  }
  out: A = recast(first)
  out
}

pub fn box_in_list[A](value: A) -> List[Value] {
  [recast(value)]
}

pub fn round_trip_list_return[A](value: A) -> A {
  xs = box_in_list(value)
  xs match {
    [x, ..rest] -> unbox_value(x)
    [] -> panic("empty list")
  }
}
"#;

fn to_core_with_test_box(src: &str) -> emela_core::Module {
    let mut core_sources = emela_core::core_sources().to_vec();
    core_sources.push(("TestBox", TEST_BOX));
    support::try_lower_with(
        &[("main.emel", src)],
        Roots::Exported,
        &core_sources,
        emela_core::bundled_files(),
    )
    .unwrap_or_else(|e| panic!("lowering failed: {e:#?}"))
}

/// A value held by value round-trips through `Any` (`Agg -> Any -> Agg`) with one scalar leaf or
/// several, fields of every scalar type, and nested records. The `Any` box owns the box of the
/// value (`em_box_ref`), so every run with the leak check on must release both.
#[test]
fn aggregate_any_round_trip_does_not_leak() {
    let src = r#"
import TestBox.{round_trip, round_trip_direct, round_trip_return, round_trip_list, round_trip_list_return}

@external(c, "emela_test_print")
pure fn print(s: String) -> ()

type One(n: Int)
type Point(x: Int, y: Int)
type Mixed(n: Int, f: Float)
type Wide(a: Int64, b: Float)
type PointPair(left: Point, right: Point)
type Nested(left: Mixed, right: Wide)

fn main() {
  one = round_trip(One(n: 11))
  assert one.n == 11
  p = round_trip(Point(x: 3, y: 4))
  assert p.x == 3 && p.y == 4
  m = round_trip(Mixed(n: -7, f: 1.5))
  assert m.n == -7 && m.f == 1.5
  w = round_trip(Wide(a: Int64.from_int(1234567), b: -2.25))
  assert w.a == Int64.from_int(1234567) && w.b == -2.25
  pair = round_trip(PointPair(left: Point(x: 1, y: 2), right: Point(x: 5, y: 6)))
  assert pair.left.x == 1 && pair.left.y == 2
  assert pair.right.x == 5 && pair.right.y == 6
  nested = round_trip(Nested(
    left: Mixed(n: 9, f: 0.25),
    right: Wide(a: Int64.from_int(-42), b: 8.0),
  ))
  assert nested.left.n == 9 && nested.left.f == 0.25
  assert nested.right.a == Int64.from_int(-42) && nested.right.b == 8.0

  direct = round_trip_direct(Point(x: 8, y: 9))
  assert direct.x == 8 && direct.y == 9
  direct_one = round_trip_direct(One(n: 5))
  assert direct_one.n == 5

  r1 = round_trip_return(Mixed(n: -7, f: 1.5))
  assert r1.n == -7 && r1.f == 1.5
  r2 = round_trip_list(Point(x: 3, y: 4))
  assert r2.x == 3 && r2.y == 4
  r3 = round_trip_list_return(Point(x: 3, y: 4))
  assert r3.x == 3 && r3.y == 4
  print("ok")
}
"#;
    let core = to_core_with_test_box(src);
    for opt in [OptLevel::None, OptLevel::Default] {
        let out = compile_with_options(
            &core,
            &Entry::Main,
            true,
            emela_lir::opt::Options::default(),
            EmitOptions {
                opt,
                ..Default::default()
            },
        )
        .unwrap();
        let got = link_and_run(&format!("llvm-any-round-trip-{opt:?}"), &out);
        assert_eq!(got.code, 0, "{opt:?}: stderr: {}", got.stderr);
        assert_eq!(got.stdout, "ok\n", "{opt:?}");
        assert_eq!(got.stderr, "", "{opt:?}");
    }
}

const EXPORT_HANDLE_NULL_SAMPLE: &str = r##"
@external
type Handle

@export(c, "use_handle_string")
fn use_handle_string(h: Handle, s: String) -> Int {
  String.length(s) + 1
}

fn main() {}
"##;

const EXPORT_HANDLE_NULL_DRIVER: &str = r#"#include <stdint.h>
#include <stddef.h>
#include "emela.h"
int32_t use_handle_string(void *h, const char *s);
__attribute__((constructor)) static void before_main(void) {
  use_handle_string((void *)(uintptr_t)0x1234, NULL);
}
"#;

/// A `Handle` argument converted before a failing `String` argument must release its host box
/// when the later conversion returns NULL and raises the defect.
#[test]
fn export_handle_argument_is_released_when_a_later_string_is_null() {
    let core = to_core(EXPORT_HANDLE_NULL_SAMPLE);
    let out = compile_with(&core, &Entry::Main, true).unwrap();
    let got = link_and_run_sources(
        "llvm-export-handle-null",
        &out,
        &[("driver.c", EXPORT_HANDLE_NULL_DRIVER)],
    );
    assert_eq!(
        got.code, 101,
        "stdout: {} stderr: {}",
        got.stdout, got.stderr
    );
    assert_eq!(
        got.stderr,
        "defect: exported function `use_handle_string` was given NULL\n"
    );
}

#[test]
#[ignore = "invoked as a subprocess by export_run_uses_void_repr_and_never_suspends"]
fn export_run_ir_child() {
    let core = to_core(EXPORT_SAMPLE);
    let prepared = prepare(&core);
    emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
            ..Default::default()
        },
    )
    .expect("emit");
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
}

/// The export wrapper passes `EM_REPR_VOID` (0) and `suspends = false` (0) to `em_run`: the
/// thunk always returns 0 after converting and storing the actual result.
#[test]
fn export_run_uses_void_repr_and_never_suspends() {
    let dump = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg("export_run_ir_child")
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
    let run_calls: Vec<&str> = ir
        .lines()
        .filter(|line| line.contains("call void @em_run("))
        .collect();
    assert!(
        !run_calls.is_empty(),
        "no em_run call in the export wrapper"
    );
    assert!(
        run_calls.iter().any(|line| line.contains("i32 0, i32 0)")),
        "em_run must receive EM_REPR_VOID and suspends=false: {run_calls:?}"
    );
}

#[test]
#[ignore = "invoked as a subprocess by alloc_guard_modes_fold_or_read_runtime_guards"]
fn alloc_guard_ir_child() {
    let core = to_core(ALLOC_STATS_SAMPLE);
    let prepared = prepare(&core);
    let guard = if std::env::var_os("EMELA_LLVM_TEST_RUNTIME_GUARD").is_some() {
        AllocGuard::Runtime
    } else {
        AllocGuard::Normal
    };
    emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
            alloc_guard: guard,
            profiling: false,
            ..Default::default()
        },
    )
    .expect("emit");
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
}

/// Normal builds remove the allocator/cell guard loads from the runtime shims; measurement and
/// ASan builds keep reading the runtime's exported guards.
#[test]
fn alloc_guard_modes_fold_or_read_runtime_guards() {
    let run = |runtime: bool| {
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        cmd.arg("--exact")
            .arg("alloc_guard_ir_child")
            .arg("--ignored")
            .arg("--nocapture")
            .env("EMELA_LLVM_DUMP_PRE", "1");
        if runtime {
            cmd.env("EMELA_LLVM_TEST_RUNTIME_GUARD", "1");
        } else {
            cmd.env_remove("EMELA_LLVM_TEST_RUNTIME_GUARD");
        }
        let dump = cmd.output().unwrap();
        assert!(
            dump.status.success(),
            "{}",
            String::from_utf8_lossy(&dump.stderr)
        );
        String::from_utf8_lossy(&dump.stderr).into_owned()
    };
    let normal = run(false);
    assert!(
        !normal.contains("emela_rt_alloc_guarded") && !normal.contains("emela_rt_cell_guarded"),
        "normal build must not load the runtime guards"
    );
    let runtime = run(true);
    assert!(
        runtime.contains("load i8, ptr @emela_rt_alloc_guarded")
            && runtime.contains("load i8, ptr @emela_rt_cell_guarded"),
        "measurement/ASan build must keep the runtime guard loads"
    );
}

const METADATA_SAMPLE: &str = r##"
import Std.Array.{Array}

@external(c, "emela_test_print")
pure fn print(s: String) -> ()

@external(c, "emela_test_half32")
pure fn half32(n: UInt) -> UInt

@export(c, "md_echo")
fn md_echo(s: String) -> Int { String.length(s) }

type Point(x: Int, y: Int)
enum Mixed {
  Mix(Float, Int)
  Other
}

fn point_at(a: Array[Point], i: Int) -> Point {
  Array.get(a, i) |> Option.or(Point(x: 0, y: 0))
}

fn mixed_f(m: Mixed, n: Int) -> Float {
  if n == 0 {
    m match {
      Mix(f, _) -> f
      Other -> 0.0
    }
  } else {
    mixed_f(m, n - 1)
  }
}

fn bump(a: Array[Int], i: Int, v: Int) -> Array[Int] {
  Array.set(a, i, v)
}

fn main() {
  n = Int64.to_int(UInt.to_int64(half32(1)))
  a = Array.from_list([Point(x: n, y: 2), Point(x: 3, y: 4)])
  p = point_at(a, n)
  m = Mix(Float.from_int(n) * 0.5, 2)
  b = bump(Array.from_list([1, n + 2, 3]), n, 9)
  print("#{p.x} #{p.y} #{mixed_f(m, n)} #{Option.or(Array.get(b, 1), 0)}")
}
"##;

const LOOP_METADATA_SAMPLE: &str = r##"
@export(c, "md_loop")
fn md_loop(n: Int) -> Int {
  loop go(i: 0, s: 0) {
    if i >= n { s } else { go(i + 1, s + i) }
  }
}

fn main() {}
"##;

const INVARIANT_SAMPLE: &str = r##"
type Point(x: Int, y: Int)

@external(c, "emela_test_print")
pure fn print(s: String) -> ()

@external(c, "emela_test_half32")
pure fn half32(n: UInt) -> UInt

fn opt_total(o: Option[Point], n: Int) -> Int {
  loop go(i: 0, acc: 0) {
    if i >= n {
      acc
    } else {
      v = o match {
        Some(p) -> p.x + p.y
        None -> 0
      }
      go(i + 1, acc + v)
    }
  }
}

fn main() {
  n = Int64.to_int(UInt.to_int64(half32(5)))
  o = Some(Point(x: 1, y: 2))
  print("#{opt_total(o, n)}")
}
"##;

#[test]
#[ignore = "invoked as a subprocess by metadata_is_conservative_and_accurate"]
fn metadata_pre_ir_child() {
    let core = to_core(METADATA_SAMPLE);
    let prepared = emela_lir::prepare::prepare_with_check(
        &core,
        &Entry::Main,
        emela_lir::prepare::Options {
            optimize: false,
            ..Default::default()
        },
        emela_runtime_c::check::unsupported,
    )
    .unwrap();
    emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
            ..Default::default()
        },
    )
    .expect("emit");
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
}

#[test]
#[ignore = "invoked as a subprocess by metadata_branch_weights_avoid_loops"]
fn loop_metadata_pre_ir_child() {
    let core = to_core(LOOP_METADATA_SAMPLE);
    let prepared = emela_lir::prepare::prepare_with_check(
        &core,
        &Entry::Main,
        emela_lir::prepare::Options {
            optimize: false,
            ..Default::default()
        },
        emela_runtime_c::check::unsupported,
    )
    .unwrap();
    emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
            ..Default::default()
        },
    )
    .expect("emit");
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
}

#[test]
#[ignore = "invoked as a subprocess by metadata_off_omits_all_metadata"]
fn metadata_off_pre_ir_child() {
    let core = to_core(METADATA_SAMPLE);
    let prepared = prepare(&core);
    for opt in [OptLevel::None, OptLevel::Default] {
        let out = emit_output(
            &prepared.lir,
            &prepared.entry,
            &prepared.scheduler,
            &EmitOptions {
                opt,
                metadata: MetadataMode::Off,
                ..Default::default()
            },
        )
        .unwrap_or_else(|e| panic!("emit_output metadata off ({opt:?}) failed: {e}"));
        assert!(out.object.starts_with(b"\x7fELF"));
        assert!(out.bitcode.starts_with(b"BC\xc0\xde"));
        let bitcode_ir = parse_bitcode_ir(&out.bitcode);
        assert!(!bitcode_ir.is_empty());
    }

    // Test-runner entry with metadata off: verifies pre and post passes and emits both files.
    let core = support::lower_all(TESTS_SAMPLE, "c");
    let find = |name: &str| {
        core.functions
            .iter()
            .find(|(_, f)| f.name == name)
            .map(|(id, _)| id)
            .unwrap_or_else(|| panic!("missing test fn {name}"))
    };
    let entry = Entry::Tests(vec![
        emela_codegen_llvm::TestEntry {
            name: "one".into(),
            function: find("one"),
        },
        emela_codegen_llvm::TestEntry {
            name: "two".into(),
            function: find("two"),
        },
    ]);
    let out = compile_with_options(
        &core,
        &entry,
        true,
        emela_lir::opt::Options::default(),
        EmitOptions {
            opt: OptLevel::Default,
            metadata: MetadataMode::Off,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(out.object.starts_with(b"\x7fELF"));
    assert!(out.bitcode.starts_with(b"BC\xc0\xde"));
    assert!(!parse_bitcode_ir(&out.bitcode).is_empty());
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
}

#[test]
#[ignore = "invoked as a subprocess by metadata_on_keeps_expected_metadata"]
fn metadata_on_pre_ir_child() {
    let core = to_core(METADATA_SAMPLE);
    let prepared = prepare(&core);
    let out = emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions::default(),
    )
    .unwrap();
    assert!(out.object.starts_with(b"\x7fELF"));
    assert!(out.bitcode.starts_with(b"BC\xc0\xde"));
    assert!(std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some());
}

const METADATA_NAMES: [&str; 5] = [
    "!prof",
    "!tbaa",
    "!invariant.load",
    "branch_weights",
    "emela-tbaa",
];

fn assert_no_semantic_metadata(ir: &str, context: &str) {
    for needle in METADATA_NAMES {
        assert!(
            !ir.contains(needle),
            "{context}: metadata-off IR contains `{needle}`:\n{ir}"
        );
    }
}

fn assert_no_metadata(ir: &str, context: &str) {
    assert_no_semantic_metadata(ir, context);
    assert!(
        !ir.lines().any(|l| l.trim_start().starts_with('!')),
        "{context}: metadata-off IR contains metadata node definitions:\n{ir}"
    );
}

/// With `MetadataMode::Off`, the pre-optimisation module has no `!prof`, `!tbaa` or
/// `!invariant.load` attachments or nodes, including in the linked runtime shims, arrays,
/// exports and test-runner entry; LLVM still verifies before and after every pass pipeline and
/// produces valid ELF and bitcode.
#[test]
fn metadata_off_omits_all_metadata() {
    let dump = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg("metadata_off_pre_ir_child")
        .arg("--ignored")
        .arg("--nocapture")
        .env("EMELA_LLVM_DUMP_PRE", "1")
        .env_remove("EMELA_LLVM_DUMP")
        .output()
        .unwrap();
    assert!(
        dump.status.success(),
        "{}",
        String::from_utf8_lossy(&dump.stderr)
    );
    let ir = String::from_utf8_lossy(&dump.stderr);
    assert_no_metadata(&ir, "metadata off");
    // The dump covers the direct lowering (including arrays and exports) and the test entry.
    assert!(ir.contains("md_echo"), "missing export lowering in dump");
    assert!(ir.contains("one"), "missing test lowering in dump");
    assert!(
        ir.contains("emela_rt_alloc"),
        "missing runtime shims in dump"
    );
}

#[test]
fn metadata_on_keeps_expected_metadata() {
    let dump = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg("metadata_on_pre_ir_child")
        .arg("--ignored")
        .arg("--nocapture")
        .env("EMELA_LLVM_DUMP_PRE", "1")
        .env_remove("EMELA_LLVM_DUMP")
        .output()
        .unwrap();
    assert!(
        dump.status.success(),
        "{}",
        String::from_utf8_lossy(&dump.stderr)
    );
    let ir = String::from_utf8_lossy(&dump.stderr);
    for needle in ["!prof", "!tbaa", "!invariant.load"] {
        assert!(
            ir.contains(needle),
            "metadata-on IR is missing `{needle}`:\n{ir}"
        );
    }
}

/// The alloc-guard modes (Normal folds the guards, Runtime keeps the guard loads) and the
/// measurement runtime keep working when metadata is off, for both the object and bitcode outputs.
#[test]
fn metadata_off_keeps_alloc_guard_modes_working() {
    let core = to_core(ALLOC_STATS_SAMPLE);
    let prepared = prepare(&core);
    for guard in [AllocGuard::Normal, AllocGuard::Runtime] {
        let out = emit_output(
            &prepared.lir,
            &prepared.entry,
            &prepared.scheduler,
            &EmitOptions {
                opt: OptLevel::None,
                alloc_guard: guard,
                metadata: MetadataMode::Off,
                ..Default::default()
            },
        )
        .unwrap();
        assert!(out.object.starts_with(b"\x7fELF"));
        assert!(out.bitcode.starts_with(b"BC\xc0\xde"));
        let ir = parse_bitcode_ir(&out.bitcode);
        // The bitcode writer adds ThinLTO `!guid` metadata to globals after the pass pipeline;
        // none of the semantic metadata may appear.
        assert_no_semantic_metadata(&ir, &format!("metadata off / {guard:?}"));
        match guard {
            AllocGuard::Normal => assert!(
                !ir.contains("emela_rt_alloc_guarded") && !ir.contains("emela_rt_cell_guarded"),
                "normal metadata-off build must not load the runtime guards:\n{ir}"
            ),
            AllocGuard::Runtime => assert!(
                ir.contains("load i8, ptr @emela_rt_alloc_guarded")
                    && ir.contains("load i8, ptr @emela_rt_cell_guarded"),
                "runtime metadata-off build lost the runtime guard loads:\n{ir}"
            ),
        }
    }

    let normal = emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            metadata: MetadataMode::Off,
            ..Default::default()
        },
    )
    .unwrap();
    let got = link_and_run("llvm-metadata-off-normal", &normal);
    assert_eq!(got.code, 0, "stdout: {} stderr: {}", got.stdout, got.stderr);
    assert_eq!(got.stdout, "40\n36\n");

    let runtime = emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            alloc_guard: AllocGuard::Runtime,
            metadata: MetadataMode::Off,
            ..Default::default()
        },
    )
    .unwrap();
    let got = link_and_run_with_runtime(
        "llvm-metadata-off-stats",
        &runtime,
        &[],
        shared_stats_object(),
    );
    assert_eq!(got.code, 0, "stdout: {} stderr: {}", got.stdout, got.stderr);
    assert_eq!(got.stdout, "40\n36\n");
    assert!(
        got.stderr.contains("emela-alloc-total "),
        "missing measurement output: {}",
        got.stderr
    );
}

#[test]
#[ignore = "invoked as a subprocess by invariant_descriptor_load_is_folded_or_hoisted"]
fn invariant_post_ir_child() {
    let core = to_core(INVARIANT_SAMPLE);
    let prepared = prepare(&core);
    emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions {
            opt: OptLevel::Default,
            ..Default::default()
        },
    )
    .expect("emit verifies before and after optimisation");
    assert!(std::env::var_os("EMELA_LLVM_DUMP").is_some());
}

fn dump_ir(test_name: &str, env_key: &str) -> String {
    let dump = Command::new(std::env::current_exe().unwrap())
        .arg("--exact")
        .arg(test_name)
        .arg("--ignored")
        .arg("--nocapture")
        .env(env_key, "1")
        .env_remove(if env_key == "EMELA_LLVM_DUMP_PRE" {
            "EMELA_LLVM_DUMP"
        } else {
            "EMELA_LLVM_DUMP_PRE"
        })
        .output()
        .unwrap();
    assert!(
        dump.status.success(),
        "{test_name}: {}",
        String::from_utf8_lossy(&dump.stderr)
    );
    String::from_utf8_lossy(&dump.stderr).into_owned()
}

struct MetadataIds {
    tbaa: HashMap<String, String>,
    invariant: Option<String>,
    prof: HashMap<(u32, u32), Vec<String>>,
}

fn parse_metadata_ids(ir: &str) -> MetadataIds {
    let mut nodes: Vec<(String, String)> = Vec::new();
    for line in ir.lines() {
        if let Some((id, node)) = line.split_once(" = ")
            && id.starts_with('!')
        {
            nodes.push((id.to_owned(), node.trim().to_owned()));
        }
    }
    let mut type_ids: HashMap<String, String> = HashMap::new();
    for (id, node) in &nodes {
        let Some(inner) = node.strip_prefix("!{").and_then(|s| s.strip_suffix('}')) else {
            continue;
        };
        let parts: Vec<&str> = inner.split(", ").collect();
        if parts.len() == 3
            && parts[0].starts_with("!\"")
            && parts[0].ends_with('"')
            && parts[1].starts_with('!')
            && parts[2] == "i64 0"
        {
            let name = &parts[0][2..parts[0].len() - 1];
            type_ids.insert(id.clone(), name.to_owned());
        }
    }
    let mut tbaa = HashMap::new();
    for (id, node) in &nodes {
        let Some(inner) = node.strip_prefix("!{").and_then(|s| s.strip_suffix('}')) else {
            continue;
        };
        let parts: Vec<&str> = inner.split(", ").collect();
        if parts.len() == 3
            && parts[0].starts_with('!')
            && parts[0] == parts[1]
            && parts[2] == "i64 0"
            && let Some(name) = type_ids.get(parts[0])
        {
            tbaa.entry(name.clone()).or_insert_with(|| id.clone());
        }
    }
    let invariant = nodes
        .iter()
        .find(|(_, node)| node == "!{}")
        .map(|(id, _)| id.clone());
    let mut prof: HashMap<(u32, u32), Vec<String>> = HashMap::new();
    for (id, node) in &nodes {
        let Some(inner) = node.strip_prefix("!{").and_then(|s| s.strip_suffix('}')) else {
            continue;
        };
        let parts: Vec<&str> = inner.split(", ").collect();
        if parts.len() == 3
            && parts[0] == "!\"branch_weights\""
            && let (Some(then), Some(else_)) = (
                parts[1].strip_prefix("i32 ").and_then(|n| n.parse().ok()),
                parts[2].strip_prefix("i32 ").and_then(|n| n.parse().ok()),
            )
        {
            prof.entry((then, else_)).or_default().push(id.clone());
        }
    }
    MetadataIds {
        tbaa,
        invariant,
        prof,
    }
}

fn has_md(line: &str, kind: &str, id: &str) -> bool {
    let kind = format!("!{kind}");
    let tokens: Vec<&str> = line
        .split(|c: char| c.is_whitespace() || c == ',')
        .filter(|t| !t.is_empty())
        .collect();
    tokens
        .windows(2)
        .any(|w| w[0] == kind.as_str() && w[1] == id)
}

fn has_tbaa(line: &str, ids: &MetadataIds, tag: &str) -> bool {
    has_md(
        line,
        "tbaa",
        ids.tbaa
            .get(tag)
            .unwrap_or_else(|| panic!("missing TBAA tag `{tag}`")),
    )
}

fn has_invariant_load(line: &str, ids: &MetadataIds) -> bool {
    let id = ids
        .invariant
        .as_deref()
        .expect("missing empty metadata node for !invariant.load");
    has_md(line, "invariant.load", id)
}

fn has_branch_weights(line: &str, ids: &MetadataIds, then: u32, else_: u32) -> bool {
    if line.contains(&format!(
        "!prof !{{!\"branch_weights\", i32 {then}, i32 {else_}}}"
    )) {
        return true;
    }
    ids.prof
        .get(&(then, else_))
        .is_some_and(|nodes| nodes.iter().any(|id| has_md(line, "prof", id)))
}

/// The IR of every function other than the private runtime shims (i.e. direct lowering output).
fn direct_function_chunks(ir: &str) -> Vec<&str> {
    let mut chunks = Vec::new();
    let mut start = None;
    let mut offset = 0;
    for line in ir.split_inclusive('\n') {
        if line.starts_with("define ") {
            if let Some(s) = start {
                chunks.push(&ir[s..offset]);
            }
            start = Some(offset);
        }
        offset += line.len();
    }
    if let Some(s) = start {
        chunks.push(&ir[s..]);
    }
    chunks
        .into_iter()
        .filter(|chunk| !chunk.lines().next().unwrap_or("").contains("@emela_rt_"))
        .collect()
}

fn function_body<'a>(ir: &'a str, name: &str) -> &'a str {
    let marker = format!("@{name}(");
    let mut offset = 0;
    let mut start = None;
    for line in ir.split_inclusive('\n') {
        if line.starts_with("define ") && line.contains(&marker) {
            start = Some(offset);
            break;
        }
        offset += line.len();
    }
    let start = match start {
        Some(start) => start,
        None => {
            let defines: Vec<&str> = ir.lines().filter(|l| l.starts_with("define ")).collect();
            panic!("missing function @{name}; functions: {defines:#?}");
        }
    };
    let rest = &ir[start..];
    let end = rest.find("\n}\n").map_or(rest.len(), |i| i + 3);
    &rest[..end]
}

fn function_with_name<'a>(ir: &'a str, fragment: &str) -> &'a str {
    for line in ir.lines() {
        if line.starts_with("define ") && line.contains(fragment) {
            let marker = line
                .split('@')
                .nth(1)
                .and_then(|s| s.split('(').next())
                .unwrap();
            return function_body(ir, marker);
        }
    }
    let defines: Vec<&str> = ir.lines().filter(|l| l.starts_with("define ")).collect();
    panic!("missing function containing `{fragment}`; functions: {defines:#?}");
}

#[test]
fn metadata_is_conservative_and_accurate() {
    let ir = dump_ir("metadata_pre_ir_child", "EMELA_LLVM_DUMP_PRE");
    let ids = parse_metadata_ids(&ir);
    for tag in [
        "emela-static",
        "emela-heap-header",
        "emela-heap-slot",
        "emela-stack",
        "emela-mutable-global",
    ] {
        assert!(
            ids.tbaa.contains_key(tag),
            "missing TBAA category `{tag}`:\n{}",
            ids.tbaa.keys().cloned().collect::<Vec<_>>().join(", ")
        );
    }
    assert!(ids.invariant.is_some(), "missing !invariant.load node");

    // Normal alloc-guard rewriting removes the guards but keeps all metadata.
    assert!(
        !ir.contains("emela_rt_alloc_guarded") && !ir.contains("emela_rt_cell_guarded"),
        "normal build must not keep the runtime guards"
    );

    // Descriptor field loads: static, immutable -> Static TBAA + !invariant.load.
    let alloc = function_body(&ir, "emela_rt_alloc");
    for line in alloc.lines() {
        if line.contains("load i32, ptr %desc")
            || (line.contains("load i32, ptr %p1") && line.contains("nfields"))
        {
            assert!(has_tbaa(line, &ids, "emela-static"), "line: {line}");
            assert!(has_invariant_load(line, &ids), "line: {line}");
        }
    }
    let tag_fn = function_body(&ir, "emela_rt_tag");
    let tag_field = tag_fn
        .lines()
        .find(|l| l.contains("load i32, ptr %p11"))
        .expect("descriptor tag load");
    assert!(has_tbaa(tag_field, &ids, "emela-static"), "{tag_field}");
    assert!(has_invariant_load(tag_field, &ids), "{tag_field}");
    let header_desc = tag_fn
        .lines()
        .find(|l| l.contains("load ptr, ptr %p10"))
        .expect("header desc load");
    assert!(
        has_tbaa(header_desc, &ids, "emela-heap-header"),
        "{header_desc}"
    );
    assert!(!has_invariant_load(header_desc, &ids), "{header_desc}");

    // Header fields (rc/aux/desc and the recycled next pointer) are all one HeapHeader tag.
    let dup = function_body(&ir, "emela_rt_dup");
    for line in dup
        .lines()
        .filter(|l| l.contains("load i32, ptr %o") || l.contains("store i32 %rc1, ptr %o"))
    {
        assert!(has_tbaa(line, &ids, "emela-heap-header"), "{line}");
        assert!(!has_invariant_load(line, &ids), "{line}");
    }
    for line in alloc
        .lines()
        .filter(|l| l.contains("load ptr, ptr %o") || l.contains("store ptr %desc, ptr %p2"))
    {
        assert!(has_tbaa(line, &ids, "emela-heap-header"), "{line}");
        assert!(!has_invariant_load(line, &ids), "{line}");
    }

    // Heap slots, arrays and heap boxes: one HeapSlot tag (no Float/Int64 split).
    let array_size = function_body(&ir, "emela_rt_array_size");
    let len = array_size
        .lines()
        .find(|l| l.contains("load i64, ptr %p20"))
        .expect("array length load");
    assert!(has_tbaa(len, &ids, "emela-heap-slot"), "{len}");
    assert!(!has_invariant_load(len, &ids), "{len}");
    assert!(
        ir.lines()
            .any(|l| l.contains("load double") && has_tbaa(l, &ids, "emela-heap-slot")),
        "expected a Float view loaded with the shared HeapSlot tag"
    );
    assert!(
        ir.lines()
            .any(|l| l.contains("load double") && has_tbaa(l, &ids, "emela-stack")),
        "expected a Float local loaded with the shared Stack tag"
    );
    assert!(
        ir.lines()
            .any(|l| l.contains("store i64") && has_tbaa(l, &ids, "emela-heap-slot")),
        "expected an i64 heap slot store with the shared HeapSlot tag"
    );

    // Stack alloca (the const shim's temporary) is Stack and never invariant.
    let const_enter = function_body(&ir, "emela_rt_const_enter_pair");
    let tmp = const_enter
        .lines()
        .find(|l| l.contains("load i64, ptr %tmp"))
        .expect("const temp load");
    assert!(has_tbaa(tmp, &ids, "emela-stack"), "{tmp}");
    assert!(!has_invariant_load(tmp, &ids), "{tmp}");

    // em_const cell fields are mutable globals and never invariant.
    for line in const_enter.lines().filter(|l| {
        l.contains("load i32, ptr %c")
            || l.contains("load i64, ptr %p8")
            || l.contains("load i8, ptr %p9")
    }) {
        assert!(has_tbaa(line, &ids, "emela-mutable-global"), "{line}");
        assert!(!has_invariant_load(line, &ids), "{line}");
    }
    // em_bins, em_live, em_suspending are mutable globals and never invariant.
    for body in [&alloc, function_body(&ir, "emela_rt_suspending")] {
        for line in body.lines().filter(|l| {
            (l.contains("load") || l.contains("store"))
                && (l.contains("ptr @em_bins")
                    || l.contains("load ptr, ptr %bin")
                    || l.contains("ptr @em_live")
                    || l.contains("ptr @em_suspending"))
        }) {
            assert!(has_tbaa(line, &ids, "emela-mutable-global"), "{line}");
            assert!(!has_invariant_load(line, &ids), "{line}");
        }
    }

    // Conservative omissions: a closure may be static or heap, and string/bytes data may be a
    // static literal or heap object, so those loads carry no TBAA and no invariant metadata.
    let closure_fn = function_body(&ir, "emela_rt_closure_fn");
    let fn_load = closure_fn
        .lines()
        .find(|l| l.contains("load ptr, ptr %p14"))
        .expect("closure fn load");
    assert!(!fn_load.contains("!tbaa"), "{fn_load}");
    assert!(!has_invariant_load(fn_load, &ids), "{fn_load}");
    let bytes_get = function_body(&ir, "emela_rt_bytes_get_or");
    for line in bytes_get
        .lines()
        .filter(|l| l.contains("load i64, ptr %p19") || l.contains("load i8, ptr %p"))
    {
        assert!(!line.contains("!tbaa"), "{line}");
        assert!(!has_invariant_load(line, &ids), "{line}");
    }

    // !invariant.load is present only on the four immutable descriptor field loads in the shims.
    let invariant_lines: Vec<&str> = ir.lines().filter(|l| has_invariant_load(l, &ids)).collect();
    assert_eq!(
        invariant_lines.len(),
        4,
        "only descriptor field loads may be invariant:\n{}",
        invariant_lines.join("\n")
    );
    for line in &invariant_lines {
        assert!(has_tbaa(line, &ids, "emela-static"), "{line}");
        assert!(
            line.contains("ptr %desc")
                || line.contains("ptr %p1")
                || line.contains("ptr %p11")
                || line.contains("ptr %p13"),
            "unexpected invariant load: {line}"
        );
    }

    // Direct lowering: stack locals use Stack, heap slots use HeapSlot, and mutable export/defect
    // globals use MutableGlobal; none of them is invariant.
    let main_fn = function_with_name(&ir, "main");
    assert!(
        main_fn
            .lines()
            .any(|l| l.contains("store") && has_tbaa(l, &ids, "emela-stack")),
        "expected Stack stores in main"
    );
    assert!(
        main_fn
            .lines()
            .any(|l| l.contains("load") && has_tbaa(l, &ids, "emela-stack")),
        "expected Stack loads in main"
    );
    for line in main_fn.lines().filter(|l| has_tbaa(l, &ids, "emela-stack")) {
        assert!(!has_invariant_load(line, &ids), "{line}");
    }
    let echo = function_with_name(&ir, "md_echo");
    for line in echo.lines().filter(|l| {
        l.contains("ptr @em_defect")
            || l.contains("ptr @em_failure")
            || l.contains("xr")
            || l.contains("xa")
    }) {
        if line.contains("load") || line.contains("store") {
            assert!(
                has_tbaa(line, &ids, "emela-mutable-global"),
                "export global access must be MutableGlobal: {line}"
            );
            assert!(!has_invariant_load(line, &ids), "{line}");
        }
    }

    // Direct lowering branch weights: the Array.get bounds branches and export null check use
    // cold-then weights; the Array.set copy slow path uses the runtime-slow-path weights.
    let direct = direct_function_chunks(&ir);
    assert!(
        direct.iter().any(|chunk| chunk
            .lines()
            .any(|l| l.contains("br i1") && has_branch_weights(l, &ids, 1, 16))),
        "expected direct lowering cold-then branch weights"
    );
    assert!(
        direct.iter().any(|chunk| chunk
            .lines()
            .any(|l| l.contains("br i1") && has_branch_weights(l, &ids, 4, 1))),
        "Array.set slow-path branch must carry runtime-slow weights"
    );
    let echo_fns: Vec<&str> = direct
        .iter()
        .copied()
        .filter(|chunk| chunk.contains("md_echo"))
        .collect();
    assert!(
        echo_fns.iter().any(|chunk| chunk
            .lines()
            .any(|l| l.contains("br i1") && has_branch_weights(l, &ids, 1, 16))),
        "export null check branch must carry cold-then weights"
    );
}

#[test]
fn metadata_branch_weights_avoid_loops() {
    let ir = dump_ir("loop_metadata_pre_ir_child", "EMELA_LLVM_DUMP_PRE");
    let loop_fn = function_with_name(&ir, "md_loop_go");
    let branches: Vec<&str> = loop_fn.lines().filter(|l| l.contains("br i1")).collect();
    assert!(
        !branches.is_empty(),
        "expected the loop condition branch in md_loop:\n{loop_fn}"
    );
    for branch in &branches {
        assert!(
            !branch.contains("!prof"),
            "loop/conditional branch must not get invented weights: {branch}"
        );
    }
}

#[test]
fn invariant_descriptor_load_is_folded_or_hoisted() {
    let ir = dump_ir("invariant_post_ir_child", "EMELA_LLVM_DUMP");
    // The optimised module still verifies (the child's emit succeeded), the tag shim is inlined,
    // and the invariant descriptor tag load is hoisted out of the loop (or folded away).
    assert!(
        !ir.contains("call i32 @emela_rt_tag"),
        "the tag shim should be inlined in optimized IR"
    );
    let func = function_body(&ir, "e0_main_entry");
    let invariant_loads: Vec<&str> = func
        .lines()
        .filter(|l| l.contains("!invariant.load"))
        .collect();
    assert!(
        invariant_loads.len() <= 1,
        "expected descriptor loads to be folded or hoisted, remaining:\n{}",
        invariant_loads.join("\n")
    );
    if let Some(load) = invariant_loads.first() {
        assert!(
            load.contains("load i32"),
            "unexpected invariant load: {load}"
        );
        let load_pos = func
            .lines()
            .position(|l| l.contains("!invariant.load"))
            .unwrap();
        if let Some(loop_phi_pos) = func.lines().position(|l| l.contains(" = phi i32 ")) {
            assert!(
                load_pos < loop_phi_pos,
                "the invariant descriptor load must be hoisted before the loop header:\n{func}"
            );
        }
    }
}

/// The bitcode of `lir` parsed by LLVM, as textual IR. Parsing also validates the bitcode.
fn parse_bitcode_ir(bitcode: &[u8]) -> String {
    let context = inkwell::context::Context::create();
    let buffer =
        inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(bitcode, "program.bc");
    let module = inkwell::module::Module::parse_bitcode_from_buffer(&buffer, &context)
        .expect("LLVM parses the emitted bitcode");
    module.print_to_string().to_string()
}

/// `emit_bitcode` writes a valid bitcode module with the native target triple and data layout at
/// every optimisation level, and the `compile*` output carries the same bitcode.
#[test]
fn bitcode_has_magic_target_triple_and_data_layout() {
    inkwell::targets::Target::initialize_native(&inkwell::targets::InitializationConfig::default())
        .unwrap();
    let triple = inkwell::targets::TargetMachine::get_default_triple();
    let triple_text = triple.as_str().to_str().unwrap().to_owned();
    let machine = inkwell::targets::Target::from_triple(&triple)
        .unwrap()
        .create_target_machine(
            &triple,
            "",
            "",
            inkwell::OptimizationLevel::None,
            inkwell::targets::RelocMode::PIC,
            inkwell::targets::CodeModel::Default,
        )
        .unwrap();
    let layout_text = machine
        .get_target_data()
        .get_data_layout()
        .as_str()
        .to_str()
        .unwrap()
        .to_owned();

    let core = to_core(IR_SAMPLE);
    let prepared = prepare(&core);
    for opt in [
        OptLevel::None,
        OptLevel::Less,
        OptLevel::Default,
        OptLevel::Aggressive,
    ] {
        let bitcode = emit_bitcode(
            &prepared.lir,
            &prepared.entry,
            &prepared.scheduler,
            &EmitOptions {
                opt,
                ..Default::default()
            },
        )
        .unwrap_or_else(|e| panic!("emit_bitcode ({opt:?}) failed: {e}"));
        assert!(bitcode.starts_with(b"BC\xc0\xde"), "{opt:?}: bitcode magic");
        let context = inkwell::context::Context::create();
        let buffer = inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(
            &bitcode,
            "program.bc",
        );
        let module = inkwell::module::Module::parse_bitcode_from_buffer(&buffer, &context)
            .unwrap_or_else(|e| panic!("LLVM parses bitcode ({opt:?}): {e}"));
        assert_eq!(module.get_triple().as_str().to_str().unwrap(), triple_text);
        assert_eq!(
            module.get_data_layout().as_str().to_str().unwrap(),
            layout_text
        );
    }

    let out = compile_with_options(
        &core,
        &Entry::Main,
        true,
        emela_lir::opt::Options::default(),
        EmitOptions {
            opt: OptLevel::Default,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(out.object.starts_with(b"\x7fELF"));
    assert!(out.bitcode.starts_with(b"BC\xc0\xde"));
    // `emit_output` is the same source of both outputs as `compile_with_options`.
    let both = emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions::default(),
    )
    .unwrap();
    assert_eq!(both.object, out.object);
    assert_eq!(both.bitcode, out.bitcode);
}

/// `assign-guid` and `embed-bitcode<thinlto;emit-summary>` put a ThinLTO summary index in the
/// bitcode. `llvm-bcanalyzer` and `llvm-dis` confirm the block when they are installed.
#[test]
fn bitcode_carries_a_thinlto_module_summary() {
    let core = to_core(IR_SAMPLE);
    let prepared = prepare(&core);
    let bitcode = emit_bitcode(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &EmitOptions::default(),
    )
    .unwrap();
    let dir = test_dir().join(format!("bitcode-summary-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("main.bc");
    std::fs::write(&path, &bitcode).unwrap();

    if let Ok(out) = Command::new("llvm-bcanalyzer")
        .arg("-dump")
        .arg(&path)
        .output()
    {
        if out.status.success() {
            let text = String::from_utf8_lossy(&out.stdout);
            assert!(
                text.contains("GLOBALVAL_SUMMARY_BLOCK"),
                "the bitcode has no module summary block:\n{text}"
            );
        } else {
            eprintln!(
                "skipping llvm-bcanalyzer check: {}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    } else {
        eprintln!("skipping llvm-bcanalyzer check: tool not found");
    }
    if let Ok(out) = Command::new("llvm-dis")
        .arg("-o")
        .arg("-")
        .arg(&path)
        .output()
    {
        if out.status.success() {
            let text = String::from_utf8_lossy(&out.stdout);
            assert!(
                text.contains("^0 = module:"),
                "the bitcode disassembly has no module summary:\n{text}"
            );
            assert!(text.contains("!guid"), "the bitcode has no GUID metadata");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The bitcode of the program links with the fixed runtime C and a host C helper in one
/// `clang -flto=thin` invocation, and the executable runs with the leak check.
#[test]
fn bitcode_links_with_clang_thin_lto() {
    let clang_available = Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !clang_available {
        eprintln!("skipping: clang is not available");
        return;
    }
    let main = r#"
@external(c, "emela_test_print")
pure fn print(s: String) -> ()

fn main() {
  print("thinlto")
  ()
}
"#;
    let core = to_core(main);
    let prepared = prepare(&core);
    let dir = test_dir().join(format!("bitcode-thinlto-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    write_runtime_sources(&dir);
    std::fs::write(dir.join("helper.c"), HELPER).unwrap();
    for (tag, metadata) in [("on", MetadataMode::On), ("off", MetadataMode::Off)] {
        let bitcode = emit_bitcode(
            &prepared.lir,
            &prepared.entry,
            &prepared.scheduler,
            &EmitOptions {
                metadata,
                ..Default::default()
            },
        )
        .unwrap();
        let bc = format!("main_{tag}.bc");
        let exe = format!("main_{tag}");
        std::fs::write(dir.join(&bc), &bitcode).unwrap();
        let built = Command::new("clang")
            .args([
                "-std=c11",
                "-O2",
                "-ffp-contract=off",
                "-fno-strict-aliasing",
                "-pthread",
                "-I.",
                "-flto=thin",
                "-o",
                &exe,
                &bc,
                emela_runtime_c::RUNTIME_C_FILE,
                "helper.c",
                "-lm",
            ])
            .current_dir(&dir)
            .output()
            .expect("start clang");
        assert!(
            built.status.success(),
            "clang -flto=thin ({tag}) failed: {}",
            String::from_utf8_lossy(&built.stderr)
        );
        let ran = Command::new(dir.join(&exe))
            .env("EMELA_LEAK_CHECK", "1")
            .output()
            .expect("run linked program");
        let stdout = String::from_utf8_lossy(&ran.stdout);
        let stderr = String::from_utf8_lossy(&ran.stderr);
        assert!(
            ran.status.success(),
            "{tag}: stdout: {stdout}\nstderr: {stderr}"
        );
        assert_eq!(stdout, "thinlto\n", "{tag}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The bitcode path keeps the runtime allocation guard loads for measurement/ASan builds and
/// folds them for normal builds, as the object path does.
#[test]
fn bitcode_respects_alloc_guard_modes() {
    let core = to_core(ALLOC_STATS_SAMPLE);
    let prepared = prepare(&core);
    for opt in [OptLevel::None, OptLevel::Default] {
        let normal = emit_bitcode(
            &prepared.lir,
            &prepared.entry,
            &prepared.scheduler,
            &EmitOptions {
                opt,
                alloc_guard: AllocGuard::Normal,
                profiling: false,
                ..Default::default()
            },
        )
        .unwrap();
        let runtime = emit_bitcode(
            &prepared.lir,
            &prepared.entry,
            &prepared.scheduler,
            &EmitOptions {
                opt,
                alloc_guard: AllocGuard::Runtime,
                profiling: false,
                ..Default::default()
            },
        )
        .unwrap();
        let normal_ir = parse_bitcode_ir(&normal);
        let runtime_ir = parse_bitcode_ir(&runtime);
        assert!(
            !normal_ir.contains("emela_rt_alloc_guarded")
                && !normal_ir.contains("emela_rt_cell_guarded"),
            "{opt:?}: normal bitcode keeps runtime guard loads:\n{normal_ir}"
        );
        assert!(
            runtime_ir.contains("@emela_rt_alloc_guarded")
                && runtime_ir.contains("load i8, ptr @emela_rt_alloc_guarded"),
            "{opt:?}: runtime bitcode lost the alloc guard load:\n{runtime_ir}"
        );
        assert!(
            runtime_ir.contains("@emela_rt_cell_guarded")
                && runtime_ir.contains("load i8, ptr @emela_rt_cell_guarded"),
            "{opt:?}: runtime bitcode lost the cell guard load:\n{runtime_ir}"
        );
    }
}
