//! End-to-end tests of the direct LIR → LLVM backend.
//!
//! Every program of `crates/emela-codegen-c/tests/programs/*.emel` is compiled from lowered Core
//! IR through the shared `emela_lir::prepare` pipeline into an ELF object and linked with the
//! fixed C runtime, its bundled/host C files and the test helper. Its exit status, stdout and
//! stderr are compared with the corpus `.expected` at both `OptLevel::None` and
//! `OptLevel::Default`, with `EMELA_LEAK_CHECK=1`.

use std::io::Read;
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
    assert!(got.stdout.contains("\"event\":\"start\""), "{}", got.stdout);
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
            EmitOptions { opt },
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
    let out = compile_with(&core, &Entry::Main, true).unwrap();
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
                let base = compile_with(&core, &Entry::Main, true).unwrap();
                let _ = &base;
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
