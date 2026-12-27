//! End-to-end tests for the NIR Cranelift backend: Emela source → Core → NIR → ELF object →
//! linked executable → output, compared with the C backend's corpus expectations.
//!
//! These tests also exercise the shared LIR→NIR lowering, so they require the fixed shared
//! lowering on the integration branch; at the evaluation base commit 69f59b8e that lowering has
//! known CFG and parameter-local bugs (see the report). `tests/nir_direct.rs` validates this
//! Cranelift backend independently of the shared lowering.

use std::path::Path;
use std::sync::Once;

use emela_codegen_cranelift::{EmitOptions, emit};
use emela_codegen_native::{
    Entry, Options,
    testkit::{self, PRELUDE},
};
use object::{Object, ObjectSymbol, SymbolScope};

/// `testkit::build` links `emela_runtime.c`, which calls `fmod` and `round`, without `-lm` (the
/// C backend's test harness passes `-lm`). Provide a test-only `cc` wrapper that appends `-lm` so
/// the shared test kit can link its fixed runtime.
fn ensure_cc_with_lm() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        let real = std::process::Command::new("sh")
            .arg("-c")
            .arg("command -v cc")
            .output()
            .expect("sh");
        let real = String::from_utf8(real.stdout).unwrap().trim().to_owned();
        let dir = std::env::temp_dir().join(format!("emela-cranelift-cc-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let wrapper = dir.join("cc");
        std::fs::write(&wrapper, format!("#!/bin/sh\nexec {real} \"$@\" -lm\n")).unwrap();
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
        let path = std::env::var("PATH").unwrap_or_default();
        unsafe { std::env::set_var("PATH", format!("{}:{path}", dir.display())) };
    });
}

fn compile_and_run(src: &str) -> testkit::RunResult {
    ensure_cc_with_lm();
    let core = testkit::to_core(src);
    let built = testkit::build(&core, &Entry::Main, Options::default(), |nir| {
        emela_nir::verify(nir).unwrap();
        emit(nir, &EmitOptions::default())
    })
    .unwrap_or_else(|e| panic!("build failed: {e:?}"));
    testkit::run(&built.exe)
}

fn expected_file(name: &str) -> (i32, String, String) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../emela-codegen-c/tests/programs")
        .join(format!("{name}.expected"));
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("reading {}: {e}", path.display()));
    let (head, rest) = text
        .split_once("\n--- stdout\n")
        .unwrap_or_else(|| panic!("{} has no stdout section", path.display()));
    let (stdout, stderr) = rest
        .split_once("--- stderr\n")
        .unwrap_or_else(|| panic!("{} has no stderr section", path.display()));
    let code = head
        .trim_start_matches("exit")
        .trim_start_matches([':', ' '])
        .parse()
        .expect("an exit code");
    (code, stdout.to_owned(), stderr.to_owned())
}

fn corpus_source(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../emela-codegen-c/tests/programs")
        .join(format!("{name}.emel"));
    let src = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("reading {}: {e}", path.display()));
    // The testkit supplies `emela_test_print` through its own HELPER, instead of a relative
    // `./print.c` host file.
    src.replace(
        "@external(c, \"./print.c\", \"emela_test_print\")",
        "@external(c, \"emela_test_print\")",
    )
}

fn check_corpus(name: &str) {
    let (code, stdout, stderr) = expected_file(name);
    let src = corpus_source(name);
    let got = compile_and_run(&src);
    assert_eq!(got.code, code, "{name}: exit code");
    assert_eq!(
        got.stdout.trim_end_matches('\n'),
        stdout.trim_end_matches('\n'),
        "{name}: stdout"
    );
    assert_eq!(
        got.stderr.trim_end_matches('\n'),
        stderr.trim_end_matches('\n'),
        "{name}: stderr"
    );
}

#[test]
fn hello_print_and_string_concat() {
    let src = format!(
        "{PRELUDE}{}",
        r##"
fn main() {
  print("hello")
  a = "A"
  b = "é日🙂"
  s = "#{a}#{b}#{""}"
  print(s)
  print("#{String.byte_size(s)} #{s == String.append(a, b)}")
  dbg(s)
  ()
}
"##
    );
    let got = compile_and_run(&src);
    assert_eq!(got.code, 0, "stderr: {}", got.stderr);
    assert_eq!(got.stdout.trim_end_matches('\n'), "hello\nAé日🙂\n10 True");
    assert!(got.stderr.contains("Aé日🙂"), "stderr: {}", got.stderr);
}

#[test]
fn corpus_hello_print() {
    check_corpus("string_concat");
}

#[test]
fn integer_loop_record_closure() {
    let src = format!(
        "{PRELUDE}{}",
        r##"
type Pair(x: Int, y: Int)

fn sum_to(n: Int) -> Int {
  loop go(i: 0, acc: 0) {
    if i > n { acc } else { go(i + 1, acc + i) }
  }
}

fn apply(f: fn(Int) -> Int, x: Int) -> Int { f(x) }

fn main() {
  p = Pair(sum_to(10), 7)
  f = |z| z * 2 + p.y
  print("#{p.x} #{p.y} #{apply(f, 5)}")
  ()
}
"##
    );
    let got = compile_and_run(&src);
    assert_eq!(got.code, 0, "stderr: {}", got.stderr);
    assert_eq!(got.stdout.trim_end_matches('\n'), "55 7 17");
}

#[test]
fn corpus_closures() {
    check_corpus("closures");
}

#[test]
fn corpus_array_rc_lists() {
    check_corpus("array");
}

#[test]
fn corpus_defect() {
    check_corpus("defect_assert");
    check_corpus("array_set_defect");
}

#[test]
fn corpus_suspending() {
    check_corpus("suspend_resume");
}

#[test]
fn corpus_rc_and_abi_regressions() {
    // Cover the shared lowering bugs of loop `recur` parallel assignment, `ArrayMapRange`'s
    // defect length slot, `EM_REPR_*` codes, and unsigned shifts.
    for name in [
        "array_compose",
        "array_map_range_defect",
        "array_map_range_defect_edges",
        "core_numeric",
        "unsigned",
    ] {
        check_corpus(name);
    }
}

#[test]
fn host_external_and_export() {
    ensure_cc_with_lm();
    let src = format!(
        "{PRELUDE}{}",
        r##"
@external(c, "emela_test_half32")
pure fn half32(n: UInt) -> UInt

@export(c, "trip")
fn trip(n: Int) -> Int { n * 3 }

fn main() {
  print("#{half32(42)}")
  ()
}
"##
    );
    let core = testkit::to_core(&src);
    let built = testkit::build(&core, &Entry::Main, Options::default(), |nir| {
        emela_nir::verify(nir).unwrap();
        emit(nir, &EmitOptions::default())
    })
    .unwrap_or_else(|e| panic!("build failed: {e:?}"));
    let got = testkit::run(&built.exe);
    assert_eq!(got.code, 0, "stderr: {}", got.stderr);
    assert_eq!(got.stdout.trim_end_matches('\n'), "21");

    let bytes = std::fs::read(built.dir.join("program.o")).unwrap();
    let obj = object::File::parse(&bytes[..]).unwrap();
    let trip = obj
        .symbols()
        .find(|s| s.name() == Ok("trip"))
        .expect("exported symbol `trip`");
    assert!(
        matches!(trip.scope(), SymbolScope::Linkage | SymbolScope::Dynamic),
        "unexpected scope: {:?}",
        trip.scope()
    );
}
