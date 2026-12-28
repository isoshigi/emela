//! The native target (`[target.native]`) through the `emela build`, `run` and `test` paths with
//! the LLVM backend (`CoreNative`): the emitted ELF object and the fixed C runtime are compiled
//! and linked by the C compiler (`EMELA_CC` or `cc`). The C-source backend remains covered by
//! `targets/c.rs`. Tests that need cc are skipped, with a message, when it cannot start.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use emela_driver::{
    Analysis, C_EXECUTABLE, CoreNative, Input, Lower, LowerTests, MemoryFiles, NATIVE_BITCODE_FILE,
    NATIVE_OBJECT_FILE, OsFs, Output, RunOptions, RunOutput, SYMBOLS_FILE, Target, TestOptions,
    TestOutcome, build, cc_command, run, test,
};

fn have_cc() -> bool {
    let (cc, flags) = cc_command();
    let ok = Command::new(&cc)
        .args(&flags)
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    if !ok {
        eprintln!("skipping: cannot start the C compiler `{}`", cc.display());
    }
    ok
}

fn out_dir(name: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("emela-driver-native-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

fn project(main: &str) -> (MemoryFiles, Input) {
    let fs = MemoryFiles::new([("app/Pome.toml", ""), ("app/src/main.emel", main)]);
    let input = Input::resolve(&fs, Path::new("app")).unwrap();
    (fs, input)
}

fn disk_project(name: &str, main: &str, host: &str) -> (PathBuf, Input) {
    let dir = out_dir(&format!("{name}-project"));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("Pome.toml"), "").unwrap();
    std::fs::write(dir.join("src/main.emel"), main).unwrap();
    std::fs::write(dir.join("src/host.c"), host).unwrap();
    let input = Input::resolve(&OsFs, &dir).unwrap();
    (dir, input)
}

fn run_native(name: &str, main: &str, backend: &mut CoreNative) -> (Analysis, Option<RunOutput>) {
    let (fs, input) = project(main);
    let options = RunOptions {
        out_dir: out_dir(name),
        js_host: emela_driver::js_host_program(),
        args: Vec::new(),
        output: Output::Capture,
    };
    let result = run(
        &fs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        backend,
        &options,
        |_, _| {},
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
    result
}

fn codes(analysis: &Analysis) -> Vec<(Option<&str>, &str)> {
    analysis
        .diagnostics
        .iter()
        .filter(|d| d.code != Some(emela_driver::code::DEPRECATED_USE))
        .map(|d| (d.code, d.message.as_str()))
        .collect()
}

fn text(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).unwrap()
}

/// The native backend with the runtime's leak check compiled in.
fn leak_checked() -> CoreNative {
    let (cc, mut flags) = cc_command();
    flags.push("-DEMELA_LEAK_CHECK".to_owned());
    let flags: Vec<&str> = flags.iter().map(String::as_str).collect();
    CoreNative::with_cc(cc, &flags)
}

/// [`leak_checked`] with UBSan too, when cc supports it (ASan hangs on some machines).
fn sanitized() -> CoreNative {
    let (cc, mut flags) = cc_command();
    flags.push("-DEMELA_LEAK_CHECK".to_owned());
    let dir = out_dir("ubsan-probe");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("probe.c"), "int main(void) { return 0; }\n").unwrap();
    let ubsan = ["-fsanitize=undefined", "-fno-sanitize-recover=all"];
    let ok = Command::new(&cc)
        .args(&flags)
        .args(ubsan)
        .arg(dir.join("probe.c"))
        .arg("-o")
        .arg(dir.join("probe"))
        .output()
        .is_ok_and(|o| o.status.success());
    let _ = std::fs::remove_dir_all(&dir);
    if ok {
        flags.extend(ubsan.map(str::to_owned));
    }
    let flags: Vec<&str> = flags.iter().map(String::as_str).collect();
    CoreNative::with_cc(cc, &flags)
}

#[test]
fn build_writes_the_object_runtime_and_executable() {
    if !have_cc() {
        return;
    }
    let (fs, input) = project("fn main() {\n  dbg(1 + 1)\n  ()\n}\n");
    let dir = out_dir("build");
    let (analysis, entry) = build(
        &fs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut CoreNative::default(),
        &dir,
    );
    assert_eq!(codes(&analysis), []);
    let entry = entry.unwrap();
    assert_eq!(entry, dir.join(C_EXECUTABLE));
    let object = std::fs::read(dir.join(NATIVE_OBJECT_FILE)).unwrap();
    assert!(object.starts_with(b"\x7fELF"), "not an ELF object");
    let bitcode = std::fs::read(dir.join(NATIVE_BITCODE_FILE)).unwrap();
    assert!(bitcode.starts_with(b"BC\xc0\xde"), "not LLVM bitcode");
    for file in [
        "main.o",
        "main.bc",
        "emela_runtime.c",
        "emela_runtime.h",
        "emela.h",
    ] {
        assert!(dir.join(file).exists(), "{file}");
    }
    assert!(!dir.join("main.c").exists(), "the LLVM backend emits no C");
    let out = Command::new(&entry).output().unwrap();
    assert_eq!(text(&out.stderr), "2\n");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn runs_and_tests_natively() {
    if !have_cc() {
        return;
    }
    let main = "fn main() {\n  dbg(6 * 7)\n  ()\n}\n";
    let (analysis, output) = run_native("run", main, &mut CoreNative::default());
    assert_eq!(codes(&analysis), []);
    let output = output.unwrap();
    assert_eq!(text(&output.stderr), "42\n");
    assert_eq!(output.code, 0);

    let tests = r#"error Nope(why: String)

fn half(n: Int) -> Int fails Nope {
  if n % 2 != 0 { fail Nope(why: "odd") }
  n / 2
}

@test
fn passes() { assert half(4) == 2 }

@test
fn fails_with_an_error() { assert half(3) == 1 }

@test
fn raises_a_defect() { assert 1 + 1 == 3 }
"#;
    let (fs, input) = project(tests);
    let options = TestOptions {
        out_dir: out_dir("tests"),
        js_host: emela_driver::js_host_program(),
        filter: None,
        output: Output::Capture,
        reporter: emela_driver::Reporter::Plain,
        color: false,
    };
    let mut out = Vec::new();
    let (analysis, report) = test(
        &fs,
        &input,
        &mut LowerTests::default().with_target(Target::Native),
        &mut CoreNative::default(),
        &options,
        |_| {},
        &mut out,
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
    assert_eq!(codes(&analysis), []);
    let results: Vec<(String, TestOutcome)> = report
        .unwrap()
        .results
        .into_iter()
        .map(|r| (r.name, r.outcome))
        .collect();
    assert_eq!(
        results,
        [
            ("passes".to_owned(), TestOutcome::Passed),
            (
                "fails_with_an_error".to_owned(),
                TestOutcome::Error("Nope".to_owned())
            ),
            (
                "raises_a_defect".to_owned(),
                TestOutcome::Defect(
                    "assertion failed: 1 + 1 == 3\n  left: 2\n right: 3".to_owned()
                )
            ),
        ]
    );
}

#[test]
fn optimise_switch_and_lir_options_reach_the_backend() {
    if !have_cc() {
        return;
    }
    let main = "fn main() {\n  dbg(1 + 1)\n  ()\n}\n";
    let (analysis, output) = run_native(
        "no-opt",
        main,
        &mut CoreNative::default().with_optimize(false),
    );
    assert_eq!(codes(&analysis), []);
    assert_eq!(text(&output.unwrap().stderr), "2\n");

    let mut options = emela_lir::opt::Options::default();
    options.rules.drop_spec = true;
    let (analysis, output) = run_native(
        "lir-options",
        main,
        &mut CoreNative::default()
            .with_optimize(true)
            .with_lir_options(options),
    );
    assert_eq!(codes(&analysis), []);
    assert_eq!(text(&output.unwrap().stderr), "2\n");
}

#[test]
fn native_diagnostics_match_the_contract() {
    let missing = r#"@external(js, "Date.now")
fn now() -> Float

handler Clock: Tick {
  fn tick() { now() }
}

effect Tick {
  fn tick() -> Float
}

fn main() {
  with Clock { (use Tick).tick() }
  ()
}
"#;
    let (analysis, output) = run_native("missing", missing, &mut CoreNative::default());
    assert!(output.is_none());
    assert_eq!(
        codes(&analysis),
        [(
            Some("E5001"),
            "external function `now` has no `@external(c, ...)` for target `native`"
        )]
    );

    let callback = r#"@external(c, "take")
pure fn take(f: fn(Int) -> Int) -> ()

fn main() { take(|x| x) }
"#;
    let (analysis, _) = run_native("callback", callback, &mut CoreNative::default());
    assert_eq!(
        codes(&analysis),
        [(
            Some("E5201"),
            "external function `take` takes a callback, which target `native` does not support yet"
        )]
    );

    let array = r#"import Std.Array.{Array}

@external(c, "sum")
pure fn sum(xs: Array[Int]) -> Int

fn main() {
  dbg(sum(Array.from_list([1])))
  ()
}
"#;
    let (analysis, output) = run_native("array", array, &mut CoreNative::default());
    assert!(output.is_none());
    assert_eq!(
        codes(&analysis),
        [(
            Some("E5204"),
            "external function `sum` takes `Array[Int]`, which target `native` does not support yet"
        )]
    );

    let http = r#"import Std.Http
import Std.Http.Request.{Request}
import Std.Http.Response.{Response}

@entry(Http.serve)
pub fn app(request: Request) -> Response {
  Response.new(200, request.url)
}
"#;
    let (analysis, _) = run_native("http", http, &mut CoreNative::default());
    assert_eq!(
        codes(&analysis),
        [(
            Some("E5203"),
            "HTTP services are not supported on target `native` yet"
        )]
    );
}

#[test]
fn cc_problems_are_e0907_e0908_and_point_to_emela_cc_args() {
    let main = "fn main() {\n  dbg(1)\n  ()\n}\n";

    let (analysis, output) = run_native(
        "no-cc",
        main,
        &mut CoreNative::with_cc("/nonexistent/emela-test-cc", &[]),
    );
    assert!(output.is_none());
    let found = codes(&analysis);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].0, Some("E9101"));
    assert!(
        found[0]
            .1
            .starts_with("cannot start `/nonexistent/emela-test-cc`")
    );
    assert_eq!(
        analysis.diagnostics[0].notes,
        [
            "help: install a C11 compiler and add it to PATH as `cc`, or set EMELA_CC to the compiler"
        ]
    );

    let (analysis, output) = run_native("bad-cc", main, &mut CoreNative::with_cc("false", &[]));
    assert!(output.is_none());
    assert_eq!(
        codes(&analysis),
        [(
            Some("E9103"),
            "`false` failed to compile the output of target `native`"
        )]
    );

    let (analysis, output) = run_native(
        "cc-with-flags",
        main,
        &mut CoreNative::with_cc("cc -fsanitize=address", &[]),
    );
    assert!(output.is_none());
    assert_eq!(
        codes(&analysis),
        [(
            Some("E9101"),
            "cannot start `cc -fsanitize=address`: No such file or directory (os error 2)"
        )]
    );
    assert_eq!(
        analysis.diagnostics[0].notes,
        ["help: EMELA_CC names only the compiler; pass flags in EMELA_CC_ARGS"]
    );
}

/// `[target.native.cc]`: one invocation compiles and links every source, and the flags of
/// `EMELA_CC_ARGS` come at the end of the command line, after every source file. The LLVM object
/// is passed alongside the runtime C source.
#[test]
fn cc_args_come_after_the_object_and_sources() {
    let dir = out_dir("cc-args");
    std::fs::create_dir_all(&dir).unwrap();
    let cc = dir.join("record-cc");
    let log = dir.join("args.txt");
    std::fs::write(
        &cc,
        format!(
            "#!/bin/sh\nprintf '%s\\n' \"$@\" > '{}'\ntouch main\n",
            log.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&cc, std::fs::Permissions::from_mode(0o755)).unwrap();
    let (fs, input) = project("fn main() {\n  dbg(1)\n  ()\n}\n");
    let out = dir.join("out");
    let (analysis, entry) = build(
        &fs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut CoreNative::with_cc(&cc, &["-std=c23", "-lsqlite3"]),
        &out,
    );
    assert_eq!(codes(&analysis), []);
    assert_eq!(entry.unwrap(), out.join(C_EXECUTABLE));
    assert!(out.join("emela.h").exists());
    let args = std::fs::read_to_string(&log).unwrap();
    let args: Vec<&str> = args.lines().collect();
    assert!(args.contains(&"main.o"), "{args:?}");
    assert!(!args.contains(&"main.bc"), "{args:?}");
    assert!(!args.contains(&"-flto=thin"), "{args:?}");
    assert!(args.contains(&"emela_runtime.c"), "{args:?}");
    let last_source = args
        .iter()
        .rposition(|a| a.ends_with(".o") || a.ends_with(".c"))
        .unwrap();
    assert_eq!(&args[args.len() - 2..], ["-std=c23", "-lsqlite3"]);
    assert!(last_source < args.len() - 2, "{args:?}");
    assert!(args.contains(&"-lm"), "{args:?}");
    assert!(args.contains(&"-std=c11"), "{args:?}");
    assert!(args.contains(&"-pthread"), "{args:?}");
    assert!(args.contains(&"-I."), "{args:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

const HOST_PROGRAM: &str = r##"import Std.Console.{Console, SystemConsole}

@external(c, "./host.c", "host_add")
pure fn host_add(a: Int, b: Int) -> Int

fn main() {
  with SystemConsole {
    console = use Console
    console.print_line("#{host_add(20, 22)}")
  }
}
"##;

const HOST_C: &str = r#"#include <stdint.h>
#include "emela.h"

int32_t host_add(int32_t a, int32_t b) { return a + b; }
"#;

#[test]
fn host_c_is_compiled_with_emela_h_where_it_is() {
    if !have_cc() {
        return;
    }
    let (dir, input) = disk_project("host", HOST_PROGRAM, HOST_C);
    let options = RunOptions {
        out_dir: dir.join("out"),
        js_host: emela_driver::js_host_program(),
        args: Vec::new(),
        output: Output::Capture,
    };
    let (analysis, output) = run(
        &OsFs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut leak_checked(),
        &options,
        |_, _| {},
    );
    assert!(
        !dir.join("out/host.c").exists(),
        "host.c must not be copied"
    );
    assert!(
        dir.join("out/emela_core/std/console.c").is_file(),
        "the bundled C source used by Console is emitted and linked"
    );
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(codes(&analysis), []);
    let output = output.unwrap();
    assert_eq!(text(&output.stdout), "42\n");
    assert_eq!(text(&output.stderr), "");
    assert_eq!(output.code, 0);
}

const EXPORT_EMEL: &str = r##"@export(c, "add")
fn add(a: Int, b: Int) -> Int { a + b }

@external(c, "./host.c", "host_check")
pure fn host_check() -> Int

fn main() {
  dbg(host_check())
  ()
}
"##;

const EXPORT_C: &str = r#"#include <stdint.h>
#include <stdio.h>

#include "emela.h"

int32_t add(int32_t a, int32_t b);

__attribute__((constructor)) static void before_main(void) {
  printf("%d\n", add(2, 3));
  fflush(stdout);
}

int32_t host_check(void) { return 7; }
"#;

#[test]
fn exported_functions_are_called_from_c_with_leak_check() {
    if !have_cc() {
        return;
    }
    let (dir, input) = disk_project("export", EXPORT_EMEL, EXPORT_C);
    let options = RunOptions {
        out_dir: dir.join("out"),
        js_host: emela_driver::js_host_program(),
        args: Vec::new(),
        output: Output::Capture,
    };
    let (analysis, output) = run(
        &OsFs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut sanitized(),
        &options,
        |_, _| {},
    );
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(codes(&analysis), []);
    let output = output.unwrap();
    assert_eq!(
        (text(&output.stdout), text(&output.stderr), output.code),
        ("5\n", "7\n", 0)
    );
}

const BYTES_EMEL: &str = r##"import Std.Bytes.{Bytes}
import Std.Console.{Console, SystemConsole}

@external(c, "./host.c", "host_reverse")
pure fn host_reverse(b: Bytes) -> Bytes

fn main() {
  with SystemConsole {
    console = use Console
    console.print_line(Bytes.to_hex(host_reverse(Bytes.hex("0102"))))
  }
}
"##;

const BYTES_C: &str = r#"#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#include "emela.h"

em_bytes host_reverse(const uint8_t *data, size_t len) {
  em_bytes r = {NULL, len};
  if (len == 0) return r;
  r.data = malloc(len);
  for (size_t i = 0; i < len; i++) r.data[i] = data[len - 1 - i];
  return r;
}
"#;

#[test]
fn bytes_external_uses_emela_h_and_passes_the_leak_check() {
    if !have_cc() {
        return;
    }
    let (dir, input) = disk_project("bytes", BYTES_EMEL, BYTES_C);
    let options = RunOptions {
        out_dir: dir.join("out"),
        js_host: emela_driver::js_host_program(),
        args: Vec::new(),
        output: Output::Capture,
    };
    let (analysis, output) = run(
        &OsFs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut sanitized(),
        &options,
        |_, _| {},
    );
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(codes(&analysis), []);
    let output = output.unwrap();
    assert_eq!(text(&output.stdout), "0201\n");
    assert_eq!(text(&output.stderr), "");
    assert_eq!(output.code, 0);
}

const SUSPEND_EMEL: &str = r##"import Std.Console.{Console, SystemConsole}

@external(c, "./host.c", "host_double")
suspend fn host_double(n: Int) -> Int

effect Host {
  suspend fn double(n: Int) -> Int
}

handler CHost: Host {
  fn double(n) { host_double(n) }
}

fn main() {
  with SystemConsole, CHost {
    console = use Console
    host = use Host
    console.print_line("#{host.double(21)}")
  }
}
"##;

const SUSPEND_C: &str = r#"#include <stdint.h>

#include "emela.h"

static void wake(em_task *task, void *ctx) {
  em_complete_int(task, (int32_t)(intptr_t)ctx * 2);
}

void host_double(int32_t n, em_task *task) {
  em_after(1, task, wake, (void *)(intptr_t)n);
  em_on_cancel(task, wake, (void *)(intptr_t)n);
}
"#;

#[test]
fn suspend_external_completes_later_with_leak_check() {
    if !have_cc() {
        return;
    }
    let (dir, input) = disk_project("suspend", SUSPEND_EMEL, SUSPEND_C);
    let options = RunOptions {
        out_dir: dir.join("out"),
        js_host: emela_driver::js_host_program(),
        args: Vec::new(),
        output: Output::Capture,
    };
    let (analysis, output) = run(
        &OsFs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut leak_checked(),
        &options,
        |_, _| {},
    );
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(codes(&analysis), []);
    let output = output.unwrap();
    assert_eq!(text(&output.stdout), "42\n");
    assert_eq!(text(&output.stderr), "");
    assert_eq!(output.code, 0);
}

/// A measurement build (`-DEMELA_ALLOC_STATS`) keeps the runtime guard reads, so allocations on
/// the fast path are counted too. The loop reuses bins many times; a build with the guards folded
/// away would only count the first batch. Runs on both the Clang ThinLTO path and the object
/// fallback path when those compilers are available.
#[test]
fn allocation_stats_build_selects_the_runtime_guard() {
    if !have_cc() {
        return;
    }
    let main = r##"import Std.Console.{Console, SystemConsole}

@external(c, "./host.c", "host_n")
pure fn host_n(n: Int) -> Int

fn build(n: Int) -> List[Int] {
  if n == 0 { [] } else { [n, ..build(n - 1)] }
}

fn repeat(k: Int) -> Int {
  if k == 0 { 0 } else {
    xs = build(host_n(10))
    List.length(xs) + repeat(k - 1)
  }
}

fn main() {
  total = repeat(100)
  with SystemConsole {
    console = use Console
    console.print_line("#{total}")
  }
  ()
}
"##;
    let host =
        "#include <stdint.h>\n#include \"emela.h\"\nint32_t host_n(int32_t n) { return n; }\n";
    let mut compilers: Vec<(String, PathBuf, Vec<String>)> = Vec::new();
    let (cc, flags) = cc_command();
    compilers.push(("selected".to_owned(), cc, flags));
    if Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        compilers.push(("clang".to_owned(), PathBuf::from("clang"), Vec::new()));
    }
    for (index, (label, cc, mut flags)) in compilers.into_iter().enumerate() {
        flags.push("-DEMELA_ALLOC_STATS".to_owned());
        let flags_refs: Vec<&str> = flags.iter().map(String::as_str).collect();
        let (dir, input) = disk_project(&format!("alloc-stats-{index}"), main, host);
        let options = RunOptions {
            out_dir: dir.join("out"),
            js_host: emela_driver::js_host_program(),
            args: Vec::new(),
            output: Output::Capture,
        };
        let (analysis, output) = run(
            &OsFs,
            &input,
            &mut Lower::default().with_target(Target::Native),
            &mut CoreNative::with_cc(cc, &flags_refs),
            &options,
            |_, _| {},
        );
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(codes(&analysis), [], "{label}");
        let output = output.unwrap();
        assert_eq!(text(&output.stdout), "1000\n", "{label}");
        let cons = text(&output.stderr)
            .lines()
            .find_map(|line| {
                line.strip_prefix("emela-alloc cons ")
                    .and_then(|n| n.parse::<u64>().ok())
            })
            .unwrap_or_else(|| panic!("{label}: no cons count in {:?}", text(&output.stderr)));
        assert!(
            cons >= 500,
            "{label}: fast-path cons allocations were not counted: {cons}\n{}",
            text(&output.stderr)
        );
    }
}

/// An AddressSanitizer build keeps the runtime guard reads and runs on both link paths when the
/// compiler and the machine support ASan (the probe is skipped otherwise).
#[test]
fn asan_builds_run_on_both_link_paths() {
    if !have_cc() {
        return;
    }
    let dir = out_dir("asan-probe");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("probe.c"), "int main(void) { return 0; }\n").unwrap();
    let asan_works = |cc: &Path| {
        let probe = dir.join("probe");
        let _ = std::fs::remove_file(&probe);
        let built = Command::new(cc)
            .args(["-fsanitize=address", "-g", "probe.c", "-o"])
            .arg(&probe)
            .current_dir(&dir)
            .output();
        if !built.is_ok_and(|o| o.status.success()) {
            return false;
        }
        let mut child = match Command::new(&probe)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()
        {
            Ok(child) => child,
            Err(_) => return false,
        };
        let start = std::time::Instant::now();
        loop {
            match child.try_wait() {
                Ok(Some(status)) => return status.success(),
                Ok(None) if start.elapsed() < std::time::Duration::from_secs(10) => {
                    std::thread::sleep(std::time::Duration::from_millis(10));
                }
                _ => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return false;
                }
            }
        }
    };
    let (selected, _) = cc_command();
    let mut compilers = vec![selected];
    if Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
    {
        compilers.push(PathBuf::from("clang"));
    }
    compilers.dedup();
    for (index, cc) in compilers.into_iter().enumerate() {
        if !asan_works(&cc) {
            eprintln!("skipping ASan for `{}`: probe failed", cc.display());
            continue;
        }
        let (analysis, output) = run_native(
            &format!("asan-{index}"),
            "fn main() {\n  dbg(6 * 7)\n  ()\n}\n",
            &mut CoreNative::with_cc(&cc, &["-fsanitize=address"]),
        );
        assert_eq!(codes(&analysis), [], "{}", cc.display());
        let output = output.unwrap();
        assert_eq!(text(&output.stderr), "42\n", "{}", cc.display());
        assert_eq!(output.code, 0, "{}", cc.display());
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A profiling build passes `-g -fno-omit-frame-pointer` to the C compiler and writes the
/// symbols table of the LLVM functions; an earlier table in the output directory must not
/// survive.
#[test]
fn profiling_build_uses_profile_flags_and_writes_a_valid_table() {
    if !have_cc() {
        return;
    }
    let (real_cc, _) = cc_command();
    let dir = out_dir("profiling");
    std::fs::create_dir_all(&dir).unwrap();
    let log = dir.join("invocations.log");
    let wrapper = dir.join("wrap-cc");
    std::fs::write(
        &wrapper,
        format!(
            "#!/bin/sh\nprintf '%s\\n' \"$@\" >> '{}'\nexec '{}' \"$@\"\n",
            log.display(),
            real_cc.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();

    let out = dir.join("out");
    std::fs::create_dir_all(&out).unwrap();
    std::fs::write(out.join(SYMBOLS_FILE), "stale\tstale\tMain.stale\n").unwrap();

    let (fs, input) = project("fn main() {\n  dbg(1)\n  ()\n}\n");
    let (analysis, entry) = build(
        &fs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut CoreNative::with_cc(&wrapper, &[]).with_profiling(true),
        &out,
    );
    assert_eq!(codes(&analysis), []);
    let entry = entry.unwrap();
    let args = std::fs::read_to_string(&log).unwrap();
    assert!(args.contains("-g"), "{args}");
    assert!(args.contains("-fno-omit-frame-pointer"), "{args}");

    let table = std::fs::read_to_string(out.join(SYMBOLS_FILE)).unwrap();
    assert!(!table.contains("stale"), "{table}");
    assert!(
        table.lines().any(|l| l.starts_with("Main.main\t")),
        "{table}"
    );
    assert!(
        table.lines().any(|l| l.starts_with("Main.main$entry\t")),
        "{table}"
    );
    for line in table.lines() {
        let row: Vec<&str> = line.split('\t').collect();
        assert_eq!(row.len(), 4, "{row:?}");
        assert!(row[0].starts_with(row[2]), "{row:?}");
        let plain = |c: char| c.is_ascii_alphanumeric() || "_.$".contains(c);
        assert!(row[0].chars().all(plain), "{row:?}");
    }
    let ran = Command::new(&entry).output().unwrap();
    assert_eq!(text(&ran.stderr), "1\n");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Writes fake C compilers in `dir` that report `version` for `--version`, log their arguments
/// to `log`, and create `main` (without compiling). `extra` runs before the final success.
fn fake_compiler(dir: &Path, name: &str, version: &str, extra: &str) -> (PathBuf, PathBuf) {
    let log = dir.join(format!("{name}.args"));
    let path = dir.join(name);
    std::fs::write(
        &path,
        format!(
            "#!/bin/sh\nif [ \"$1\" = --version ]; then echo '{version}'; exit 0; fi\nprintf '%s\\n' \"$@\" >> '{}'\n{extra}\ntouch main\n",
            log.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    (path, log)
}

fn args_of(log: &Path) -> Vec<String> {
    std::fs::read_to_string(log)
        .unwrap_or_default()
        .lines()
        .map(str::to_owned)
        .collect()
}

/// A Clang-compatible selected compiler links `main.bc` and the C sources with `-flto=thin`;
/// any other compiler links `main.o` and the C sources without `-flto=thin`. Both keep
/// `EMELA_CC_ARGS` last, and Clang detection reads standard error too.
#[test]
fn clang_uses_bitcode_thinlto_and_other_compilers_fall_back_to_the_object() {
    let dir = out_dir("compiler-paths");
    std::fs::create_dir_all(&dir).unwrap();
    let (clang, clang_log) = fake_compiler(&dir, "fake-clang", "clang version 23.0.0", "");
    let (gcc, gcc_log) = fake_compiler(&dir, "fake-gcc", "gcc (GCC) 16.0.0", "");
    let stderr_clang = dir.join("stderr-clang");
    let stderr_log = dir.join("stderr-clang.args");
    std::fs::write(
        &stderr_clang,
        format!(
            "#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'Apple clang version 17' >&2; exit 0; fi\nprintf '%s\\n' \"$@\" >> '{}'\ntouch main\n",
            stderr_log.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&stderr_clang, std::fs::Permissions::from_mode(0o755)).unwrap();

    let main = "fn main() {\n  dbg(1)\n  ()\n}\n";
    for (name, cc, log, expect_lto) in [
        ("clang", &clang, &clang_log, true),
        ("stderr-clang", &stderr_clang, &stderr_log, true),
        ("gcc", &gcc, &gcc_log, false),
    ] {
        let out = dir.join(format!("out-{name}"));
        let (fs, input) = project(main);
        let (analysis, entry) = build(
            &fs,
            &input,
            &mut Lower::default().with_target(Target::Native),
            &mut CoreNative::with_cc(cc, &["-std=c23", "-lsqlite3"]),
            &out,
        );
        assert_eq!(codes(&analysis), [], "{name}");
        assert_eq!(entry.unwrap(), out.join(C_EXECUTABLE), "{name}");
        let args = args_of(log);
        assert_eq!(
            &args[args.len() - 2..],
            ["-std=c23", "-lsqlite3"],
            "{name}: {args:?}"
        );
        if expect_lto {
            assert!(args.contains(&"main.bc".to_owned()), "{name}: {args:?}");
            assert!(!args.contains(&"main.o".to_owned()), "{name}: {args:?}");
            assert!(args.contains(&"-flto=thin".to_owned()), "{name}: {args:?}");
        } else {
            assert!(args.contains(&"main.o".to_owned()), "{name}: {args:?}");
            assert!(!args.contains(&"main.bc".to_owned()), "{name}: {args:?}");
            assert!(!args.contains(&"-flto=thin".to_owned()), "{name}: {args:?}");
        }
        let last_source = args
            .iter()
            .rposition(|a| a.ends_with(".o") || a.ends_with(".c") || a.ends_with(".bc"))
            .unwrap();
        assert!(last_source < args.len() - 2, "{name}: {args:?}");
        assert!(args.contains(&"-lm".to_owned()), "{name}: {args:?}");
        assert!(args.contains(&"-std=c11".to_owned()), "{name}: {args:?}");
        assert!(
            args.contains(&"-ffp-contract=off".to_owned()),
            "{name}: {args:?}"
        );
        assert!(
            args.contains(&"-fno-strict-aliasing".to_owned()),
            "{name}: {args:?}"
        );
        assert!(args.contains(&"-pthread".to_owned()), "{name}: {args:?}");
        assert!(args.contains(&"-I.".to_owned()), "{name}: {args:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// If the Clang-compatible compiler's ThinLTO link fails, the build falls back to the object
/// link path with the same compiler instead of failing.
#[test]
fn clang_thinlto_failure_falls_back_to_the_object_link() {
    let dir = out_dir("thinlto-fallback");
    std::fs::create_dir_all(&dir).unwrap();
    let log = dir.join("fallback.args");
    let cc = dir.join("clang-that-rejects-lto");
    std::fs::write(
        &cc,
        format!(
            "#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'clang version 23.0.0'; exit 0; fi\nprintf '%s\\n' \"$@\" >> '{}'\ncase \" $* \" in *\" -flto=thin \"*) echo 'thinlto plugin missing' >&2; exit 1;; esac\ntouch main\n",
            log.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&cc, std::fs::Permissions::from_mode(0o755)).unwrap();
    let (fs, input) = project("fn main() {\n  dbg(1)\n  ()\n}\n");
    let out = dir.join("out");
    let (analysis, entry) = build(
        &fs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut CoreNative::with_cc(&cc, &[]),
        &out,
    );
    assert_eq!(codes(&analysis), []);
    assert_eq!(entry.unwrap(), out.join(C_EXECUTABLE));
    let args = args_of(&log);
    assert!(args.contains(&"-flto=thin".to_owned()), "{args:?}");
    assert!(args.contains(&"main.bc".to_owned()), "{args:?}");
    assert!(args.contains(&"main.o".to_owned()), "{args:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A real compiler integration: when `compiler` is available, wrap it, run a program with the
/// leak check, and verify the link command used the expected path.
fn real_compiler_integration(compiler: &str, expect_lto: bool) {
    let version = Command::new(compiler).arg("--version").output();
    if !version.is_ok_and(|o| o.status.success()) {
        eprintln!("skipping: `{compiler}` is not available");
        return;
    }
    let dir = out_dir(&format!("real-{compiler}"));
    std::fs::create_dir_all(&dir).unwrap();
    let log = dir.join("invocations.args");
    let wrapper = dir.join("wrap-cc");
    std::fs::write(
        &wrapper,
        format!(
            "#!/bin/sh\nif [ \"$1\" = --version ]; then exec '{compiler}' \"$@\"; fi\nprintf '%s\\n' \"$@\" >> '{}'\nexec '{compiler}' \"$@\"\n",
            log.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    let main = "fn main() {\n  dbg(6 * 7)\n  ()\n}\n";
    let (analysis, output) = run_native(
        &format!("real-{compiler}-run"),
        main,
        &mut CoreNative::with_cc(&wrapper, &["-DEMELA_LEAK_CHECK"]),
    );
    assert_eq!(codes(&analysis), [], "{compiler}");
    let output = output.unwrap();
    assert_eq!(text(&output.stderr), "42\n", "{compiler}");
    assert_eq!(output.code, 0, "{compiler}");
    let args = args_of(&log);
    assert_eq!(
        args.contains(&"-flto=thin".to_owned()),
        expect_lto,
        "{compiler}: {args:?}"
    );
    if expect_lto {
        assert!(args.contains(&"main.bc".to_owned()), "{compiler}: {args:?}");
        assert!(!args.contains(&"main.o".to_owned()), "{compiler}: {args:?}");
    } else {
        assert!(args.contains(&"main.o".to_owned()), "{compiler}: {args:?}");
        assert!(
            !args.contains(&"main.bc".to_owned()),
            "{compiler}: {args:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn real_clang_uses_thinlto_and_passes_the_leak_check() {
    real_compiler_integration("clang", true);
}

#[test]
fn real_gcc_falls_back_to_the_object_and_passes_the_leak_check() {
    real_compiler_integration("gcc", false);
}

/// Profiling builds keep the profile flags on the ThinLTO path too.
#[test]
fn profiling_with_clang_keeps_profile_flags_and_thinlto() {
    let dir = out_dir("profiling-clang");
    std::fs::create_dir_all(&dir).unwrap();
    let (clang, log) = fake_compiler(&dir, "profiling-clang", "clang version 23.0.0", "");
    let out = dir.join("out");
    std::fs::create_dir_all(&out).unwrap();
    std::fs::write(out.join(SYMBOLS_FILE), "stale\tstale\tMain.stale\n").unwrap();
    let (fs, input) = project("fn main() {\n  dbg(1)\n  ()\n}\n");
    let (analysis, entry) = build(
        &fs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut CoreNative::with_cc(&clang, &[]).with_profiling(true),
        &out,
    );
    assert_eq!(codes(&analysis), []);
    assert!(entry.is_some());
    let args = args_of(&log);
    for flag in ["-g", "-fno-omit-frame-pointer", "-flto=thin", "main.bc"] {
        assert!(args.contains(&flag.to_owned()), "{flag}: {args:?}");
    }
    let table = std::fs::read_to_string(out.join(SYMBOLS_FILE)).unwrap();
    assert!(!table.contains("stale"), "{table}");
    assert!(
        table.lines().any(|l| l.starts_with("Main.main\t")),
        "{table}"
    );
    assert!(
        table.lines().any(|l| l.starts_with("Main.main$entry\t")),
        "{table}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A profiling build links and runs with a real Clang (ThinLTO) and GCC (object fallback),
/// keeps the leak check, writes the symbols table, and the executable carries the symbols.
fn real_compiler_profile_build(compiler: &str, expect_lto: bool) {
    let version = Command::new(compiler).arg("--version").output();
    if !version.is_ok_and(|o| o.status.success()) {
        eprintln!("skipping: `{compiler}` is not available");
        return;
    }
    let dir = out_dir(&format!("real-profile-{compiler}"));
    std::fs::create_dir_all(&dir).unwrap();
    let log = dir.join("invocations.args");
    let wrapper = dir.join("wrap-cc");
    std::fs::write(
        &wrapper,
        format!(
            "#!/bin/sh\nif [ \"$1\" = --version ]; then exec '{compiler}' \"$@\"; fi\nprintf '%s\\n' \"$@\" >> '{}'\nexec '{compiler}' \"$@\"\n",
            log.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    let out = dir.join("out");
    std::fs::create_dir_all(&out).unwrap();
    let main = "fn main() {\n  dbg(6 * 7)\n  ()\n}\n";
    let (fs, input) = project(main);
    let (analysis, entry) = build(
        &fs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut CoreNative::with_cc(&wrapper, &["-DEMELA_LEAK_CHECK"]).with_profiling(true),
        &out,
    );
    assert_eq!(codes(&analysis), [], "{compiler}");
    let entry = entry.expect("entry");
    let args = args_of(&log);
    for flag in ["-g", "-fno-omit-frame-pointer"] {
        assert!(
            args.contains(&flag.to_owned()),
            "{compiler}: {flag}: {args:?}"
        );
    }
    assert_eq!(
        args.contains(&"-flto=thin".to_owned()),
        expect_lto,
        "{compiler}: {args:?}"
    );
    if expect_lto {
        assert!(args.contains(&"main.bc".to_owned()), "{compiler}: {args:?}");
        assert!(!args.contains(&"main.o".to_owned()), "{compiler}: {args:?}");
    } else {
        assert!(args.contains(&"main.o".to_owned()), "{compiler}: {args:?}");
        assert!(
            !args.contains(&"main.bc".to_owned()),
            "{compiler}: {args:?}"
        );
    }
    let table = std::fs::read_to_string(out.join(SYMBOLS_FILE)).unwrap();
    assert!(
        table.lines().any(|l| l.starts_with("Main.main\t")),
        "{compiler}: {table}"
    );
    assert!(
        table.lines().any(|l| l.starts_with("Main.main$entry\t")),
        "{compiler}: {table}"
    );
    match Command::new("nm").arg(&entry).output() {
        Ok(nm) if nm.status.success() => {
            let nm = String::from_utf8_lossy(&nm.stdout).into_owned();
            assert!(
                nm.contains(" Main.main\n") || nm.contains(" Main.main\r"),
                "{compiler}: {nm}"
            );
            assert!(
                nm.contains(" Main.main$entry\n") || nm.contains(" Main.main$entry\r"),
                "{compiler}: {nm}"
            );
        }
        Ok(nm) => eprintln!(
            "skipping nm check for {compiler}: {}",
            String::from_utf8_lossy(&nm.stderr)
        ),
        Err(err) => eprintln!("skipping nm check for {compiler}: {err}"),
    }
    let ran = Command::new(&entry)
        .env("EMELA_LEAK_CHECK", "1")
        .output()
        .unwrap();
    assert_eq!(text(&ran.stderr), "42\n", "{compiler}");
    assert_eq!(ran.status.code(), Some(0), "{compiler}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn real_clang_profile_build_uses_thinlto_and_passes_the_leak_check() {
    real_compiler_profile_build("clang", true);
}

#[test]
fn real_gcc_profile_build_uses_the_object_and_passes_the_leak_check() {
    real_compiler_profile_build("gcc", false);
}
