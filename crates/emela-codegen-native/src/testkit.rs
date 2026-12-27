//! Shared test kit: Emela source → Core → NIR → object → linked executable → output.
//!
//! Backends call [`build`] with their `emit(module, options) -> Result<Vec<u8>, E>` function to
//! run the same programs as `emela-codegen-c`'s test suite and compare stdout, stderr and exit
//! status with the C backend.

use std::path::Path;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

use emela_core::Roots;

#[path = "../../emela-core/tests/support/mod.rs"]
mod support;

use crate::{Entry, NativeError, Options, link};

/// The host side of `print`, of `sleep` and `never`, and of the unsigned test functions, matching
/// `crates/emela-codegen-c/tests/common/mod.rs`.
pub const HELPER: &str = r#"#include <stdio.h>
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

pub const PRELUDE: &str = r#"@external(js, "console.log")
@external(c, "emela_test_print")
pure fn print(s: String) -> ()
"#;

#[derive(Debug)]
pub struct Built {
    pub exe: std::path::PathBuf,
    pub dir: std::path::PathBuf,
    pub nir: emela_nir::Module,
}

/// Lowers `src` to a Core module (built for the `c` target, as `emela build` does).
pub fn to_core(src: &str) -> emela_core::Module {
    support::try_lower_for(&[("main.emel", src)], Roots::Exported, "c", true)
        .unwrap_or_else(|e| panic!("lowering failed: {e:#?}"))
}

/// Compiles a Core module to NIR and then to an ELF object with `emit`, links it with the fixed
/// runtime and `HELPER`, and returns the executable.
pub fn build<E, F>(
    core: &emela_core::Module,
    entry: &Entry,
    options: Options,
    emit: F,
) -> Result<Built, Vec<NativeError>>
where
    E: std::fmt::Display,
    F: FnOnce(&emela_nir::Module) -> Result<Vec<u8>, E>,
{
    let prepared = crate::prepare::prepare(core, entry, options)?;
    let out = crate::lower(&prepared)?;
    let bytes = emit(&out.nir).map_err(|e| {
        vec![NativeError::new(
            crate::NativeErrorKind::Internal,
            format!("object emission failed: {e}"),
        )]
    })?;
    let dir = std::env::temp_dir().join(format!(
        "emela-native-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let obj = dir.join("program.o");
    std::fs::write(&obj, bytes).unwrap();
    std::fs::write(dir.join("helper.c"), HELPER).unwrap();
    let exe = dir.join("program.bin");
    let mut host_files = out.host_files.clone();
    host_files.push(dir.join("helper.c").to_string_lossy().into_owned());
    link(
        &dir,
        &[&obj],
        &out.bundled,
        &host_files,
        &exe,
        &["-std=c11", "-pthread", "-g", "-O1", "-DEMELA_LEAK_CHECK"],
    )
    .map_err(|e| vec![NativeError::new(crate::NativeErrorKind::Internal, e)])?;
    Ok(Built {
        exe,
        dir,
        nir: out.nir,
    })
}

/// The result of running an executable.
#[derive(Debug, Clone)]
pub struct RunResult {
    pub stdout: String,
    pub stderr: String,
    pub code: i32,
}

impl RunResult {
    pub fn output(&self) -> String {
        self.stdout.trim_end().to_owned()
    }
}

/// Runs the executable with `EMELA_LEAK_CHECK=1` and a timeout.
pub fn run(exe: &Path) -> RunResult {
    let mut child = Command::new(exe)
        .env("EMELA_LEAK_CHECK", "1")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn");
    let start = Instant::now();
    let output: Output = loop {
        match child.try_wait() {
            Ok(Some(_)) => break child.wait_with_output().unwrap(),
            Ok(None) if start.elapsed() < Duration::from_secs(20) => {
                std::thread::sleep(Duration::from_millis(5));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                panic!("program timed out");
            }
        }
    };
    RunResult {
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        code: output.status.code().unwrap_or(-1),
    }
}

/// Compiles `src`, runs it, and returns stdout without the trailing newline.
pub fn run_source<E, F>(src: &str, entry: &Entry, emit: F) -> Result<RunResult, Vec<NativeError>>
where
    E: std::fmt::Display,
    F: FnOnce(&emela_nir::Module) -> Result<Vec<u8>, E>,
{
    let core = to_core(src);
    let built = build(&core, entry, Options::default(), emit)?;
    Ok(run(&built.exe))
}
