//! The shared native code generation pipeline: RefCounted LIR → NIR → ELF object → executable.
//!
//! This crate owns everything that LLVM and Cranelift must agree on: the pipeline from Core to
//! [`emela_lir::Stage::RefCounted`], the fixed runtime ABI and layout of static data, the single
//! lowering from LIR to [`emela_nir::Module`], the fixed C runtime and shim, linking, and a test
//! kit. It defines no new language semantics: LIR remains the lowest language IR, and NIR is the
//! target-neutral runtime-level IR shared by the native backends.

pub mod prepare;
pub mod testkit;

use std::path::{Path, PathBuf};
use std::process::Command;

/// The start of a test result line (the same as the C and JS test runners').
pub const TEST_EVENT_PREFIX: &str = "\u{1e}emela-test ";
pub use emela_runtime_c::BUNDLED_DIR;
pub use emela_runtime_c::EMELA_H;
pub use emela_runtime_c::EMELA_H_FILE;
pub use emela_runtime_c::RUNTIME_C;
pub use emela_runtime_c::RUNTIME_C_FILE;
pub use emela_runtime_c::RUNTIME_H;
pub use emela_runtime_c::RUNTIME_H_FILE;
pub use prepare::{Entry, Options, Prepared, TestEntry};

/// The fixed non-inline shim for the runtime header's `static inline` helpers.
pub const SHIM_C: &str = include_str!("emela_native_rt.c");
pub const SHIM_C_FILE: &str = "emela_native_rt.c";

pub use emela_nir::{LowerError as NativeError, LowerErrorKind as NativeErrorKind, Output, Run};

/// Lowers a prepared LIR module to NIR.
pub fn lower(prepared: &Prepared) -> Result<Output, Vec<NativeError>> {
    emela_nir::lower(&prepared.lir, &prepared.entry, &prepared.scheduler)
}

/// Links one or more ELF objects with the fixed runtime and the program's host C files into an
/// executable at `exe`. Writes the runtime header and `emela.h` into `dir` for the host files.
pub fn link(
    dir: &Path,
    objects: &[&Path],
    bundled: &[(String, String)],
    host_files: &[String],
    exe: &Path,
    cflags: &[&str],
) -> Result<(), String> {
    std::fs::write(dir.join(RUNTIME_H_FILE), RUNTIME_H).map_err(|e| e.to_string())?;
    std::fs::write(dir.join(EMELA_H_FILE), EMELA_H).map_err(|e| e.to_string())?;
    let runtime = dir.join(RUNTIME_C_FILE);
    let shim = dir.join(SHIM_C_FILE);
    std::fs::write(&runtime, RUNTIME_C).map_err(|e| e.to_string())?;
    std::fs::write(&shim, SHIM_C).map_err(|e| e.to_string())?;
    let mut bundled_dir = dir.join(BUNDLED_DIR);
    for (path, contents) in bundled {
        let target = bundled_dir.join(path);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        std::fs::write(target, contents).map_err(|e| e.to_string())?;
    }
    let _ = &mut bundled_dir;

    let mut cmd = Command::new("cc");
    cmd.args(cflags);
    cmd.arg("-fno-strict-aliasing").arg("-I").arg(dir);
    for obj in objects {
        cmd.arg(obj);
    }
    cmd.arg(&runtime).arg(&shim);
    for (path, _) in bundled {
        cmd.arg(dir.join(BUNDLED_DIR).join(path));
    }
    for f in host_files {
        cmd.arg(PathBuf::from(f));
    }
    cmd.arg("-lm").arg("-o").arg(exe);
    let out = cmd.output().map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!(
            "cc failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}
