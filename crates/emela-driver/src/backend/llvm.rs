//! The native target (`[target.native]`): the output stage that turns the Core IR into an LLVM
//! ELF object with emela-codegen-llvm, compiles the fixed C runtime and hosts with the C compiler
//! of the machine and links the executable.
//!
//! [`CoreC`](crate::CoreC) remains the C-source-emitting backend for the C regression tests; the
//! CLI and `emela compiler` build the native target with [`CoreNative`]. Both backends share the
//! C compiler selection, flags, diagnostics and profiling conventions.

use std::path::{Path, PathBuf};

use emela_codegen_c::{
    BUNDLED_DIR, EMELA_H, EMELA_H_FILE, RUNTIME_C, RUNTIME_C_FILE, RUNTIME_H, RUNTIME_H_FILE,
};
use emela_codegen_llvm::{
    AllocGuard, EmitOptions, Entry, Error, ErrorKind, LlvmOutput, OptLevel, TestEntry,
    compile_with_options,
};
use emela_lir::Symbol;

use crate::backend::c::{
    PROFILING_CC_FLAGS, build_executable, build_executable_with_lto, is_clang_compatible,
};
use crate::backend::testing::{TestBackend, TestModule};
use crate::check::analysis::Analysis;
use crate::diagnostic::Diagnostic;
use crate::diagnostic::code;
use crate::output::{BuildOutput, OutputFile};
use crate::pipeline::{Backend, Runner};
use crate::profile::{Profiler, SYMBOLS_FILE, symbols_table};

/// The program's ELF object in the output directory. Its name is implementation-defined
/// (`[target.native.output]`).
pub const NATIVE_OBJECT_FILE: &str = "main.o";

/// The program's ThinLTO-ready LLVM bitcode in the output directory. A Clang-compatible C
/// compiler links this together with the runtime and host C sources in one ThinLTO link; other
/// compilers link [`NATIVE_OBJECT_FILE`] instead.
pub const NATIVE_BITCODE_FILE: &str = "main.bc";

/// Turns the Core IR into an LLVM object and links it with the fixed C runtime and the host C
/// files (`emela build --target native`).
#[derive(Debug, Clone)]
pub struct CoreNative {
    /// The C sources and object files to link, relative to the output directory or absolute: set
    /// by `emit`.
    sources: Vec<PathBuf>,
    /// The C compiler and the flags passed after the sources; [`crate::cc_command`] if `None`.
    cc: Option<(PathBuf, Vec<String>)>,
    /// Whether the LIR optimisation passes run. On by default.
    optimize: bool,
    /// Which LIR passes run (see [`emela_lir::opt::Options`]). The default: the M3 memory passes
    /// that pay for themselves run, as do switch normalisation and closure devirtualisation with
    /// closure SRA; drop specialisation, reuse and record SRA do not.
    lir_options: emela_lir::opt::Options,
    /// Whether to make a profiling build and run it under the profiler (`[cmd.profile]`).
    profiling: bool,
    /// The profiler to start instead of the one of the operating system (tests).
    profiler_command: Option<PathBuf>,
    /// Precompiled `emela_runtime.o` to link instead of compiling `emela_runtime.c` (tests).
    /// `None` by default, so a normal build compiles the runtime together with the emitted C in
    /// one invocation (`[target.native.cc]`). Ignored for profiling builds.
    runtime_object: Option<PathBuf>,
    /// An explicit allocator guard mode, when the caller must not read the C compiler environment
    /// (`emela compiler emit`). `None` derives the mode from `cc` or `EMELA_CC_ARGS`.
    alloc_guard: Option<AllocGuard>,
    /// The symbols of the functions, in a profiling build: set by `emit`.
    symbols: Vec<Symbol>,
    /// The output directory and the executable, set by `finish`.
    built: Option<(PathBuf, PathBuf)>,
}

impl Default for CoreNative {
    fn default() -> Self {
        CoreNative {
            sources: Vec::new(),
            cc: None,
            optimize: true,
            lir_options: emela_lir::opt::Options::default(),
            profiling: false,
            profiler_command: None,
            runtime_object: None,
            alloc_guard: None,
            symbols: Vec::new(),
            built: None,
        }
    }
}

impl CoreNative {
    /// Links and compiles with the C compiler `cc` and the flags `flags`, passed where
    /// `EMELA_CC_ARGS` is, instead of [`crate::cc_command`] (tests).
    pub fn with_cc(cc: impl Into<PathBuf>, flags: &[&str]) -> Self {
        CoreNative {
            cc: Some((cc.into(), flags.iter().map(|f| (*f).to_owned()).collect())),
            ..CoreNative::default()
        }
    }

    /// Turns the LIR optimisation passes on or off (`emela build --no-opt`).
    pub fn with_optimize(mut self, optimize: bool) -> Self {
        self.optimize = optimize;
        self
    }

    /// Chooses which LIR passes run, for a test or a tool that needs a pass the default build
    /// leaves off (`emela_lir::opt::LirRules`). It does not change the default backend.
    pub fn with_lir_options(mut self, options: emela_lir::opt::Options) -> Self {
        self.lir_options = options;
        self
    }

    /// The C sources and objects to link after `emit`, relative to the output directory or
    /// absolute.
    pub(crate) fn sources(&self) -> &[PathBuf] {
        &self.sources
    }

    /// Makes a profiling build, and runs it under the profiler of the operating system
    /// (`emela build --profile` and the others, `[cmd.profile]`).
    pub fn with_profiling(mut self, profiling: bool) -> Self {
        self.profiling = profiling;
        self
    }

    /// Starts `command` as the profiler of a profiling build (tests).
    pub fn with_profiler_command(mut self, command: impl Into<PathBuf>) -> Self {
        self.profiler_command = Some(command.into());
        self
    }

    /// Links the precompiled runtime object at `path` instead of compiling `emela_runtime.c`
    /// (tests). Without this (the default), every build compiles the runtime together with the
    /// emitted C in one invocation (`[target.native.cc]`). Ignored for profiling builds, which
    /// pass extra flags to the compiler.
    pub fn with_runtime_object(mut self, path: impl Into<PathBuf>) -> Self {
        self.runtime_object = Some(path.into());
        self
    }

    /// Uses a fixed allocator guard mode instead of reading the C compiler environment. `emela
    /// compiler emit` reads neither `EMELA_CC` nor `EMELA_CC_ARGS` (`[cmd.compiler]`), so its
    /// normal-build object must not depend on flags from the environment.
    pub(crate) fn with_normal_alloc_guard(mut self) -> Self {
        self.alloc_guard = Some(AllocGuard::Normal);
        self
    }

    /// The allocator guard mode for this build: measurement (`-DEMELA_ALLOC_STATS`) and ASan
    /// builds keep the runtime guard loads; normal builds fold them away. The flags are those of
    /// `with_cc` when a test chose them, otherwise those of `EMELA_CC_ARGS`.
    fn alloc_guard(&self) -> AllocGuard {
        if let Some(guard) = self.alloc_guard {
            return guard;
        }
        let flags = match &self.cc {
            Some((_, flags)) => flags.clone(),
            None => crate::backend::c::cc_command().1,
        };
        if crate::backend::args_request_alloc_guard(&flags) {
            AllocGuard::Runtime
        } else {
            AllocGuard::Normal
        }
    }

    fn compile(
        &self,
        module: &emela_core::Module,
        entry: &Entry,
    ) -> Result<LlvmOutput, Vec<Diagnostic>> {
        let options = EmitOptions {
            opt: OptLevel::Default,
            alloc_guard: self.alloc_guard(),
            profiling: self.profiling,
            ..Default::default()
        };
        compile_with_options(module, entry, self.optimize, self.lir_options, options)
            .map_err(diagnostics)
    }

    fn profiler_of_build(&self) -> Option<Profiler> {
        let (out_dir, executable) = self.built.as_ref().filter(|_| self.profiling)?;
        Some(Profiler::new(
            self.profiler_command.clone(),
            out_dir,
            executable,
            self.symbols.clone(),
        ))
    }

    fn build(&mut self, out_dir: &Path) -> Result<PathBuf, Vec<Diagnostic>> {
        let (cc, flags) = self.cc.clone().unwrap_or_else(crate::cc_command);
        let extra: &[&str] = if self.profiling {
            &PROFILING_CC_FLAGS
        } else {
            &[]
        };
        let mut sources = self.sources.clone();
        if !self.profiling
            && let Some(object) = &self.runtime_object
            && let Some(slot) = sources
                .iter_mut()
                .find(|p| p.as_path() == Path::new(RUNTIME_C_FILE))
        {
            *slot = object.clone();
        }
        // A Clang-compatible selected compiler links the program bitcode and the runtime and
        // host C sources in one ThinLTO link. If that link fails for any reason (for example a
        // Clang without a usable ThinLTO linker plugin), fall back to the object link path with
        // the same compiler; the fallback reports its own E9101/E9103 on failure.
        let executable = if is_clang_compatible(&cc) {
            let mut bitcode_sources = sources.clone();
            if let Some(slot) = bitcode_sources
                .iter_mut()
                .find(|p| p.as_path() == Path::new(NATIVE_OBJECT_FILE))
            {
                *slot = PathBuf::from(NATIVE_BITCODE_FILE);
            }
            match build_executable_with_lto(&cc, true, extra, &flags, out_dir, &bitcode_sources) {
                Ok(executable) => executable,
                Err(_) => {
                    build_executable(&cc, extra, &flags, out_dir, &sources).map_err(|d| vec![d])?
                }
            }
        } else {
            build_executable(&cc, extra, &flags, out_dir, &sources).map_err(|d| vec![d])?
        };
        self.built = Some((out_dir.to_path_buf(), executable.clone()));
        Ok(executable)
    }

    fn output(&mut self, out: LlvmOutput) -> BuildOutput {
        let mut files = vec![
            OutputFile::new(NATIVE_OBJECT_FILE, out.object),
            OutputFile::new(NATIVE_BITCODE_FILE, out.bitcode),
            OutputFile::new(RUNTIME_C_FILE, RUNTIME_C),
            OutputFile::new(RUNTIME_H_FILE, RUNTIME_H),
            OutputFile::new(EMELA_H_FILE, EMELA_H),
        ];
        self.sources = vec![
            PathBuf::from(NATIVE_OBJECT_FILE),
            PathBuf::from(RUNTIME_C_FILE),
        ];
        for (path, contents) in out.bundled {
            let path = PathBuf::from(BUNDLED_DIR).join(path);
            self.sources.push(path.clone());
            files.push(OutputFile::new(path, contents));
        }
        self.sources
            .extend(out.host_files.into_iter().map(PathBuf::from));
        let symbols: Vec<Symbol> = out.symbols;
        if self.profiling {
            files.push(OutputFile::new(SYMBOLS_FILE, symbols_table(&symbols)));
        }
        self.symbols = symbols;
        BuildOutput {
            files,
            entry: NATIVE_OBJECT_FILE.into(),
        }
    }
}

impl Backend<emela_core::Module> for CoreNative {
    fn emit(
        &mut self,
        module: &emela_core::Module,
        _: &Analysis,
    ) -> Result<BuildOutput, Vec<Diagnostic>> {
        let out = self.compile(module, &Entry::Main)?;
        Ok(self.output(out))
    }

    fn finish(&mut self, out_dir: &Path, _entry: PathBuf) -> Result<PathBuf, Vec<Diagnostic>> {
        self.build(out_dir)
    }

    fn runner(&self) -> Runner {
        Runner::Native
    }

    fn profiler(&self) -> Option<Profiler> {
        self.profiler_of_build()
    }
}

impl TestBackend<TestModule> for CoreNative {
    fn test_names(&self, program: &TestModule) -> Vec<String> {
        program.tests.iter().map(|t| t.name.clone()).collect()
    }

    fn emit_tests(
        &mut self,
        program: &TestModule,
        selected: &[usize],
        _: &Analysis,
    ) -> Result<BuildOutput, Vec<Diagnostic>> {
        let tests = selected
            .iter()
            .map(|&i| TestEntry {
                name: program.tests[i].name.clone(),
                function: program.tests[i].function,
            })
            .collect();
        let out = self.compile(&program.module, &Entry::Tests(tests))?;
        Ok(self.output(out))
    }

    fn finish(&mut self, out_dir: &Path, _entry: PathBuf) -> Result<PathBuf, Vec<Diagnostic>> {
        self.build(out_dir)
    }

    fn runner(&self) -> Runner {
        Runner::Native
    }

    fn profiler(&self) -> Option<Profiler> {
        self.profiler_of_build()
    }
}

/// emela-codegen-llvm's errors as diagnostics (spec `[target.native.unsupported]`). They have no
/// location: the Heap IR that codegen reads carries no source positions.
fn diagnostics(errors: Vec<Error>) -> Vec<Diagnostic> {
    errors
        .into_iter()
        .map(|e| {
            let d = Diagnostic::error(e.message);
            match e.kind {
                ErrorKind::Callback => d.with_code(code::CALLBACK_EXTERNAL),
                ErrorKind::BoundaryType => d.with_code(code::BOUNDARY_TYPE_ON_C),
                ErrorKind::Unsupported | ErrorKind::Internal => d,
            }
        })
        .collect()
}
