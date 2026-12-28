//! Emits C11 from the Heap IR: the native target (`[target.native]`, Tier 2).
//!
//! [`compile`] runs the whole pipeline from lowered Core IR: monomorphisation
//! (`emela_core::monomorphize_from`, from the entry), the Flow IR (`emela_lir::from_core`), the
//! Heap IR passes (`emela_lir::to_heap`: closure conversion, explicit defects, state machines,
//! reference counting)
//! and then this crate's emitter, which follows the Heap IR mechanically. The C runtime
//! ([`RUNTIME_C`], [`RUNTIME_H`]) is embedded and written next to the output; the caller compiles
//! both with the C compiler (`[target.native.cc]`; the command line is emela-driver's).
//!
//! Suspending functions are emitted from the Heap IR's state machines. The scheduler is written in
//! Emela (`Rootstock.Scheduler`); the runtime runs, stops and continues code for it
//! (`Rootstock.Kernel`) and calls it (`em_sched`). `suspend fn` external functions complete a task later, through the runtime's event loop ([`EMELA_H`], spec 12.6). There are
//! no callbacks to host functions; reaching one is a [`CError`].

pub mod check;
mod emit;
mod layout;
mod names;
mod symbols;
mod writer;

pub use emela_lir::prepare::{Entry, TestEntry};
pub use emela_runtime_c::{
    BUNDLED_DIR, EMELA_H, EMELA_H_FILE, RUNTIME_C, RUNTIME_C_FILE, RUNTIME_H, RUNTIME_H_FILE,
};

pub use symbols::Symbol;

/// The start of a test result line (the same as the JS test runner's).
pub const TEST_EVENT_PREFIX: &str = "\u{1e}emela-test ";

/// The output of [`compile`].
#[derive(Debug, Clone)]
pub struct COutput {
    /// The program (`main.c`). It includes [`RUNTIME_H_FILE`].
    pub main: String,
    /// Bundled host files the program's external functions point to (`HostModule::Bundled`), as
    /// (path relative to `lib/`, contents). The caller writes them under [`BUNDLED_DIR`] and
    /// compiles them with the program.
    pub bundled: Vec<(String, String)>,
    /// C sources of the project that external functions point to (`HostModule::File`, absolute
    /// paths). The caller compiles them with the program.
    pub host_files: Vec<String>,
    /// The symbols of the functions of the program, for a profiling build ([`compile_profiling`]);
    /// empty otherwise.
    pub symbols: Vec<Symbol>,
}

/// Why a program cannot be compiled to C.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CError {
    pub kind: CErrorKind,
    pub message: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CErrorKind {
    /// A feature the native target does not support yet.
    Unsupported,
    /// An external function reachable from the entry takes or returns a callback (E5201).
    Callback,
    /// An external function reachable from the entry, or an exported fn, takes or returns a type
    /// the native target does not support at the boundary yet: an Array (E5204,
    /// `[ext.boundary]`).
    BoundaryType,
    /// A bug in the compiler (the IR failed a verifier, ...).
    Internal,
}

impl CError {
    fn new(kind: CErrorKind, message: impl Into<String>) -> Self {
        CError {
            kind,
            message: message.into(),
        }
    }
}

impl From<emela_lir::prepare::ErrorKind> for CErrorKind {
    fn from(kind: emela_lir::prepare::ErrorKind) -> Self {
        match kind {
            emela_lir::prepare::ErrorKind::Unsupported => CErrorKind::Unsupported,
            emela_lir::prepare::ErrorKind::Callback => CErrorKind::Callback,
            emela_lir::prepare::ErrorKind::BoundaryType => CErrorKind::BoundaryType,
            emela_lir::prepare::ErrorKind::Internal => CErrorKind::Internal,
        }
    }
}

impl From<emela_lir::prepare::Error> for CError {
    fn from(error: emela_lir::prepare::Error) -> Self {
        CError {
            kind: error.kind.into(),
            message: error.message,
        }
    }
}

impl std::fmt::Display for CError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

/// Compiles lowered Core IR (self tail calls loopified, as `emela_core::lower` leaves it) to C.
pub fn compile(core: &emela_core::Module, entry: &Entry) -> Result<COutput, Vec<CError>> {
    compile_with(core, entry, true)
}

/// [`compile`] with the LIR optimisation passes (`emela_lir::to_heap_with`) switched on or off.
///
/// Optimisation never changes what the program prints, its exit status or the order of effects,
/// failures and releases; a build uses this to compile the same program both ways.
pub fn compile_with(
    core: &emela_core::Module,
    entry: &Entry,
    optimize: bool,
) -> Result<COutput, Vec<CError>> {
    compile_with_lir(core, entry, optimize, emela_lir::opt::Options::default())
}

/// [`compile_with`] with the LIR pass flags chosen by `lir_options`.
///
/// This is the entry point a test uses to compile a program with the LIR passes it chooses, rather
/// than the defaults. The by-value layout stays on as in [`compile_with`].
/// Optimisation never changes what the program prints, its exit status or the order of effects,
/// failures and releases, whichever LIR passes run.
pub fn compile_with_lir(
    core: &emela_core::Module,
    entry: &Entry,
    optimize: bool,
    lir_options: emela_lir::opt::Options,
) -> Result<COutput, Vec<CError>> {
    compile_with_values_and_lir(core, entry, optimize, true, false, lir_options)
}

/// [`compile_with_lir`] for a profiling build (`[cmd.profile]`): the emitted C names the symbols
/// of the functions that come from Emela functions after the paths of those, with assembler
/// labels, and [`COutput::symbols`] lists them. Only the names differ, so the C compiler makes
/// the same code. The labels are an extension of C (`[target.native.cc]`).
pub fn compile_profiling(
    core: &emela_core::Module,
    entry: &Entry,
    optimize: bool,
    lir_options: emela_lir::opt::Options,
) -> Result<COutput, Vec<CError>> {
    compile_with_values_and_lir(core, entry, optimize, true, true, lir_options)
}

/// [`compile_with`] with the by-value layout of records and tuples (`layout`, private) switched
/// on or off.
///
/// `values` is not an optimisation of the program: it chooses the memory representation of a
/// value that the specification leaves implementation-defined (`[target.unspecified]`), so the
/// two builds agree on everything observable except the number of allocations and when one runs
/// out of memory. A test builds a program both ways to compare them.
///
/// The LIR pass flags are [`emela_lir::opt::Options::default`] (the M3 memory passes on).
pub fn compile_with_values(
    core: &emela_core::Module,
    entry: &Entry,
    optimize: bool,
    values: bool,
) -> Result<COutput, Vec<CError>> {
    compile_with_values_and_lir(
        core,
        entry,
        optimize,
        values,
        false,
        emela_lir::opt::Options::default(),
    )
}

fn compile_with_values_and_lir(
    core: &emela_core::Module,
    entry: &Entry,
    optimize: bool,
    values: bool,
    profiling: bool,
    lir_options: emela_lir::opt::Options,
) -> Result<COutput, Vec<CError>> {
    let prepared = emela_lir::prepare::prepare_with_check(
        core,
        entry,
        emela_lir::prepare::Options {
            optimize,
            lir_options,
        },
        emela_runtime_c::check::unsupported,
    )
    .map_err(|errors| errors.into_iter().map(CError::from).collect::<Vec<_>>())?;
    emit::emit(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        values,
        profiling,
    )
}
