//! Direct LIR → LLVM IR native backend.
//!
//! [`emit`] lowers a verified [`emela_lir::Module`] (`Stage::RefCounted`) straight to LLVM IR,
//! defines the fixed runtime's hot paths as private functions in the emitted module, runs the
//! selected LLVM optimisation pipeline and writes an ELF object file. The generated module is
//! verified by LLVM before and after the pass pipeline.
//!
//! [`compile`] runs the shared Core → `RefCounted` LIR pipeline and returns the object together
//! with the bundled and host C files the external functions of the program refer to.

mod lower;
mod nir;
mod rt_shims;

use std::sync::Once;

use inkwell::OptimizationLevel;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
};

pub use emela_lir::prepare::{Entry, Error, ErrorKind, Run, TestEntry};

/// LLVM optimisation level applied before object emission.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub enum OptLevel {
    None,
    Less,
    #[default]
    Default,
    Aggressive,
}

impl OptLevel {
    fn to_llvm(self) -> OptimizationLevel {
        match self {
            OptLevel::None => OptimizationLevel::None,
            OptLevel::Less => OptimizationLevel::Less,
            OptLevel::Default => OptimizationLevel::Default,
            OptLevel::Aggressive => OptimizationLevel::Aggressive,
        }
    }

    fn pass_pipeline(self) -> Option<&'static str> {
        match self {
            OptLevel::None => None,
            OptLevel::Less => Some("default<O1>"),
            OptLevel::Default => Some("default<O2>"),
            OptLevel::Aggressive => Some("default<O3>"),
        }
    }
}

/// Options for [`emit`].
#[derive(Debug, Clone, Copy, Default)]
pub struct EmitOptions {
    pub opt: OptLevel,
}

/// Why a module could not be emitted as a native object file.
#[derive(Debug)]
pub enum EmitError {
    /// A construct or invariant that the backend cannot lower.
    Unsupported(String),
    /// An LLVM verification, pass-pipeline or object emission failure.
    Internal(String),
}

impl std::fmt::Display for EmitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EmitError::Unsupported(detail) => write!(f, "unsupported construct: {detail}"),
            EmitError::Internal(detail) => write!(f, "internal LLVM backend error: {detail}"),
        }
    }
}

impl std::error::Error for EmitError {}

/// The ELF object of a compiled program and the C files its external functions need.
#[derive(Debug, Clone)]
pub struct LlvmOutput {
    /// The ELF object file containing every defined function, data object and external reference.
    pub object: Vec<u8>,
    /// Bundled host files the program's external functions point to (`HostModule::Bundled`), as
    /// (path relative to `lib/`, contents).
    pub bundled: Vec<(String, String)>,
    /// C sources of the project that external functions point to (`HostModule::File`, absolute
    /// paths).
    pub host_files: Vec<String>,
}

fn internal(detail: impl Into<String>) -> EmitError {
    EmitError::Internal(detail.into())
}

static INIT_NATIVE: Once = Once::new();

fn target_machine(opt: OptLevel) -> Result<TargetMachine, EmitError> {
    INIT_NATIVE.call_once(|| {
        Target::initialize_native(&InitializationConfig::default())
            .expect("initializing the native LLVM target");
    });
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple)
        .map_err(|e| internal(format!("no LLVM target for {triple}: {e}")))?;
    target
        .create_target_machine(
            &triple,
            "",
            "",
            opt.to_llvm(),
            RelocMode::PIC,
            CodeModel::Default,
        )
        .ok_or_else(|| internal("could not create the native TargetMachine"))
}

/// Emits an ELF object file for `lir` and its entry points.
pub fn emit(
    lir: &emela_lir::Module,
    entry: &Run,
    scheduler: &[emela_lir::FnId],
    options: &EmitOptions,
) -> Result<Vec<u8>, EmitError> {
    emit_output(lir, entry, scheduler, options).map(|out| out.object)
}

/// [`emit`] returning the object together with the bundled and host C files the program's
/// external functions refer to.
pub fn emit_output(
    lir: &emela_lir::Module,
    entry: &Run,
    scheduler: &[emela_lir::FnId],
    options: &EmitOptions,
) -> Result<LlvmOutput, EmitError> {
    emit_inner(lir, entry, scheduler, options).map(|(object, output)| LlvmOutput {
        object,
        bundled: output.bundled,
        host_files: output.host_files,
    })
}

fn emit_inner(
    lir: &emela_lir::Module,
    entry: &Run,
    scheduler: &[emela_lir::FnId],
    options: &EmitOptions,
) -> Result<(Vec<u8>, nir::Output), EmitError> {
    let nir_run = match entry {
        Run::Main(main, exports) => nir::lower::Run::Main(*main, exports.clone()),
        Run::Tests(tests) => nir::lower::Run::Tests(tests.clone()),
    };
    let output = nir::lower(lir, &nir_run, scheduler).map_err(|errors| {
        EmitError::Unsupported(
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n"),
        )
    })?;
    let nir = &output.nir;
    let machine = target_machine(options.opt)?;
    let context = inkwell::context::Context::create();
    let llvm_module = context.create_module("emela");
    llvm_module.set_triple(&TargetMachine::get_default_triple());
    llvm_module.set_data_layout(&machine.get_target_data().get_data_layout());

    lower::lower_module(&context, &llvm_module, nir)?;

    llvm_module
        .verify()
        .map_err(|e| internal(format!("LLVM module verification failed: {e}")))?;

    if std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some() {
        eprintln!("{}", llvm_module.print_to_string().to_string());
    }
    // At `OptLevel::None` no optimisation pipeline runs, but `globaldce` removes unreferenced
    // private runtime shims and internal functions from the object without optimising code.
    let passes = options.opt.pass_pipeline().unwrap_or("globaldce");
    llvm_module
        .run_passes(
            passes,
            &machine,
            inkwell::passes::PassBuilderOptions::create(),
        )
        .map_err(|e| internal(format!("LLVM pass pipeline `{passes}` failed: {e}")))?;
    llvm_module.verify().map_err(|e| {
        internal(format!(
            "LLVM module verification after `{passes}` failed: {e}"
        ))
    })?;

    if std::env::var_os("EMELA_LLVM_DUMP").is_some() {
        eprintln!("{}", llvm_module.print_to_string().to_string());
    }
    let buffer = machine
        .write_to_memory_buffer(&llvm_module, FileType::Object)
        .map_err(|e| internal(format!("LLVM object emission failed: {e}")))?;
    Ok((buffer.as_slice().to_vec(), output))
}

/// Compiles lowered Core IR (self tail calls loopified, as `emela_core::lower` leaves it) to an
/// ELF object ([`LlvmOutput`]).
pub fn compile(core: &emela_core::Module, entry: &Entry) -> Result<LlvmOutput, Vec<Error>> {
    compile_with(core, entry, true)
}

/// [`compile`] with the LIR optimisation passes switched on or off.
pub fn compile_with(
    core: &emela_core::Module,
    entry: &Entry,
    optimize: bool,
) -> Result<LlvmOutput, Vec<Error>> {
    compile_with_lir(core, entry, optimize, emela_lir::opt::Options::default())
}

/// [`compile_with`] with the LIR pass flags chosen by `lir_options`.
pub fn compile_with_lir(
    core: &emela_core::Module,
    entry: &Entry,
    optimize: bool,
    lir_options: emela_lir::opt::Options,
) -> Result<LlvmOutput, Vec<Error>> {
    compile_with_options(core, entry, optimize, lir_options, EmitOptions::default())
}

/// [`compile_with_lir`] with the LLVM optimisation level chosen by `options`.
pub fn compile_with_options(
    core: &emela_core::Module,
    entry: &Entry,
    optimize: bool,
    lir_options: emela_lir::opt::Options,
    options: EmitOptions,
) -> Result<LlvmOutput, Vec<Error>> {
    let prepared = emela_lir::prepare::prepare_with_check(
        core,
        entry,
        emela_lir::prepare::Options {
            optimize,
            lir_options,
        },
        emela_runtime_c::check::unsupported,
    )?;
    emit_output(
        &prepared.lir,
        &prepared.entry,
        &prepared.scheduler,
        &options,
    )
    .map_err(|e| vec![Error::new(ErrorKind::Internal, e.to_string())])
}
