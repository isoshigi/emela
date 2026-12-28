//! Direct LIR → LLVM IR native backend.
//!
//! [`emit`] lowers a verified [`emela_lir::Module`] (`Stage::RefCounted`) straight to LLVM IR,
//! defines the fixed runtime's hot paths as private functions in the emitted module, runs the
//! selected LLVM optimisation pipeline, writes an ELF object file and can also write LLVM
//! bitcode with a ThinLTO module summary. The generated module is verified by LLVM before and
//! after each pass pipeline.
//!
//! [`compile`] runs the shared Core → `RefCounted` LIR pipeline and returns the object, the
//! ThinLTO bitcode and the bundled and host C files the external functions of the program refer
//! to.

mod abi;
mod emit;
mod layout;
mod names;
mod rt_shims;
mod types;
mod values;

use std::sync::Once;

use inkwell::OptimizationLevel;
use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::passes::PassBuilderOptions;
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

/// Whether the runtime's allocation guard constants are read at run time.
///
/// The fixed runtime exports `emela_rt_alloc_guarded` and `emela_rt_cell_guarded` for measurement
/// (`-DEMELA_ALLOC_STATS`) and ASan builds. A normal build resolves those guards at compile time
/// to zero (the runtime's inline fast paths stay zero-overhead); a measurement or ASan build
/// reads the runtime constants so its slow paths count or poison allocations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum AllocGuard {
    /// Normal build: the runtime shims fold both guards to constant zero.
    #[default]
    Normal,
    /// Measurement or ASan build: keep the runtime guard loads.
    Runtime,
}

/// Whether the emitted pre-optimisation LLVM module carries semantic metadata.
///
/// [`MetadataMode::On`] attaches `!prof` branch weights, `!tbaa` memory-region tags and
/// `!invariant.load` markers to both the direct lowering and the runtime shims.
/// [`MetadataMode::Off`] omits every attachment and metadata node so the same program can be
/// measured with and without them; the generated code and runtime behaviour are unchanged.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum MetadataMode {
    #[default]
    On,
    Off,
}

/// Options for [`emit`].
#[derive(Debug, Clone, Copy, Default)]
pub struct EmitOptions {
    pub opt: OptLevel,
    pub alloc_guard: AllocGuard,
    /// Make a profiling build (`[cmd.profile]`): functions that come from Emela functions carry
    /// their paths as ELF symbols, definitions keep frame pointers, and [`LlvmOutput::symbols`]
    /// lists the symbols.
    pub profiling: bool,
    /// Attach or omit LLVM metadata (`!prof`, `!tbaa`, `!invariant.load`).
    pub metadata: MetadataMode,
}

/// Why a module could not be emitted as a native object or bitcode file.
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

/// The ELF object and LLVM bitcode of a compiled program and the C files its external functions
/// need.
#[derive(Debug, Clone)]
pub struct LlvmOutput {
    /// The ELF object file containing every defined function, data object and external reference.
    pub object: Vec<u8>,
    /// ThinLTO-ready LLVM bitcode of the same program, with target triple, data layout and a
    /// module summary index.
    pub bitcode: Vec<u8>,
    /// Bundled host files the program's external functions point to (`HostModule::Bundled`), as
    /// (path relative to `lib/`, contents).
    pub bundled: Vec<(String, String)>,
    /// C sources of the project that external functions point to (`HostModule::File`, absolute
    /// paths).
    pub host_files: Vec<String>,
    /// The symbols of the functions of the program, for a profiling build; empty otherwise.
    pub symbols: Vec<emela_lir::Symbol>,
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
    let machine = target_machine(options.opt)?;
    let context = Context::create();
    let (llvm_module, _) = prepare_module(&context, &machine, lir, entry, scheduler, options)?;
    write_object(&machine, &llvm_module)
}

/// Emits LLVM bitcode with a ThinLTO module summary for `lir` and its entry points.
///
/// The bitcode has the target triple and data layout of the native target and can be passed to a
/// Clang-compatible C compiler with `-flto=thin` together with the runtime and host C sources.
pub fn emit_bitcode(
    lir: &emela_lir::Module,
    entry: &Run,
    scheduler: &[emela_lir::FnId],
    options: &EmitOptions,
) -> Result<Vec<u8>, EmitError> {
    let machine = target_machine(options.opt)?;
    let context = Context::create();
    let (llvm_module, _) = prepare_module(&context, &machine, lir, entry, scheduler, options)?;
    write_bitcode(&machine, &llvm_module)
}

/// [`emit`] returning the object, the bitcode and the bundled and host C files the program's
/// external functions refer to.
pub fn emit_output(
    lir: &emela_lir::Module,
    entry: &Run,
    scheduler: &[emela_lir::FnId],
    options: &EmitOptions,
) -> Result<LlvmOutput, EmitError> {
    let machine = target_machine(options.opt)?;
    let context = Context::create();
    let (llvm_module, output) = prepare_module(&context, &machine, lir, entry, scheduler, options)?;
    let object = write_object(&machine, &llvm_module)?;
    let bitcode = write_bitcode(&machine, &llvm_module)?;
    Ok(LlvmOutput {
        object,
        bitcode,
        bundled: output.bundled,
        host_files: output.host_files,
        symbols: output.symbols,
    })
}

/// Lowers `lir` into a verified, optimised LLVM module with the target triple and data layout.
fn prepare_module<'ctx>(
    context: &'ctx Context,
    machine: &TargetMachine,
    lir: &emela_lir::Module,
    entry: &Run,
    scheduler: &[emela_lir::FnId],
    options: &EmitOptions,
) -> Result<(Module<'ctx>, emit::Output), EmitError> {
    let run = match entry {
        Run::Main(main, exports) => emit::Run::Main(*main, exports.clone()),
        Run::Tests(tests) => emit::Run::Tests(tests.clone()),
    };
    let llvm_module = context.create_module("emela");
    llvm_module.set_triple(&TargetMachine::get_default_triple());
    llvm_module.set_data_layout(&machine.get_target_data().get_data_layout());
    rt_shims::link_shims(
        context,
        &llvm_module,
        options.alloc_guard,
        options.metadata == MetadataMode::On,
    )?;
    let output = emit::lower_module(
        context,
        &llvm_module,
        lir,
        &run,
        scheduler,
        options.profiling,
        options.metadata == MetadataMode::On,
    )
    .map_err(|errors| {
        EmitError::Unsupported(
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n"),
        )
    })?;
    if options.profiling {
        emit::set_frame_pointers(context, &llvm_module);
    }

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
        .run_passes(passes, machine, PassBuilderOptions::create())
        .map_err(|e| internal(format!("LLVM pass pipeline `{passes}` failed: {e}")))?;
    llvm_module.verify().map_err(|e| {
        internal(format!(
            "LLVM module verification after `{passes}` failed: {e}"
        ))
    })?;

    if std::env::var_os("EMELA_LLVM_DUMP").is_some() {
        eprintln!("{}", llvm_module.print_to_string().to_string());
    }
    Ok((llvm_module, output))
}

fn write_object(machine: &TargetMachine, module: &Module) -> Result<Vec<u8>, EmitError> {
    let buffer = machine
        .write_to_memory_buffer(module, FileType::Object)
        .map_err(|e| internal(format!("LLVM object emission failed: {e}")))?;
    Ok(buffer.as_slice().to_vec())
}

/// Writes LLVM bitcode with a ThinLTO module summary.
///
/// Inkwell's direct bitcode writer does not pass a module summary index to LLVM's bitcode
/// writer. `embed-bitcode<thinlto;emit-summary>` builds the ThinLTO summary with the module's
/// assigned GUIDs and embeds the summary-bearing bitcode of the current module in
/// `llvm.embedded.object`; that constant is the bitcode this function returns. The pass runs
/// after object emission, so the object never contains the embedding global.
fn write_bitcode(machine: &TargetMachine, module: &Module) -> Result<Vec<u8>, EmitError> {
    let passes = "assign-guid,embed-bitcode<thinlto;emit-summary>";
    module
        .run_passes(passes, machine, PassBuilderOptions::create())
        .map_err(|e| internal(format!("LLVM bitcode pass pipeline `{passes}` failed: {e}")))?;
    module.verify().map_err(|e| {
        internal(format!(
            "LLVM module verification after `{passes}` failed: {e}"
        ))
    })?;
    let embedded = module
        .get_global("llvm.embedded.object")
        .ok_or_else(|| internal("LLVM bitcode emission produced no embedded module"))?;
    let init = embedded
        .get_initializer()
        .ok_or_else(|| internal("LLVM bitcode emission produced no bitcode data"))?;
    if !init.is_array_value() {
        return Err(internal(
            "LLVM bitcode emission produced a non-array constant",
        ));
    }
    let array = init.into_array_value();
    let bytes = array
        .as_const_string()
        .ok_or_else(|| internal("LLVM bitcode emission produced a non-string constant"))?;
    Ok(bytes.to_vec())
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
