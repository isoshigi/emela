//! LLVM backend for Emela's verified native IR ([`emela_nir::Module`]).
//!
//! [`emit`] lowers a verified NIR module to LLVM IR using `inkwell` and emits an x86-64 ELF
//! object file carrying every defined function, data object and external symbol reference of the
//! module. The generated LLVM module is verified before object emission.

mod lower;

use std::sync::Once;

use inkwell::OptimizationLevel;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
};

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

/// Why a NIR module could not be emitted as a native object file.
#[derive(Debug)]
pub enum EmitError {
    /// A NIR construct or invariant that the backend cannot lower.
    Unsupported(String),
    /// An LLVM verification, pass-pipeline or object emission failure.
    Internal(String),
}

impl std::fmt::Display for EmitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EmitError::Unsupported(detail) => write!(f, "unsupported NIR construct: {detail}"),
            EmitError::Internal(detail) => write!(f, "internal LLVM backend error: {detail}"),
        }
    }
}

impl std::error::Error for EmitError {}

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

/// Emits an x86-64 Linux ELF object file for `module`.
///
/// Every NIR function, data object and external symbol is declared in the LLVM module; `mem2reg`
/// and the standard optimisation pipeline run at [`OptLevel::Less`] and above so that the
/// entry-block `alloca`s for NIR locals become SSA registers.
pub fn emit(module: &emela_nir::Module, options: &EmitOptions) -> Result<Vec<u8>, EmitError> {
    let machine = target_machine(options.opt)?;
    let context = inkwell::context::Context::create();
    let llvm_module = context.create_module("emela");
    llvm_module.set_triple(&TargetMachine::get_default_triple());
    llvm_module.set_data_layout(&machine.get_target_data().get_data_layout());

    lower::lower_module(&context, &llvm_module, module)?;

    llvm_module
        .verify()
        .map_err(|e| internal(format!("LLVM module verification failed: {e}")))?;

    if std::env::var_os("EMELA_LLVM_DUMP_PRE").is_some() {
        eprintln!("{}", llvm_module.print_to_string().to_string());
    }
    if let Some(passes) = options.opt.pass_pipeline() {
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
    }

    if std::env::var_os("EMELA_LLVM_DUMP").is_some() {
        eprintln!("{}", llvm_module.print_to_string().to_string());
    }
    let buffer = machine
        .write_to_memory_buffer(&llvm_module, FileType::Object)
        .map_err(|e| internal(format!("LLVM object emission failed: {e}")))?;
    Ok(buffer.as_slice().to_vec())
}
