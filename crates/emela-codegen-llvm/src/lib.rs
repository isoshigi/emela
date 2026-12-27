//! An evaluation prototype LLVM backend for the Emela low IR (LIR).
//!
//! This crate lowers a subset of [`emela_lir::Module`] to LLVM IR with `inkwell` and emits a
//! native object file for the host using LLVM's `TargetMachine`. It exists to measure and compare
//! LLVM code generation against the other native backend on realistic LIR programs; it is not a
//! complete Emela backend. See `README.md` for the supported subset and the limitations.
//!
//! # Lowering strategy
//!
//! Every LIR variable of a defined function gets an `alloca` in the function's entry block, and
//! values flow through `load` / `store` rather than SSA phi nodes. LIR variables are immutable
//! single-assignment values, so a compound statement's `dst` can be stored directly by each arm
//! that yields before branching to the merge block, and loop variables / `recur` arguments are
//! stored into the loop variables' allocas. This makes structured control flow (`if`, `loop`,
//! `block`, `break`, `recur`) uniform and verifier-clean without a general SSA construction pass;
//! LLVM's `mem2reg` pass (run by `compile_with_opt` at `OptLevel::Less` and above, or by the host
//! C compiler when linking) promotes the allocas to SSA registers.

mod lower;

use std::sync::Once;

use inkwell::OptimizationLevel;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
};

/// The result of lowering an LIR module to LLVM IR and a native object file.
#[derive(Debug, Clone)]
pub struct Output {
    /// LLVM IR text (valid LLVM 23 IR, usable as a `.ll` file).
    pub ir: String,
    /// Native object bytes produced by LLVM's `TargetMachine` (ELF on Linux hosts).
    pub object: Vec<u8>,
    /// Number of LIR functions defined in the object (declarations are not counted).
    pub functions: usize,
    /// Number of LIR statements lowered across the defined functions.
    pub stmts: usize,
}

/// Why a module cannot be lowered to LLVM IR.
#[derive(Debug, Clone)]
pub enum Error {
    /// A LIR construct outside the prototype's supported subset.
    Unsupported { feature: String, detail: String },
    /// An invariant violation or an LLVM failure (including `module.verify()`).
    Internal(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Unsupported { feature, detail } => {
                write!(f, "unsupported LIR construct `{feature}`: {detail}")
            }
            Error::Internal(message) => write!(f, "internal LLVM backend error: {message}"),
        }
    }
}

impl std::error::Error for Error {}

/// The LLVM code-generation optimisation level used by [`compile_with_opt`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
pub enum OptLevel {
    #[default]
    None,
    Less,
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
}

static INIT_NATIVE: Once = Once::new();

fn target_machine(opt: OptLevel) -> Result<(TargetMachine, inkwell::targets::TargetTriple), Error> {
    INIT_NATIVE.call_once(|| {
        Target::initialize_native(&InitializationConfig::default())
            .expect("initializing the native LLVM target");
    });
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple)
        .map_err(|e| Error::Internal(format!("no LLVM target for {triple}: {e}")))?;
    let machine = target
        .create_target_machine(
            &triple,
            "",
            "",
            opt.to_llvm(),
            RelocMode::PIC,
            CodeModel::Default,
        )
        .ok_or_else(|| Error::Internal("could not create the native TargetMachine".into()))?;
    Ok((machine, triple))
}

/// Lowers `module` to LLVM IR text without invoking the `TargetMachine`.
pub fn compile_ir(module: &emela_lir::Module) -> Result<String, Error> {
    let context = inkwell::context::Context::create();
    let llvm_module = context.create_module("emela");
    let _ = lower::lower_module(&context, &llvm_module, module)?;
    llvm_module
        .verify()
        .map_err(|e| Error::Internal(format!("LLVM module verification failed: {e}")))?;
    Ok(llvm_module.print_to_string().to_string())
}

/// Lowers `module` and emits a native object file with `OptimizationLevel::None`.
pub fn compile(module: &emela_lir::Module) -> Result<Output, Error> {
    compile_with_opt(module, OptLevel::None)
}

/// [`compile`] with an explicit LLVM optimisation level.
///
/// At `OptLevel::Less` and above, the LLVM new pass manager runs `mem2reg` and the standard
/// pipeline for that level before emitting code, so the alloca-based variables become SSA values.
pub fn compile_with_opt(module: &emela_lir::Module, opt: OptLevel) -> Result<Output, Error> {
    let (machine, triple) = target_machine(opt)?;
    let context = inkwell::context::Context::create();
    let llvm_module = context.create_module("emela");
    llvm_module.set_triple(&triple);
    llvm_module.set_data_layout(&machine.get_target_data().get_data_layout());

    let (functions, stmts) = lower::lower_module(&context, &llvm_module, module)?;

    if opt != OptLevel::None {
        let passes = match opt {
            OptLevel::None => unreachable!(),
            OptLevel::Less => "default<O1>",
            OptLevel::Default => "default<O2>",
            OptLevel::Aggressive => "default<O3>",
        };
        llvm_module
            .run_passes(
                passes,
                &machine,
                inkwell::passes::PassBuilderOptions::create(),
            )
            .map_err(|e| Error::Internal(format!("LLVM pass pipeline `{passes}` failed: {e}")))?;
    }

    llvm_module
        .verify()
        .map_err(|e| Error::Internal(format!("LLVM module verification failed: {e}")))?;

    let ir = llvm_module.print_to_string().to_string();
    let buffer = machine
        .write_to_memory_buffer(&llvm_module, FileType::Object)
        .map_err(|e| Error::Internal(format!("LLVM object emission failed: {e}")))?;

    Ok(Output {
        ir,
        object: buffer.as_slice().to_vec(),
        functions,
        stmts,
    })
}
