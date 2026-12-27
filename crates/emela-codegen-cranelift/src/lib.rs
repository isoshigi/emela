//! Cranelift backend for the verified Emela NIR.
//!
//! [`emit`] compiles an [`emela_nir::Module`] to a host-native ELF object file carrying all
//! functions, data objects and external linkage symbols. The older LIR prototype API
//! ([`compile`], [`compile_with_opt`], [`compile_ir`], [`Output`], [`Error`]) is retained for
//! `emela-backend-bench` at the evaluation commit. See `README.md` for the lowering decisions.

mod lower;
mod nir;

use cranelift_codegen::ir;
use cranelift_codegen::isa::{self, CallConv};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::verifier;
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{Linkage, Module as ClModule};
use cranelift_native::builder as native_builder;
use cranelift_object::{ObjectBuilder, ObjectModule};
use emela_lir::Module;

/// The result of [`compile`].
#[derive(Debug, Clone)]
pub struct Output {
    /// Native object bytes (ELF for the host).
    pub object: Vec<u8>,
    /// Number of LIR functions for which machine code was emitted (external declarations excluded).
    pub functions: usize,
    /// Number of LIR statements lowered.
    pub stmts: usize,
}

/// Why compiling a LIR module with this prototype failed.
#[derive(Debug, Clone)]
pub enum Error {
    /// A valid LIR construct the prototype does not lower yet.
    Unsupported { feature: String, detail: String },
    /// A malformed LIR module or a bug in this backend.
    Internal(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Unsupported { feature, detail } => {
                write!(
                    f,
                    "unsupported Cranelift backend feature `{feature}`: {detail}"
                )
            }
            Error::Internal(msg) => write!(f, "internal error in Cranelift backend: {msg}"),
        }
    }
}

impl std::error::Error for Error {}

pub(crate) fn unsupported(feature: impl Into<String>, detail: impl Into<String>) -> Error {
    Error::Unsupported {
        feature: feature.into(),
        detail: detail.into(),
    }
}

pub(crate) fn internal(msg: impl Into<String>) -> Error {
    Error::Internal(msg.into())
}

pub(crate) fn ix<T>(id: la_arena::Idx<T>) -> usize {
    u32::from(id.into_raw()) as usize
}

/// Cranelift optimisation level.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum OptLevel {
    None,
    #[default]
    Speed,
    Size,
}

/// Options for [`emit`].
#[derive(Debug, Clone, Default)]
pub struct EmitOptions {
    pub opt: OptLevel,
}

/// Why compiling an NIR module with this backend failed.
#[derive(Debug)]
pub enum EmitError {
    /// A valid NIR construct this backend cannot lower yet.
    Unsupported { feature: String, detail: String },
    /// A malformed NIR module or a bug in this backend.
    Internal(String),
}

impl std::fmt::Display for EmitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EmitError::Unsupported { feature, detail } => {
                write!(f, "unsupported NIR feature `{feature}`: {detail}")
            }
            EmitError::Internal(msg) => write!(f, "internal error in Cranelift NIR backend: {msg}"),
        }
    }
}

impl std::error::Error for EmitError {}

/// Compile a verified [`emela_nir::Module`] to a native ELF object file.
pub fn emit(module: &emela_nir::Module, options: &EmitOptions) -> Result<Vec<u8>, EmitError> {
    nir::emit(module, options)
}

impl OptLevel {
    fn setting(self) -> &'static str {
        match self {
            OptLevel::None => "none",
            OptLevel::Speed => "speed",
            OptLevel::Size => "speed_and_size",
        }
    }
}

/// Compile `module` with the default optimisation level ([`OptLevel::Speed`]).
pub fn compile(module: &Module) -> Result<Output, Error> {
    compile_with_opt(module, OptLevel::Speed)
}

/// Compile `module` to a native ELF object at the given Cranelift optimisation level.
pub fn compile_with_opt(module: &Module, opt_level: OptLevel) -> Result<Output, Error> {
    let isa = target_isa(opt_level)?;
    let triple = isa.triple().clone();
    let call_conv = CallConv::triple_default(&triple);
    let sigs = lower::signatures(module, call_conv)?;

    let builder = ObjectBuilder::new(
        isa.clone(),
        "emela-codegen-cranelift",
        cranelift_module::default_libcall_names(),
    )
    .map_err(|e| internal(format!("creating ObjectBuilder: {e}")))?;
    let mut cl_module = ObjectModule::new(builder);

    // Declare every function first so that direct calls (including forward and mutual recursion)
    // resolve. `external: Some(..)` or a declared-only LIR function becomes an Import; `exported`
    // definitions get `Linkage::Export`, all other definitions `Linkage::Local` (the prototype
    // does not expose internal symbols to other translation units).
    let mut func_ids = Vec::with_capacity(module.functions.len());
    for (lir_id, f) in module.functions.iter() {
        let linkage = if f.external.is_some() || f.body.is_none() {
            Linkage::Import
        } else if f.exported {
            Linkage::Export
        } else {
            Linkage::Local
        };
        let id = cl_module
            .declare_function(&lower::symbol_name(f), linkage, &sigs[ix(lir_id)])
            .map_err(|e| internal(format!("declaring {}: {e}", f.name)))?;
        func_ids.push(id);
    }

    let mut builder_ctx = FunctionBuilderContext::new();
    let mut functions = 0usize;
    let mut stmts = 0usize;
    for (lir_id, f) in module.functions.iter() {
        if f.external.is_some() || f.body.is_none() {
            continue;
        }
        let fid = func_ids[ix(lir_id)];
        let mut ctx = cl_module.make_context();
        ctx.func.name = ir::UserFuncName::user(0, fid.as_u32());
        ctx.func.signature = sigs[ix(lir_id)].clone();
        lower::lower_function(
            module,
            f,
            &sigs,
            isa.frontend_config(),
            &mut ctx.func,
            &mut builder_ctx,
            |callee, func| cl_module.declare_func_in_func(func_ids[ix(callee)], func),
        )?;
        verifier::verify_function(&ctx.func, isa.as_ref())
            .map_err(|e| internal(format!("Cranelift verifier rejected fn {}: {e}", f.name)))?;
        cl_module
            .define_function(fid, &mut ctx)
            .map_err(|e| internal(format!("defining {}: {e}", f.name)))?;
        functions += 1;
        stmts += f.stmts.len();
    }

    let object = cl_module
        .finish()
        .emit()
        .map_err(|e| internal(format!("emitting ELF object: {e}")))?;
    Ok(Output {
        object,
        functions,
        stmts,
    })
}

/// Dump the generated Cranelift IR for every defined function, without assembling or emitting an
/// object. Useful for inspecting lowering or measuring lowering time in isolation.
pub fn compile_ir(module: &Module) -> Result<String, Error> {
    let isa = target_isa(OptLevel::None)?;
    let call_conv = CallConv::triple_default(isa.triple());
    let sigs = lower::signatures(module, call_conv)?;
    let mut builder_ctx = FunctionBuilderContext::new();
    let mut out = String::new();
    for (lir_id, f) in module.functions.iter() {
        if f.external.is_some() || f.body.is_none() {
            continue;
        }
        let mut func = ir::Function::new();
        func.name = ir::UserFuncName::user(0, ix(lir_id) as u32);
        func.signature = sigs[ix(lir_id)].clone();
        lower::lower_function(
            module,
            f,
            &sigs,
            isa.frontend_config(),
            &mut func,
            &mut builder_ctx,
            |callee, target| {
                let sig = target.import_signature(sigs[ix(callee)].clone());
                let name = target.declare_imported_user_function(ir::UserExternalName {
                    namespace: 0,
                    index: ix(callee) as u32,
                });
                target.import_function(ir::ExtFuncData {
                    name: ir::ExternalName::user(name),
                    signature: sig,
                    colocated: true,
                    patchable: false,
                })
            },
        )?;
        verifier::verify_function(&func, isa.as_ref())
            .map_err(|e| internal(format!("Cranelift verifier rejected fn {}: {e}", f.name)))?;
        out.push_str(&format!(
            "; {}\n{}\n",
            lower::symbol_name(f),
            func.display()
        ));
    }
    Ok(out)
}

fn target_isa(opt_level: OptLevel) -> Result<isa::OwnedTargetIsa, Error> {
    let mut flags = settings::builder();
    flags
        .set("opt_level", opt_level.setting())
        .map_err(|e| internal(format!("setting opt_level: {e}")))?;
    let isa = native_builder()
        .map_err(|e| internal(format!("no Cranelift backend for the host: {e}")))?
        .finish(settings::Flags::new(flags))
        .map_err(|e| internal(format!("configuring the host ISA: {e}")))?;
    Ok(isa)
}
