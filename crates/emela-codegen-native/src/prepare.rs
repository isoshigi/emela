//! The pipeline from Core IR to the `RefCounted` LIR shared with the C backend.

use emela_codegen_c::{CErrorKind, check};
use emela_core::{FnId, Scheduler};

use crate::{NativeError, NativeErrorKind};

/// What runs the program.
#[derive(Debug, Clone)]
pub enum Entry {
    /// The entry module's `main` and `[target.native.export]` functions.
    Main,
    /// Test functions (spec 13.4).
    Tests(Vec<TestEntry>),
}

#[derive(Debug, Clone)]
pub struct TestEntry {
    pub name: String,
    pub function: FnId,
}

/// Options of the shared LIR pipeline.
#[derive(Debug, Clone, Copy)]
pub struct Options {
    pub optimize: bool,
    pub lir_options: emela_lir::opt::Options,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            optimize: true,
            lir_options: emela_lir::opt::Options::default(),
        }
    }
}

pub use emela_nir_lower::Run;

/// The result of [`prepare`]: the `RefCounted` LIR and the entry descriptors.
#[derive(Debug, Clone)]
pub struct Prepared {
    pub lir: emela_lir::Module,
    pub entry: Run,
    pub scheduler: Vec<emela_lir::FnId>,
}

fn lir_id(id: FnId) -> emela_lir::FnId {
    emela_lir::FnId::from_raw(la_arena::RawIdx::from(u32::from(id.into_raw())))
}

fn internal<E: std::fmt::Display>(stage: &str, errors: Vec<E>) -> Vec<NativeError> {
    vec![NativeError::new(
        NativeErrorKind::Internal,
        format!(
            "internal error in {stage}:\n{}",
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        ),
    )]
}

fn convert(errors: Vec<emela_codegen_c::CError>) -> Vec<NativeError> {
    errors
        .into_iter()
        .map(|e| {
            let kind = match e.kind {
                CErrorKind::Unsupported => NativeErrorKind::Unsupported,
                CErrorKind::Callback => NativeErrorKind::Callback,
                CErrorKind::BoundaryType => NativeErrorKind::BoundaryType,
                CErrorKind::Internal => NativeErrorKind::Internal,
            };
            NativeError::new(kind, e.message)
        })
        .collect()
}

/// Runs the same monomorphisation and LIR passes as `emela-codegen-c`, with by-value aggregates
/// disabled (NIR's layout always uses heap references).
pub fn prepare(
    core: &emela_core::Module,
    entry: &Entry,
    options: Options,
) -> Result<Prepared, Vec<NativeError>> {
    let mains: Vec<FnId> = match entry {
        Entry::Main => core
            .functions
            .iter()
            .filter(|(_, f)| f.exported && f.name == "main" && f.host_exports.is_empty())
            .map(|(id, _)| id)
            .collect(),
        Entry::Tests(tests) => tests.iter().map(|t| t.function).collect(),
    };
    let exports: Vec<(FnId, Vec<String>)> = match entry {
        Entry::Main => core
            .functions
            .iter()
            .filter_map(|(id, f)| {
                let names: Vec<String> = f
                    .host_exports
                    .iter()
                    .filter(|x| x.target == "c")
                    .map(|x| x.name.clone())
                    .collect();
                (f.exported && !names.is_empty()).then_some((id, names))
            })
            .collect(),
        Entry::Tests(_) => Vec::new(),
    };
    let roots: Vec<FnId> = mains
        .iter()
        .copied()
        .chain(exports.iter().map(|(id, _)| *id))
        .collect();
    let (mono, copies) = emela_core::monomorphize_from(core, &roots);
    let mut copied = Vec::with_capacity(roots.len());
    for (&root, copy) in roots.iter().zip(copies) {
        match copy {
            Some(copy) => copied.push(lir_id(copy)),
            None => {
                return Err(vec![NativeError::new(
                    NativeErrorKind::Internal,
                    format!(
                        "internal error in monomorphisation: the entry `{}` is generic and takes arguments, so it has no instantiation",
                        core.functions[root].name
                    ),
                )]);
            }
        }
    }
    let exported = copied[mains.len()..]
        .iter()
        .zip(exports)
        .map(|(&copy, (_, names))| (copy, names))
        .collect();
    let mut run = match entry {
        Entry::Main => Run::Main(copied[..mains.len()].first().copied(), exported),
        Entry::Tests(tests) => Run::Tests(
            tests
                .iter()
                .zip(copied)
                .map(|(t, copy)| (t.name.clone(), copy))
                .collect(),
        ),
    };
    if let Err(errors) = emela_core::verify_monomorphic(&mono) {
        return Err(internal("monomorphisation", errors));
    }
    let mut scheduler: Vec<emela_lir::FnId> = (mono.scheduler.iter())
        .flat_map(Scheduler::functions)
        .map(lir_id)
        .collect();
    let mut lir = emela_lir::from_core(mono).map_err(|e| internal("from_core", e))?;
    let errors = check::unsupported(&lir);
    if !errors.is_empty() {
        return Err(convert(errors));
    }
    emela_lir::to_heap_with_options(&mut lir, options.optimize, options.lir_options);
    if cfg!(debug_assertions)
        && let Err(errors) = emela_lir::verify(&lir)
    {
        return Err(internal("the Heap IR verifier", errors));
    }
    if options.lir_options.rules.prune {
        let mut roots = run.roots();
        let own = roots.len();
        roots.extend(&scheduler);
        let reach = emela_lir::analysis::reach::Reachability::walk(&lir, &roots);
        let pruned = emela_lir::analysis::reach::prune_functions(&mut lir, &roots, &reach);
        run.set_roots(&pruned.roots[..own]);
        scheduler = pruned.roots[own..].to_vec();
        if cfg!(debug_assertions)
            && let Err(errors) = emela_lir::verify(&lir)
        {
            return Err(internal("the Heap IR verifier", errors));
        }
    }
    Ok(Prepared {
        lir,
        entry: run,
        scheduler,
    })
}
