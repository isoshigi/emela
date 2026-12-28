//! The pipeline from Core IR to the `RefCounted` LIR shared with the C backend.

use emela_lir::prepare as lir_prepare;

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
    pub function: emela_core::FnId,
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

pub use emela_nir::Run;

/// The result of [`prepare`]: the `RefCounted` LIR and the entry descriptors.
#[derive(Debug, Clone)]
pub struct Prepared {
    pub lir: emela_lir::Module,
    pub entry: Run,
    pub scheduler: Vec<emela_lir::FnId>,
}

fn convert(errors: Vec<lir_prepare::Error>) -> Vec<NativeError> {
    errors
        .into_iter()
        .map(|e| {
            let kind = match e.kind {
                lir_prepare::ErrorKind::Unsupported => NativeErrorKind::Unsupported,
                lir_prepare::ErrorKind::Callback => NativeErrorKind::Callback,
                lir_prepare::ErrorKind::BoundaryType => NativeErrorKind::BoundaryType,
                lir_prepare::ErrorKind::Internal => NativeErrorKind::Internal,
            };
            NativeError::new(kind, e.message)
        })
        .collect()
}

/// Runs the shared pipeline with by-value aggregates disabled (NIR's layout always uses heap
/// references) and the native boundary check from `emela-runtime-c`.
pub fn prepare(
    core: &emela_core::Module,
    entry: &Entry,
    options: Options,
) -> Result<Prepared, Vec<NativeError>> {
    let entry = match entry {
        Entry::Main => lir_prepare::Entry::Main,
        Entry::Tests(tests) => lir_prepare::Entry::Tests(
            tests
                .iter()
                .map(|t| lir_prepare::TestEntry {
                    name: t.name.clone(),
                    function: t.function,
                })
                .collect(),
        ),
    };
    let prepared = lir_prepare::prepare_with_check(
        core,
        &entry,
        lir_prepare::Options {
            optimize: options.optimize,
            lir_options: options.lir_options,
        },
        emela_runtime_c::check::unsupported,
    )
    .map_err(convert)?;
    let run = match prepared.entry {
        lir_prepare::Run::Main(main, exports) => Run::Main(main, exports),
        lir_prepare::Run::Tests(tests) => Run::Tests(tests),
    };
    Ok(Prepared {
        lir: prepared.lir,
        entry: run,
        scheduler: prepared.scheduler,
    })
}
