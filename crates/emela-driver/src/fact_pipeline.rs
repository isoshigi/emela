//! Explicit opt-in boundary for the Plan -> materialised Low SSA -> C path.
//!
//! The default `check`, `run` and code generation pipeline is unchanged: the functions here are
//! only reached when a caller invokes this module directly. They lower monomorphic Core functions
//! into the fact-preserving SSA fragment, derive metadata, plan memory strategies, materialise
//! verified Low SSA and emit the explicit C backend from `emela_codegen_c::low`. When a function
//! or construct is outside the supported fragment, the structured report records the failing
//! stage and message; whole-program builds fall back to the existing native C compiler path so
//! output and exit status remain the baseline.
//!
//! The module also exposes [`run_planned_function_low_c`], which plans and materialises an
//! already lowered fact-preserving function with explicit metadata (including finalizer and
//! `with` release obligations). Real finalizer/`with` callbacks are not executed by this path;
//! release and observation events are emitted and verified in order without claiming callback
//! execution.

use std::ffi::OsString;
use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use emela_codegen_c::low::{
    LOW_RUNTIME_C_FILE, LOW_RUNTIME_FILES, LowCFunctionStats, LowCModule, emit_low_harness,
    emit_low_module,
};
use emela_codegen_c::{BUNDLED_DIR, Entry, RUNTIME_C_FILE, RUNTIME_FILES};
use emela_ir::plan::{
    CostModel, FunctionMetadata, MaterializationStats, MaterializedFunction, MaterializedModule,
    PlanFunction, PlanOpCounts, PlanStats, derive_core_function_metadata, loop_body_blocks,
    materialize_function, plan_function, plan_op_counts, plan_op_counts_in_blocks,
    verify_materialized_function, verify_plan_function,
};
use emela_ir::{EvalValue, Function, lower_function, verify};

use crate::backend::c::{C_ENTRY_FILE, build_executable, cc_command, run_native};
use crate::run::Output;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Options of the explicit Plan/Low SSA C path.
#[derive(Debug, Clone, Default)]
pub struct FactPipelineOptions {
    /// The cost model passed to the memory-strategy planner.
    pub cost_model: CostModel,
    /// C compiler and trailing arguments; `None` uses [`cc_command`].
    pub cc: Option<(PathBuf, Vec<String>)>,
}

/// The stage that stopped a function or construct from using the explicit path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FactPipelineStage {
    CoreLowering,
    Verification,
    Planning,
    Materialization,
    CEmission,
}

impl FactPipelineStage {
    pub fn name(self) -> &'static str {
        match self {
            FactPipelineStage::CoreLowering => "core-lowering",
            FactPipelineStage::Verification => "verification",
            FactPipelineStage::Planning => "planning",
            FactPipelineStage::Materialization => "materialization",
            FactPipelineStage::CEmission => "c-emission",
        }
    }
}

/// Structured fallback of one function or construct.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFallback {
    pub stage: FactPipelineStage,
    pub message: String,
}

impl fmt::Display for FunctionFallback {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.stage.name(), self.message)
    }
}

/// Per-function plan, materialisation and emitted C summary.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FunctionPipelineReport {
    pub name: String,
    pub lowered: bool,
    pub planned: bool,
    pub materialized: bool,
    pub emitted_c: bool,
    pub fallback: Option<FunctionFallback>,
    pub plan_stats: PlanStats,
    pub plan_ops: PlanOpCounts,
    /// Whether planning selected the static pure-data ownership plan.
    pub static_ownership: bool,
    /// Planned `RcShare`/`Release` operations in natural-loop blocks.
    pub loop_plan_rc_ops: u32,
    pub materialization_stats: MaterializationStats,
    /// Total emitted C bytes for a standalone single-function module (type helpers included).
    pub c_module_source_bytes: usize,
    /// Emitted C bytes of the function body itself.
    pub c_function_source_bytes: usize,
    pub c_stats: LowCFunctionStats,
}

/// One function prepared through lower/plan/materialise/emit, or its structured fallback.
#[derive(Debug, Clone)]
pub struct FunctionPreparation {
    pub report: FunctionPipelineReport,
    pub plan: Option<PlanFunction>,
    pub materialized: Option<MaterializedFunction>,
    pub c_module: Option<LowCModule>,
}

/// Result of compiling and running one function through the explicit Low C path.
#[derive(Debug, Clone)]
pub struct LowCFunctionRun {
    pub report: FunctionPipelineReport,
    pub c_source: String,
    pub c_source_bytes: usize,
    pub c_function_source_bytes: usize,
    pub executable_bytes: u64,
    pub output: String,
}

/// Outcome of running a core or fact-preserving function through the explicit path.
#[derive(Debug, Clone)]
pub enum LowCFunctionOutcome {
    Executed(LowCFunctionRun),
    Fallback(FunctionPipelineReport),
}

/// Whole-program report with per-function summaries and the program fallback decision.
#[derive(Debug, Clone)]
pub struct FactPipelineReport {
    pub functions: Vec<FunctionPipelineReport>,
    pub used_low_c_entry: bool,
    pub fallback_reason: Option<String>,
}

/// Result of running a native program through the explicit program entry point.
#[derive(Debug, Clone)]
pub struct ProgramRunOutcome {
    pub report: FactPipelineReport,
    pub output: String,
    pub exit_code: i32,
    pub executable_bytes: u64,
}

/// Failure to build or run a program or C output (I/O, C compiler or harness mismatch).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactPipelineError {
    Io(String),
    Compile(String),
    Build(String),
    Harness(String),
}

impl fmt::Display for FactPipelineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FactPipelineError::Io(message) => write!(f, "io error: {message}"),
            FactPipelineError::Compile(message) => write!(f, "compile error: {message}"),
            FactPipelineError::Build(message) => write!(f, "build error: {message}"),
            FactPipelineError::Harness(message) => write!(f, "harness error: {message}"),
        }
    }
}

impl std::error::Error for FactPipelineError {}

/// A temporary directory removed on drop.
struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Result<Self, FactPipelineError> {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "emela-fact-pipeline-{}-{}-{seq}",
            std::process::id(),
            label
        ));
        std::fs::create_dir_all(&path)
            .map_err(|e| FactPipelineError::Io(format!("{}: {e}", path.display())))?;
        Ok(TempDir { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn c_function_source_bytes(source: &str, symbol: &str) -> usize {
    let needle = format!("void {symbol}(");
    let Some(start) = source.find(&needle) else {
        return 0;
    };
    let rest = &source[start..];
    rest.find("\n}\n").map(|end| end + 3).unwrap_or(rest.len())
}

fn verify_fact_function(
    function: &Function,
    metadata: &FunctionMetadata,
    model: &CostModel,
    lowered: bool,
) -> FunctionPreparation {
    let mut report = FunctionPipelineReport {
        name: function.name.to_string(),
        lowered,
        ..Default::default()
    };
    if let Err(errors) = verify(function) {
        report.fallback = Some(FunctionFallback {
            stage: FactPipelineStage::Verification,
            message: errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
        });
        return FunctionPreparation {
            report,
            plan: None,
            materialized: None,
            c_module: None,
        };
    }
    let plan = match plan_function(function, metadata, model) {
        Ok(plan) => plan,
        Err(error) => {
            report.fallback = Some(FunctionFallback {
                stage: FactPipelineStage::Planning,
                message: error.to_string(),
            });
            return FunctionPreparation {
                report,
                plan: None,
                materialized: None,
                c_module: None,
            };
        }
    };
    if let Err(errors) = verify_plan_function(&plan) {
        report.fallback = Some(FunctionFallback {
            stage: FactPipelineStage::Planning,
            message: errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
        });
        return FunctionPreparation {
            report,
            plan: None,
            materialized: None,
            c_module: None,
        };
    }
    report.planned = true;
    report.plan_stats = plan.stats;
    report.plan_ops = plan_op_counts(&plan);
    report.static_ownership = plan.static_ownership.is_some();
    // Count each block at most once across all natural loops so RC/drop operations in a block
    // nested inside multiple loops are not counted once per enclosing loop.
    let mut loop_blocks: std::collections::BTreeSet<emela_ir::BlockId> =
        std::collections::BTreeSet::new();
    for (bid, _) in plan.source.blocks.iter() {
        if let Some(blocks) = loop_body_blocks(&plan.source, bid) {
            loop_blocks.extend(blocks);
        }
    }
    let loop_blocks: Vec<emela_ir::BlockId> = loop_blocks.into_iter().collect();
    report.loop_plan_rc_ops = plan_op_counts_in_blocks(&plan, &loop_blocks).rc_or_drop_ops();
    let materialized = match materialize_function(&plan) {
        Ok(materialized) => materialized,
        Err(error) => {
            report.fallback = Some(FunctionFallback {
                stage: FactPipelineStage::Materialization,
                message: error.to_string(),
            });
            return FunctionPreparation {
                report,
                plan: Some(plan),
                materialized: None,
                c_module: None,
            };
        }
    };
    if let Err(errors) = verify_materialized_function(&materialized) {
        report.fallback = Some(FunctionFallback {
            stage: FactPipelineStage::Materialization,
            message: errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
        });
        return FunctionPreparation {
            report,
            plan: Some(plan),
            materialized: None,
            c_module: None,
        };
    }
    report.materialized = true;
    report.materialization_stats = MaterializationStats {
        functions: 1,
        conversions: materialized.conversions.len() as u32,
        calls: 0,
        ..Default::default()
    };
    for (_, block) in materialized.function.blocks.iter() {
        for inst in &block.insts {
            match inst.op {
                emela_ir::InstOp::Alias { .. } => report.materialization_stats.aliases += 1,
                emela_ir::InstOp::Share { .. } => report.materialization_stats.rc_shares += 1,
                emela_ir::InstOp::Drop { .. } => report.materialization_stats.releases += 1,
                emela_ir::InstOp::Observe(_) => report.materialization_stats.observes += 1,
                emela_ir::InstOp::RegionReset { .. } => {
                    report.materialization_stats.region_resets += 1
                }
                _ => {}
            }
        }
    }
    report.materialization_stats.elided_drops = materialized.plan_counts.elided_drops;
    let module = MaterializedModule {
        functions: vec![materialized.clone()],
        calls: Vec::new(),
        stats: Default::default(),
    };
    let c_module = match emit_low_module(&module) {
        Ok(module) => module,
        Err(error) => {
            report.fallback = Some(FunctionFallback {
                stage: FactPipelineStage::CEmission,
                message: error.to_string(),
            });
            return FunctionPreparation {
                report,
                plan: Some(plan),
                materialized: Some(materialized),
                c_module: None,
            };
        }
    };
    report.emitted_c = true;
    report.c_stats = c_module
        .stats
        .functions
        .first()
        .copied()
        .unwrap_or_default();
    report.c_module_source_bytes = c_module.source.len();
    report.c_function_source_bytes = c_module
        .symbols
        .first()
        .map(|symbol| c_function_source_bytes(&c_module.source, symbol))
        .unwrap_or(0);
    FunctionPreparation {
        report,
        plan: Some(plan),
        materialized: Some(materialized),
        c_module: Some(c_module),
    }
}

/// Plans and materialises an already lowered fact-preserving function with explicit metadata.
pub fn prepare_fact_function(
    function: &Function,
    metadata: &FunctionMetadata,
    model: &CostModel,
) -> FunctionPreparation {
    verify_fact_function(function, metadata, model, true)
}

/// Prepares one monomorphic Core function by name through the explicit path.
pub fn prepare_core_function(
    core: &emela_core::Module,
    name: &str,
    model: &CostModel,
) -> FunctionPreparation {
    let Some((id, _)) = core.functions.iter().find(|(_, f)| f.name == name) else {
        return FunctionPreparation {
            report: FunctionPipelineReport {
                name: name.to_owned(),
                fallback: Some(FunctionFallback {
                    stage: FactPipelineStage::CoreLowering,
                    message: format!("function {name} is not present in the Core module"),
                }),
                ..Default::default()
            },
            plan: None,
            materialized: None,
            c_module: None,
        };
    };
    let function = match lower_function(core, id) {
        Ok(function) => function,
        Err(errors) => {
            return FunctionPreparation {
                report: FunctionPipelineReport {
                    name: name.to_owned(),
                    lowered: false,
                    fallback: Some(FunctionFallback {
                        stage: FactPipelineStage::CoreLowering,
                        message: errors
                            .iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join("; "),
                    }),
                    ..Default::default()
                },
                plan: None,
                materialized: None,
                c_module: None,
            };
        }
    };
    let metadata = match derive_core_function_metadata(core, id, &function) {
        Ok(metadata) => metadata,
        Err(error) => {
            return FunctionPreparation {
                report: FunctionPipelineReport {
                    name: name.to_owned(),
                    lowered: true,
                    fallback: Some(FunctionFallback {
                        stage: FactPipelineStage::Planning,
                        message: error.to_string(),
                    }),
                    ..Default::default()
                },
                plan: None,
                materialized: None,
                c_module: None,
            };
        }
    };
    verify_fact_function(&function, &metadata, model, true)
}

/// Prepares each named monomorphic Core function in order.
pub fn prepare_core_functions(
    core: &emela_core::Module,
    names: &[&str],
    model: &CostModel,
) -> Vec<FunctionPreparation> {
    names
        .iter()
        .map(|name| prepare_core_function(core, name, model))
        .collect()
}

fn names_of_core_functions(core: &emela_core::Module) -> Vec<String> {
    core.functions
        .iter()
        .map(|(_, f)| f.name.to_string())
        .collect()
}

fn run_prepared_function(
    report: FunctionPipelineReport,
    materialized: MaterializedFunction,
    c_module: LowCModule,
    args: &[EvalValue],
    options: &FactPipelineOptions,
) -> Result<LowCFunctionOutcome, FactPipelineError> {
    let module = MaterializedModule {
        functions: vec![materialized],
        calls: Vec::new(),
        stats: Default::default(),
    };
    let harness = emit_low_harness(&module, 0, args)
        .map_err(|error| FactPipelineError::Harness(error.to_string()))?;
    let c_source = format!("{}\n{}", c_module.source, harness);
    let dir = TempDir::new("fn")?;
    std::fs::write(dir.path.join("main.c"), &c_source)
        .map_err(|e| FactPipelineError::Io(format!("write main.c: {e}")))?;
    for (name, contents) in LOW_RUNTIME_FILES {
        std::fs::write(dir.path.join(name), contents)
            .map_err(|e| FactPipelineError::Io(format!("write {name}: {e}")))?;
    }
    let (cc, flags) = options.cc.clone().unwrap_or_else(cc_command);
    let sources = [PathBuf::from("main.c"), PathBuf::from(LOW_RUNTIME_C_FILE)];
    let executable = build_executable(&cc, &[], &flags, &dir.path, &sources)
        .map_err(|diagnostic| FactPipelineError::Build(format!("{diagnostic:?}")))?;
    let executable_bytes = std::fs::metadata(&executable)
        .map(|metadata| metadata.len())
        .unwrap_or(0);
    let run = run_native(&executable, &[], Output::Capture)
        .map_err(|diagnostic| FactPipelineError::Build(format!("{diagnostic:?}")))?;
    if run.code != 0 {
        return Err(FactPipelineError::Build(format!(
            "low C executable exited with {}: {}",
            run.code,
            String::from_utf8_lossy(&run.stderr)
        )));
    }
    let output = String::from_utf8(run.stdout)
        .map_err(|e| FactPipelineError::Io(format!("low C output is not UTF-8: {e}")))?;
    Ok(LowCFunctionOutcome::Executed(LowCFunctionRun {
        c_source_bytes: c_source.len(),
        c_function_source_bytes: report.c_function_source_bytes,
        report,
        c_source,
        executable_bytes,
        output,
    }))
}

fn run_materialized_preparation(
    preparation: FunctionPreparation,
    args: &[EvalValue],
    options: &FactPipelineOptions,
) -> Result<LowCFunctionOutcome, FactPipelineError> {
    let FunctionPreparation {
        report,
        materialized,
        c_module,
        ..
    } = preparation;
    match (materialized, c_module) {
        (Some(materialized), Some(c_module)) => {
            run_prepared_function(report, materialized, c_module, args, options)
        }
        _ => Ok(LowCFunctionOutcome::Fallback(report)),
    }
}

/// Runs an already lowered fact-preserving function through plan, materialisation and Low C.
pub fn run_planned_function_low_c(
    function: &Function,
    metadata: &FunctionMetadata,
    args: &[EvalValue],
    options: &FactPipelineOptions,
) -> Result<LowCFunctionOutcome, FactPipelineError> {
    let preparation = prepare_fact_function(function, metadata, &options.cost_model);
    if preparation.materialized.is_none() || preparation.c_module.is_none() {
        return Ok(LowCFunctionOutcome::Fallback(preparation.report));
    }
    run_materialized_preparation(preparation, args, options)
}

/// Runs one monomorphic Core function by name through the explicit Low C path.
pub fn run_core_function_low_c(
    core: &emela_core::Module,
    name: &str,
    args: &[EvalValue],
    options: &FactPipelineOptions,
) -> Result<LowCFunctionOutcome, FactPipelineError> {
    let preparation = prepare_core_function(core, name, &options.cost_model);
    if preparation.materialized.is_none() || preparation.c_module.is_none() {
        return Ok(LowCFunctionOutcome::Fallback(preparation.report));
    }
    run_materialized_preparation(preparation, args, options)
}

/// Builds the existing native C compiler output for `core` into `out_dir` and returns the
/// executable. This is the fallback path for whole-program runs.
pub fn compile_native_program(
    core: &emela_core::Module,
    out_dir: &Path,
    options: &FactPipelineOptions,
) -> Result<PathBuf, FactPipelineError> {
    std::fs::create_dir_all(out_dir)
        .map_err(|e| FactPipelineError::Io(format!("{}: {e}", out_dir.display())))?;
    let output = emela_codegen_c::compile(core, &Entry::Main).map_err(|errors| {
        FactPipelineError::Compile(
            errors
                .into_iter()
                .map(|error| error.to_string())
                .collect::<Vec<_>>()
                .join("; "),
        )
    })?;
    std::fs::write(out_dir.join(C_ENTRY_FILE), output.main)
        .map_err(|e| FactPipelineError::Io(format!("write {C_ENTRY_FILE}: {e}")))?;
    for (name, contents) in RUNTIME_FILES {
        std::fs::write(out_dir.join(name), contents)
            .map_err(|e| FactPipelineError::Io(format!("write {name}: {e}")))?;
    }
    let mut sources = vec![PathBuf::from(C_ENTRY_FILE), PathBuf::from(RUNTIME_C_FILE)];
    for (relative, contents) in output.bundled {
        let relative_path = PathBuf::from(BUNDLED_DIR).join(&relative);
        let path = out_dir.join(&relative_path);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| FactPipelineError::Io(format!("create {}: {e}", parent.display())))?;
        }
        std::fs::write(&path, contents)
            .map_err(|e| FactPipelineError::Io(format!("write {}: {e}", path.display())))?;
        sources.push(relative_path);
    }
    sources.extend(output.host_files.into_iter().map(PathBuf::from));
    let (cc, flags) = options.cc.clone().unwrap_or_else(cc_command);
    build_executable(&cc, &[], &flags, out_dir, &sources)
        .map_err(|diagnostic| FactPipelineError::Build(format!("{diagnostic:?}")))
}

/// Analyzes the Core functions for the explicit path and compiles/runs the program through the
/// existing native C compiler fallback.
///
/// The fact-preserving fragment has no whole-program host/effect entry vocabulary, so a benchmark
/// `main` (with effects, `with`, console output or other host operations) is reported as a
/// structured fallback and executed with the existing compiler path, preserving its output.
pub fn run_core_program_with_fallback(
    core: &emela_core::Module,
    args: &[OsString],
    options: &FactPipelineOptions,
) -> Result<ProgramRunOutcome, FactPipelineError> {
    let names = names_of_core_functions(core);
    let name_refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let reports: Vec<FunctionPipelineReport> =
        prepare_core_functions(core, &name_refs, &options.cost_model)
            .into_iter()
            .map(|preparation| preparation.report)
            .collect();
    let entry_name = "main";
    let fallback_reason = reports
        .iter()
        .find(|report| report.name == entry_name)
        .and_then(|report| report.fallback.as_ref())
        .map(|fallback| fallback.to_string())
        .unwrap_or_else(|| {
            "program entry uses the existing native host/entry ABI; the explicit Low C path covers hot functions"
                .to_owned()
        });
    let dir = TempDir::new("program")?;
    let executable = compile_native_program(core, &dir.path, options)?;
    let executable_bytes = std::fs::metadata(&executable)
        .map(|metadata| metadata.len())
        .unwrap_or(0);
    let run = run_native(&executable, args, Output::Capture)
        .map_err(|diagnostic| FactPipelineError::Build(format!("{diagnostic:?}")))?;
    let output = String::from_utf8(run.stdout)
        .map_err(|e| FactPipelineError::Io(format!("native output is not UTF-8: {e}")))?;
    Ok(ProgramRunOutcome {
        report: FactPipelineReport {
            functions: reports,
            used_low_c_entry: false,
            fallback_reason: Some(fallback_reason),
        },
        output,
        exit_code: run.code,
        executable_bytes,
    })
}

/// Prepares every function of a Core module for reporting without building an executable.
pub fn inspect_core_module(core: &emela_core::Module, model: &CostModel) -> FactPipelineReport {
    let names = names_of_core_functions(core);
    let name_refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let reports: Vec<FunctionPipelineReport> = prepare_core_functions(core, &name_refs, model)
        .into_iter()
        .map(|preparation| preparation.report)
        .collect();
    FactPipelineReport {
        functions: reports,
        used_low_c_entry: false,
        fallback_reason: None,
    }
}
