//! Differential tests for the explicit opt-in Plan -> materialised Low SSA -> C driver path.
//!
//! The default compiler pipeline is not replaced: these tests invoke the `fact_pipeline` API
//! directly, compile emitted Low C with the repository's `cc_command`/`build_executable` helpers,
//! compare results with the reference evaluator and the existing native compiler path, and remove
//! all temporary artifacts.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use emela_driver::{
    FactPipelineOptions, FactPipelineStage, FunctionPipelineReport, Input, LowCFunctionOutcome,
    Lower, OsFs, Target, check, inspect_core_module, prepare_core_function, prepare_fact_function,
    run_core_function_low_c, run_core_program_with_fallback, run_planned_function_low_c,
};
use emela_ir::facts::{
    ArrayElementLayout, DefectKind, Facts, Ownership, Provenance, Repr, Row, Scalar, Type,
};
use emela_ir::ir::{
    Const, Defect, DefectMessage, Event, EventKind, Function, InstOp, Instruction, OrderToken,
    RegionKind, Terminator,
};
use emela_ir::plan::{
    FallbackCode, FunctionMetadata, Obligations, StrategyPlan, interpret_plan, loop_body_blocks,
    plan_op_counts_in_blocks,
};
use emela_ir::{EvalValue, Outcome, eval_traced_with_limit, verify};
use smol_str::SmolStr;
use std::os::unix::fs::PermissionsExt;

const INITIAL_ENERGY_BITS: u64 = 0xbfc5a441459acfc8;
const ONE_SIMULATION_ENERGY_BITS: u64 = 0xbfc5a43f830e2430;
const TWO_SIMULATIONS_ENERGY_BITS: u64 = 0xbfc5a43dbe5b5e1a;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

static TEST_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn test_temp_dir(label: &str) -> PathBuf {
    let seq = TEST_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "emela-pipeline-test-{}-{label}-{seq}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("create test temp dir");
    dir
}

fn benchmark_core(relative: &str) -> emela_core::Module {
    let path = repo_root().join(relative);
    let input = Input::resolve(&OsFs, &path).expect("benchmark input resolves");
    let mut lower = Lower::default().with_target(Target::Native);
    let (analysis, program) = check(&OsFs, &input, &mut lower);
    assert!(
        !analysis.has_errors(),
        "benchmark failed to check:\n{}",
        analysis
            .diagnostics
            .iter()
            .map(|d| format!("{d:?}"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    program.expect("benchmark lowers to monomorphic Core")
}

fn int_array(values: impl IntoIterator<Item = i32>) -> EvalValue {
    EvalValue::Array(values.into_iter().map(EvalValue::Int).collect())
}

fn serialize_eval_value(value: &EvalValue) -> String {
    match value {
        EvalValue::Int(value) => format!("i:{value}"),
        EvalValue::Bool(value) => format!("b:{}", if *value { 1 } else { 0 }),
        EvalValue::Float(value) => format!("f:0x{:016x}", value.to_bits()),
        EvalValue::String(text) => format!("s:{}", hex(text.as_bytes())),
        EvalValue::Error(text) => format!("e:{}", hex(text.as_bytes())),
        EvalValue::Record(fields) => format!(
            "r({})",
            fields
                .iter()
                .map(serialize_eval_value)
                .collect::<Vec<_>>()
                .join(",")
        ),
        EvalValue::Sum { variant, fields } => format!(
            "v{variant}({})",
            fields
                .iter()
                .map(serialize_eval_value)
                .collect::<Vec<_>>()
                .join(",")
        ),
        EvalValue::Array(elements) => format!(
            "a[{}]",
            elements
                .iter()
                .map(serialize_eval_value)
                .collect::<Vec<_>>()
                .join(",")
        ),
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn run_function(
    core: &emela_core::Module,
    name: &str,
    args: &[EvalValue],
    options: &FactPipelineOptions,
) -> (
    FunctionPipelineReport,
    String,
    emela_ir::eval::TracedEvalResult,
) {
    let prepared = prepare_core_function(core, name, &options.cost_model);
    assert!(
        prepared.materialized.is_some(),
        "{name} should prepare through the explicit path: {:?}",
        prepared.report.fallback
    );
    let materialized = prepared.materialized.as_ref().unwrap();
    let expected = eval_traced_with_limit(&materialized.function, args, 100_000_000);
    let outcome = run_core_function_low_c(core, name, args, options)
        .unwrap_or_else(|error| panic!("running {name} failed: {error}"));
    let LowCFunctionOutcome::Executed(run) = outcome else {
        panic!("{name} unexpectedly fell back: {outcome:?}");
    };
    assert!(run.report.emitted_c, "{name} should emit C");
    assert!(run.report.materialized, "{name} should materialize");
    assert!(run.report.c_module_source_bytes > run.report.c_function_source_bytes);
    assert!(run.report.c_function_source_bytes > 0);
    assert!(run.executable_bytes > 0);
    let expected_line = match &expected.result.outcome {
        Outcome::Returned(value) => format!("outcome returned {}", serialize_eval_value(value)),
        other => panic!("{name} expected returned outcome, got {other:?}"),
    };
    assert_eq!(
        run.output.trim_end(),
        expected_line,
        "{name}: low C output must match the reference evaluator"
    );
    (run.report, run.output, expected)
}

#[test]
fn explicit_path_runs_real_benchmark_functions_and_falls_back_for_programs() {
    let options = FactPipelineOptions::default();
    let fannkuch = benchmark_core("benchmark/problems/fannkuch-redux/emela");
    for (n, sum, most) in [(5usize, 11i32, 7i32), (7, 228, 16)] {
        let args = [
            int_array(0..n as i32),
            int_array(std::iter::repeat_n(0, n)),
            EvalValue::Int(n as i32),
            EvalValue::Int(n as i32),
            EvalValue::Int(0),
            EvalValue::Int(0),
            EvalValue::Int(0),
        ];
        let (report, output, expected) = run_function(&fannkuch, "run", &args, &options);
        assert_eq!(
            output.trim_end(),
            format!("outcome returned r(i:{sum},i:{most})")
        );
        assert!(matches!(
            expected.result.outcome,
            Outcome::Returned(EvalValue::Record(_))
        ));
        if n == 5 {
            assert_eq!(
                expected.result.counts.value_copies, 122,
                "fannkuch run n=5 materialised execution executes 122 explicit CopyValues"
            );
        }
        assert!(report.planned && report.materialized && report.emitted_c);
        assert!(report.static_ownership);
        assert_eq!(report.plan_stats.rc_fallbacks, 0);
        assert_eq!(report.plan_ops.rc_dups, 0);
        assert_eq!(report.plan_ops.static_entry_copies, 2);
        assert_eq!(report.plan_ops.static_share_copies, 1);
        assert_eq!(report.plan_ops.elided_ownership_probes, 6);
        assert_eq!(report.loop_plan_rc_ops, 0);
        assert_eq!(report.c_stats.loop_rc_or_drop_ops(), 0);
        assert_eq!(report.c_stats.rc_or_drop_ops(), 0);
        assert_eq!(report.c_stats.ownership_probes, 0);
        assert_eq!(report.c_stats.value_copies, 3);
        assert_eq!(report.c_stats.loop_value_copies, 1);

        let program = run_core_program_with_fallback(&fannkuch, &[n.to_string().into()], &options)
            .expect("fannkuch program fallback runs");
        assert_eq!(program.exit_code, 0);
        assert_eq!(program.output, format!("{sum}\n{most}\n"));
        assert!(!program.report.used_low_c_entry);
        assert!(
            program
                .report
                .fallback_reason
                .as_deref()
                .is_some_and(|reason| reason.contains("core-lowering"))
        );
        let main_report = program
            .report
            .functions
            .iter()
            .find(|report| report.name == "main")
            .expect("main report present");
        assert!(main_report.fallback.is_some());
        assert!(!main_report.emitted_c);
        let run_report = program
            .report
            .functions
            .iter()
            .find(|report| report.name == "run")
            .expect("run report present");
        assert!(run_report.emitted_c);
        assert_eq!(run_report.c_stats, report.c_stats);
        assert!(program.executable_bytes > 0);
    }

    let nbody = benchmark_core("benchmark/problems/n-body/emela");
    let (_, planets_output, planets_eval) = run_function(&nbody, "planets", &[], &options);
    let bodies = match &planets_eval.result.outcome {
        Outcome::Returned(value) => value.clone(),
        other => panic!("planets did not return: {other:?}"),
    };
    assert!(
        planets_output.contains("outcome returned a["),
        "{planets_output}"
    );
    let (_, offset_output, offset_eval) = run_function(
        &nbody,
        "offset_momentum",
        std::slice::from_ref(&bodies),
        &options,
    );
    assert!(offset_output.contains("outcome returned a["));
    let bodies = match &offset_eval.result.outcome {
        Outcome::Returned(value) => value.clone(),
        other => panic!("offset_momentum did not return: {other:?}"),
    };
    let n = match &bodies {
        EvalValue::Array(values) => values.len() as i32,
        other => panic!("bodies is not an array: {other:?}"),
    };
    let energy_args = |bodies: &EvalValue| {
        [
            EvalValue::Int(n),
            bodies.clone(),
            EvalValue::Int(0),
            EvalValue::Float(0.0),
        ]
    };
    let (energy_report, _, energy_eval) =
        run_function(&nbody, "energy$outer", &energy_args(&bodies), &options);
    assert!(!energy_report.static_ownership);
    assert_eq!(energy_report.c_stats.rc_or_drop_ops(), 0);
    assert_eq!(energy_report.c_stats.loop_rc_or_drop_ops(), 0);
    assert_eq!(energy_report.c_stats.array_allocs, 0);
    assert_eq!(energy_report.c_stats.array_copies, 0);
    assert_eq!(energy_report.c_stats.value_copies, 0);
    let Outcome::Returned(EvalValue::Float(initial)) = &energy_eval.result.outcome else {
        panic!("energy did not return Float");
    };
    assert_eq!(initial.to_bits(), INITIAL_ENERGY_BITS);

    let (velocities_report, _, velocities_eval) = run_function(
        &nbody,
        "velocities",
        &[bodies.clone(), EvalValue::Int(0), EvalValue::Float(0.01)],
        &options,
    );
    assert!(velocities_report.static_ownership);
    assert_eq!(velocities_report.c_stats.loop_rc_or_drop_ops(), 0);
    assert_eq!(velocities_report.c_stats.ownership_probes, 0);
    assert_eq!(velocities_report.c_stats.value_copies, 1);
    assert_eq!(velocities_report.c_stats.loop_value_copies, 0);
    let velocities_bodies = match &velocities_eval.result.outcome {
        Outcome::Returned(value) => value.clone(),
        other => panic!("velocities did not return: {other:?}"),
    };
    let (positions_report, _, positions_eval) = run_function(
        &nbody,
        "positions",
        &[velocities_bodies, EvalValue::Int(0), EvalValue::Float(0.01)],
        &options,
    );
    assert!(positions_report.static_ownership);
    assert_eq!(positions_report.c_stats.loop_rc_or_drop_ops(), 0);
    assert_eq!(positions_report.c_stats.value_copies, 1);
    assert_eq!(positions_report.c_stats.loop_value_copies, 0);
    let positioned = match &positions_eval.result.outcome {
        Outcome::Returned(value) => value.clone(),
        other => panic!("positions did not return: {other:?}"),
    };
    let (_, _, positioned_energy) =
        run_function(&nbody, "energy$outer", &energy_args(&positioned), &options);
    let Outcome::Returned(EvalValue::Float(value)) = &positioned_energy.result.outcome else {
        panic!("energy did not return Float");
    };
    assert_eq!(value.to_bits(), ONE_SIMULATION_ENERGY_BITS);
    let body_elements = match &bodies {
        EvalValue::Array(values) => values.clone(),
        _ => unreachable!(),
    };
    let (attract_report, _, attract_eval) = run_function(
        &nbody,
        "attract",
        &[
            bodies.clone(),
            body_elements[0].clone(),
            EvalValue::Int(0),
            EvalValue::Int(1),
            EvalValue::Float(0.01),
        ],
        &options,
    );
    assert!(attract_report.static_ownership);
    assert_eq!(attract_report.c_stats.loop_rc_or_drop_ops(), 0);
    assert_eq!(attract_report.c_stats.value_copies, 1);
    assert_eq!(attract_report.c_stats.loop_value_copies, 0);
    assert!(matches!(
        attract_eval.result.outcome,
        Outcome::Returned(EvalValue::Array(_))
    ));

    for iterations in [1i32, 2i32] {
        let (_, simulate_output, simulate_eval) = run_function(
            &nbody,
            "simulate",
            &[bodies.clone(), EvalValue::Int(iterations)],
            &options,
        );
        assert!(simulate_output.contains("outcome returned a["));
        let simulated = match &simulate_eval.result.outcome {
            Outcome::Returned(value) => value.clone(),
            other => panic!("simulate did not return: {other:?}"),
        };
        let (report, _, eval) =
            run_function(&nbody, "energy$outer", &energy_args(&simulated), &options);
        assert_eq!(report.c_stats.rc_or_drop_ops(), 0);
        let Outcome::Returned(EvalValue::Float(value)) = &eval.result.outcome else {
            panic!("energy did not return Float");
        };
        let expected_bits = if iterations == 1 {
            ONE_SIMULATION_ENERGY_BITS
        } else {
            TWO_SIMULATIONS_ENERGY_BITS
        };
        assert_eq!(value.to_bits(), expected_bits);
    }

    for (iterations, expected_bits, expected_rounded) in [
        ("0", INITIAL_ENERGY_BITS, "-169075164"),
        ("1", ONE_SIMULATION_ENERGY_BITS, "-169074954"),
        ("2", TWO_SIMULATIONS_ENERGY_BITS, "-169074743"),
    ] {
        let program = run_core_program_with_fallback(&nbody, &[iterations.into()], &options)
            .expect("n-body program fallback runs");
        assert_eq!(program.exit_code, 0);
        let lines: Vec<&str> = program.output.lines().collect();
        assert_eq!(lines.len(), 2, "n-body output: {:?}", program.output);
        assert_eq!(lines[0], "-169075164");
        assert_eq!(lines[1], expected_rounded);
        let value = f64::from_bits(expected_bits);
        assert_eq!(
            (value * 1_000_000_000.0).round() as i64,
            expected_rounded.parse::<i64>().unwrap()
        );
        assert!(!program.report.used_low_c_entry);
        assert!(program.report.fallback_reason.is_some());
    }

    // Measurement report: honest per-function counts and static sizes for the hot functions.
    let names = ["run", "next", "count_flips", "flip", "shift", "refill"];
    for name in names {
        let prepared = prepare_core_function(&fannkuch, name, &options.cost_model);
        let r = &prepared.report;
        assert!(r.emitted_c, "{name}: {r:?}");
        assert!(r.c_stats.direct_calls == 0);
        eprintln!(
            "pipeline report fannkuch {name}: plan(static={} rc_fallback={} rc_dup={} release={} loop_rc={} entry_copy={} share_move={} share_copy={} probe_elided={} static_set={} pinned={}) materialized(conv={} share={} drop={} observes={} resets={}) C(bytes={} fn_bytes={} alloc={} copy={} value_copy={} share={} drop={} retain={} release={} probe={} copy_boundary={} loop_share={} loop_retain={} loop_copy={} loop_value_copy={} loop_probe={})",
            r.static_ownership,
            r.plan_stats.rc_fallbacks,
            r.plan_ops.rc_dups,
            r.plan_ops.release_ops,
            r.loop_plan_rc_ops,
            r.plan_ops.static_entry_copies,
            r.plan_ops.static_share_moves,
            r.plan_ops.static_share_copies,
            r.plan_ops.elided_ownership_probes,
            r.plan_ops.static_sets,
            r.plan_stats.preserved_release_points,
            r.materialization_stats.conversions,
            r.materialization_stats.rc_shares,
            r.materialization_stats.releases,
            r.materialization_stats.observes,
            r.materialization_stats.region_resets,
            r.c_module_source_bytes,
            r.c_function_source_bytes,
            r.c_stats.array_allocs,
            r.c_stats.array_copies,
            r.c_stats.value_copies,
            r.c_stats.array_shares,
            r.c_stats.array_drops,
            r.c_stats.array_retains,
            r.c_stats.array_releases,
            r.c_stats.ownership_probes,
            r.c_stats.call_boundary_copies,
            r.c_stats.loop_array_shares,
            r.c_stats.loop_array_retains,
            r.c_stats.loop_array_copies,
            r.c_stats.loop_value_copies,
            r.c_stats.loop_ownership_probes,
        );
    }
    for name in [
        "planets",
        "offset_momentum",
        "energy$outer",
        "attract",
        "positions",
        "velocities",
        "simulate",
    ] {
        let prepared = prepare_core_function(&nbody, name, &options.cost_model);
        let r = &prepared.report;
        assert!(r.emitted_c, "{name}: {r:?}");
        assert!(r.c_module_source_bytes > r.c_function_source_bytes);
        assert!(r.c_function_source_bytes > 0);
        eprintln!(
            "pipeline report nbody {name}: plan(static={} rc_fallback={} rc_dup={} release={} loop_rc={} entry_copy={} share_move={} share_copy={} probe_elided={} static_set={}) materialized(conv={} share={} drop={} observes={} resets={}) C(bytes={} fn_bytes={} alloc={} copy={} value_copy={} share={} drop={} retain={} release={} probe={} copy_boundary={} loop_share={} loop_retain={} loop_copy={} loop_value_copy={} loop_probe={})",
            r.static_ownership,
            r.plan_stats.rc_fallbacks,
            r.plan_ops.rc_dups,
            r.plan_ops.release_ops,
            r.loop_plan_rc_ops,
            r.plan_ops.static_entry_copies,
            r.plan_ops.static_share_moves,
            r.plan_ops.static_share_copies,
            r.plan_ops.elided_ownership_probes,
            r.plan_ops.static_sets,
            r.materialization_stats.conversions,
            r.materialization_stats.rc_shares,
            r.materialization_stats.releases,
            r.materialization_stats.observes,
            r.materialization_stats.region_resets,
            r.c_module_source_bytes,
            r.c_function_source_bytes,
            r.c_stats.array_allocs,
            r.c_stats.array_copies,
            r.c_stats.value_copies,
            r.c_stats.array_shares,
            r.c_stats.array_drops,
            r.c_stats.array_retains,
            r.c_stats.array_releases,
            r.c_stats.ownership_probes,
            r.c_stats.call_boundary_copies,
            r.c_stats.loop_array_shares,
            r.c_stats.loop_array_retains,
            r.c_stats.loop_array_copies,
            r.c_stats.loop_value_copies,
            r.c_stats.loop_ownership_probes,
        );
    }
}

#[test]
fn explicit_path_reports_structured_fallbacks_for_unsupported_functions() {
    let options = FactPipelineOptions::default();
    let nbody = benchmark_core("benchmark/problems/n-body/emela");
    for name in ["main", "size_arg"] {
        let outcome = prepare_core_function(&nbody, name, &options.cost_model);
        let fallback = outcome
            .report
            .fallback
            .clone()
            .unwrap_or_else(|| panic!("{name} should fall back"));
        assert!(!outcome.report.emitted_c, "{name}");
        assert_eq!(
            fallback.stage,
            emela_driver::FactPipelineStage::CoreLowering,
            "{name}: {fallback}"
        );
        assert!(!fallback.message.is_empty());
        let run = run_core_function_low_c(&nbody, name, &[], &options)
            .expect("fallback is reported, not a build error");
        assert!(matches!(run, LowCFunctionOutcome::Fallback(_)));
    }
    let missing = prepare_core_function(&nbody, "not_a_function", &options.cost_model);
    assert_eq!(
        missing.report.fallback.as_ref().unwrap().stage,
        emela_driver::FactPipelineStage::CoreLowering
    );
    assert!(
        missing
            .report
            .fallback
            .as_ref()
            .unwrap()
            .message
            .contains("not present")
    );
}

fn facts(ty: Type, repr: emela_ir::facts::Repr) -> Facts {
    let mut facts = Facts::new(ty, repr);
    facts.effects = Some(Row::pure());
    facts.defects = Some(Row::pure());
    facts
}

#[test]
fn explicit_path_preserves_finalizer_and_with_release_order() {
    let layout = ArrayElementLayout::Word;
    let mut function = Function::new(SmolStr::from("resource"), Type::Int);
    let mut array_facts = facts(Type::Array(Box::new(Type::Int)), Repr::Ref);
    array_facts.ownership = Some(Ownership::Owned);
    array_facts.element_layout = Some(layout.clone());
    array_facts.provenance = Provenance::Parameter;
    let array = function.alloc_value(SmolStr::from("a"), array_facts);
    function.params.push(array);
    let mut string_facts = facts(Type::String, Repr::Ref);
    string_facts.ownership = Some(Ownership::Owned);
    string_facts.provenance = Provenance::Parameter;
    let string_param = function.alloc_value(SmolStr::from("s"), string_facts);
    function.params.push(string_param);
    let entry = function.entry;
    for (token, detail) in [(0u32, "open"), (1, "close")] {
        let order = OrderToken(token);
        function.blocks[entry].insts.push(Instruction::new(
            None,
            InstOp::Observe(Event {
                kind: EventKind::WithRelease,
                order,
                detail: Some(SmolStr::from(detail)),
            }),
        ));
        function.blocks[entry].insts.push(Instruction::new(
            None,
            InstOp::Drop {
                value: if token == 0 { array } else { string_param },
            },
        ));
    }
    let zero = function.alloc_value(
        SmolStr::from("zero"),
        facts(Type::Int, Repr::Scalar(Scalar::I32)),
    );
    function.blocks[entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    function.blocks[entry].term = Some(Terminator::Return { value: zero });
    verify(&function).expect("release fixture verifies");
    let metadata = FunctionMetadata::new()
        .with_type_obligations(
            Type::Array(Box::new(Type::Int)),
            Obligations::pure_data().with_finalizer(),
        )
        .with_type_obligations(Type::String, Obligations::pure_data().with_with_release());
    let args = [
        EvalValue::Array(vec![EvalValue::Int(1)]),
        EvalValue::String("x".to_owned()),
    ];
    let options = FactPipelineOptions::default();
    let outcome = run_planned_function_low_c(&function, &metadata, &args, &options)
        .expect("release-order fixture builds");
    let LowCFunctionOutcome::Executed(run) = outcome else {
        panic!("release fixture fell back");
    };
    assert_eq!(run.report.materialization_stats.releases, 2);
    assert_eq!(run.report.materialization_stats.observes, 2);
    // Two Drop points and two Observe(WithRelease) release points are preserved.
    assert_eq!(run.report.plan_stats.preserved_release_points, 4);
    // `array_drops` counts array Drop calls; the string Drop is a trace-only no-op.
    assert_eq!(run.report.c_stats.array_drops, 1);
    assert!(
        !run.report.static_ownership,
        "finalizer/with obligations keep the reference-counted path"
    );
    let source = eval_traced_with_limit(&function, &args, 1000);
    let materialized = prepare_fact_function_checked(&function, &metadata, &options);
    assert_eq!(
        eval_traced_with_limit(&materialized, &args, 1000).trace,
        source.trace,
        "finalizer and with release events keep source order"
    );
    let lines: Vec<&str> = run.output.lines().collect();
    assert_eq!(lines.len(), 5, "release output: {}", run.output);
    assert!(lines[0].starts_with("trace obs with_release 0 hex:6f70656e"));
    assert!(lines[1].starts_with("trace drop "));
    assert!(lines[2].starts_with("trace obs with_release 1 hex:636c6f7365"));
    assert!(lines[3].starts_with("trace drop "));
    assert_eq!(lines[4], "outcome returned i:0");
    // The plan interpretation layer keeps the same release/observation sequence.
    let plan = emela_ir::plan::plan_function(&function, &metadata, &options.cost_model)
        .expect("release plan");
    let interpreted = interpret_plan(&plan, &args).expect("plan interprets");
    assert_eq!(
        interpreted.result.trace, source.trace,
        "interpret_plan keeps release/observation order"
    );

    // A release followed by a defect keeps the observation/release/defect order and order token.
    let mut defect_function = Function::new(SmolStr::from("release_defect"), Type::Int);
    let mut array_facts = facts(Type::Array(Box::new(Type::Int)), Repr::Ref);
    array_facts.ownership = Some(Ownership::Owned);
    array_facts.element_layout = Some(layout.clone());
    array_facts.provenance = Provenance::Parameter;
    let array = defect_function.alloc_value(SmolStr::from("a"), array_facts);
    defect_function.params.push(array);
    let entry = defect_function.entry;
    defect_function.blocks[entry].insts.push(Instruction::new(
        None,
        InstOp::Observe(Event {
            kind: EventKind::WithRelease,
            order: OrderToken(0),
            detail: Some(SmolStr::from("close")),
        }),
    ));
    defect_function.blocks[entry]
        .insts
        .push(Instruction::new(None, InstOp::Drop { value: array }));
    defect_function.blocks[entry].term = Some(Terminator::Defect(Defect {
        kind: DefectKind::Panic,
        order: OrderToken(1),
        message: DefectMessage::Static(SmolStr::from("after release")),
    }));
    verify(&defect_function).expect("defect release fixture verifies");
    let metadata = FunctionMetadata::new().with_type_obligations(
        Type::Array(Box::new(Type::Int)),
        Obligations::pure_data().with_finalizer(),
    );
    let outcome = run_planned_function_low_c(
        &defect_function,
        &metadata,
        &[EvalValue::Array(vec![EvalValue::Int(1)])],
        &options,
    )
    .expect("defect release fixture builds");
    let LowCFunctionOutcome::Executed(run) = outcome else {
        panic!("defect release fixture fell back");
    };
    let lines: Vec<&str> = run.output.lines().collect();
    assert_eq!(lines.len(), 4, "defect release output: {}", run.output);
    assert!(lines[0].starts_with("trace obs with_release 0"));
    assert!(lines[1].starts_with("trace drop "));
    assert_eq!(lines[2], "trace defect panic 1");
    assert_eq!(
        lines[3],
        "outcome defect panic 1 hex:61667465722072656c65617365"
    );
}

fn prepare_fact_function_checked(
    function: &Function,
    metadata: &FunctionMetadata,
    options: &FactPipelineOptions,
) -> Function {
    let prepared = emela_driver::prepare_fact_function(function, metadata, &options.cost_model);
    assert!(prepared.report.emitted_c, "{:?}", prepared.report.fallback);
    prepared.materialized.expect("materialised").function
}

#[test]
fn explicit_path_inspect_core_module_reports_all_functions_without_building() {
    let options = FactPipelineOptions::default();
    let nbody = benchmark_core("benchmark/problems/n-body/emela");
    let report = inspect_core_module(&nbody, &options.cost_model);
    assert!(!report.used_low_c_entry);
    assert!(report.fallback_reason.is_none());
    let expected_names: Vec<String> = nbody
        .functions
        .iter()
        .map(|(_, function)| function.name.to_string())
        .collect();
    let names: Vec<&str> = report
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(names.len(), expected_names.len());
    for name in &expected_names {
        assert!(
            names.contains(&name.as_str()),
            "inspect_core_module omitted {name}: {names:?}"
        );
    }
    let energy = report
        .functions
        .iter()
        .find(|function| function.name == "energy$outer")
        .expect("energy report present");
    assert!(energy.lowered && energy.planned && energy.materialized && energy.emitted_c);
    assert!(energy.fallback.is_none());
    assert_eq!(energy.c_stats.rc_or_drop_ops(), 0);
    assert!(energy.c_function_source_bytes > 0);
    let main = report
        .functions
        .iter()
        .find(|function| function.name == "main")
        .expect("main report present");
    assert_eq!(
        main.fallback.as_ref().map(|fallback| fallback.stage),
        Some(FactPipelineStage::CoreLowering)
    );
    assert!(!main.emitted_c);
    let prepared = prepare_core_function(&nbody, "energy$outer", &options.cost_model);
    assert_eq!(prepared.report, *energy);
}

#[test]
fn explicit_path_loop_plan_rc_ops_counts_nested_loop_blocks_once() {
    let options = FactPipelineOptions::default();
    let fannkuch = benchmark_core("benchmark/problems/fannkuch-redux/emela");
    let prepared = prepare_core_function(&fannkuch, "run", &options.cost_model);
    let plan = prepared.plan.as_ref().expect("run plan prepared");
    assert_eq!(prepared.report.loop_plan_rc_ops, 0);
    assert_eq!(
        prepared.report.plan_ops.rc_dups + prepared.report.plan_ops.release_ops,
        0
    );
    // The real benchmark plan has no RC/drop ops. Inject one synthetic RcShare into a block
    // that belongs to two nested natural loops to keep the union-counting regression
    // non-vacuous: the per-loop sum would count it twice while the union counts it once.
    let mut loop_blocks: Vec<std::collections::BTreeSet<emela_ir::BlockId>> = Vec::new();
    for (bid, _) in plan.source.blocks.iter() {
        if let Some(blocks) = loop_body_blocks(&plan.source, bid) {
            loop_blocks.push(blocks.into_iter().collect());
        }
    }
    let nested = plan
        .source
        .blocks
        .iter()
        .map(|(bid, _)| bid)
        .find(|bid| loop_blocks.iter().filter(|body| body.contains(bid)).count() >= 2)
        .expect("fannkuch run has a block nested inside at least two natural loops");
    let mut synthetic = plan.clone();
    let value = synthetic
        .values
        .iter()
        .find(|value| matches!(value.ty, emela_ir::Type::Array(_)))
        .expect("array value")
        .value;
    if let Some(block) = synthetic
        .blocks
        .iter_mut()
        .find(|block| block.block == nested)
    {
        block.ops.push(emela_ir::plan::PlanOp::RcShare {
            source_index: 0,
            result: None,
            value,
        });
    }
    let mut per_loop_sum = 0u32;
    let mut union_blocks = std::collections::BTreeSet::new();
    for blocks in &loop_blocks {
        let list: Vec<_> = blocks.iter().copied().collect();
        per_loop_sum += plan_op_counts_in_blocks(&synthetic, &list).rc_or_drop_ops();
        union_blocks.extend(blocks.iter().copied());
    }
    let union_blocks: Vec<_> = union_blocks.into_iter().collect();
    let expected = plan_op_counts_in_blocks(&synthetic, &union_blocks).rc_or_drop_ops();
    assert_eq!(expected, 1);
    assert!(
        per_loop_sum > expected,
        "nested loop block must make the per-loop sum exceed the union count: \
         per-loop sum {per_loop_sum}, union {expected}"
    );
    assert!(
        prepared.report.loop_plan_rc_ops
            <= prepared.report.plan_ops.rc_dups + prepared.report.plan_ops.release_ops
    );
}

fn simple_int_function(name: &str, value: i64) -> Function {
    let mut function = Function::new(SmolStr::from(name), Type::Int);
    let c = function.alloc_value("c", facts(Type::Int, Repr::Scalar(Scalar::I32)));
    let entry = function.entry;
    function.blocks[entry]
        .insts
        .push(Instruction::new(Some(c), InstOp::Const(Const::Int(value))));
    function.blocks[entry].term = Some(Terminator::Return { value: c });
    verify(&function).expect("simple int function verifies");
    function
}

#[test]
fn explicit_path_uses_configured_compiler() {
    let function = simple_int_function("answer", 7);
    let metadata = FunctionMetadata::new();
    let (cc, flags) = emela_driver::cc_command();
    let dir = test_temp_dir("custom_cc");
    let marker = dir.join("cc-invocations.log");
    let wrapper = dir.join("custom-cc.sh");
    let shell_quote =
        |path: &Path| format!("'{}'", path.display().to_string().replace('\'', "'\\''"));
    let script = format!(
        "#!/bin/sh\nprintf '%s\\n' \"$@\" >> {}\nexec {} \"$@\"\n",
        shell_quote(&marker),
        shell_quote(&cc)
    );
    std::fs::write(&wrapper, script).expect("write custom compiler wrapper");
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755))
        .expect("make custom compiler wrapper executable");
    let options = FactPipelineOptions {
        cost_model: Default::default(),
        cc: Some((wrapper.clone(), flags)),
    };
    let outcome = run_planned_function_low_c(&function, &metadata, &[], &options)
        .expect("custom compiler run succeeds");
    let LowCFunctionOutcome::Executed(run) = outcome else {
        panic!("simple function fell back: {outcome:?}");
    };
    assert_eq!(run.output.trim_end(), "outcome returned i:7");
    let log = std::fs::read_to_string(&marker).expect("custom compiler wrapper was invoked");
    assert!(
        log.lines().any(|line| line == "main.c"),
        "custom compiler invocation must include main.c: {log}"
    );
    assert!(
        log.lines().any(|line| line.ends_with("main.c")),
        "custom compiler invocation must compile the generated C source: {log}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn explicit_path_reports_fallbacks_after_core_lowering() {
    let options = FactPipelineOptions::default();

    // Verification: the input function itself fails the Low SSA verifier.
    let invalid = Function::new("invalid_function", Type::Int);
    let prepared = prepare_fact_function(&invalid, &FunctionMetadata::new(), &options.cost_model);
    let fallback = prepared
        .report
        .fallback
        .as_ref()
        .expect("invalid function falls back");
    assert_eq!(
        fallback.stage,
        FactPipelineStage::Verification,
        "{fallback}"
    );
    assert!(!fallback.message.is_empty());
    assert!(
        !prepared.report.planned && !prepared.report.materialized && !prepared.report.emitted_c
    );
    assert!(
        prepared.plan.is_none() && prepared.materialized.is_none() && prepared.c_module.is_none()
    );

    // Planning: a verified function with an inherited loop region lacking a scope header is
    // rejected by the plan verifier at the planning stage.
    let mut planning_fixture = simple_int_function("planning_fallback", 3);
    planning_fixture.add_region(SmolStr::from("unused_loop"), RegionKind::LoopIteration);
    verify(&planning_fixture).expect("planning fallback fixture verifies as Low SSA");
    let prepared = prepare_fact_function(
        &planning_fixture,
        &FunctionMetadata::new(),
        &options.cost_model,
    );
    let fallback = prepared
        .report
        .fallback
        .as_ref()
        .expect("planning fixture falls back");
    assert_eq!(fallback.stage, FactPipelineStage::Planning, "{fallback}");
    assert!(!fallback.message.is_empty());
    assert!(!prepared.report.materialized && !prepared.report.emitted_c);
    assert!(prepared.plan.is_none() && prepared.materialized.is_none());

    // Source-preserving fallback: a verified scalar parameter with a Region representation has no
    // ReprConvert to the natural scalar representation, so planning keeps the source
    // representation with Deopt and materialisation and C emission succeed.
    let mut region_param_fixture = Function::new("source_repr_preserved", Type::Int);
    let mut region_param_facts = facts(Type::Int, Repr::Region);
    region_param_facts.provenance = Provenance::Parameter;
    let param = region_param_fixture.alloc_value("x", region_param_facts);
    region_param_fixture.params.push(param);
    let entry = region_param_fixture.entry;
    region_param_fixture.blocks[entry].term = Some(Terminator::Return { value: param });
    verify(&region_param_fixture).expect("source-preserving representation fixture verifies");
    let prepared = prepare_fact_function(
        &region_param_fixture,
        &FunctionMetadata::new(),
        &options.cost_model,
    );
    assert!(
        prepared.report.fallback.is_none(),
        "source-preserving representation fixture prepares: {:?}",
        prepared.report.fallback
    );
    assert!(prepared.report.planned && prepared.report.materialized && prepared.report.emitted_c);
    let plan = prepared.plan.as_ref().expect("plan is retained");
    assert!(matches!(
        &plan.value(param).expect("parameter plan").strategy,
        StrategyPlan::Deopt { reason } if reason.code == FallbackCode::PreserveOriginal
    ));
    assert!(prepared.materialized.is_some() && prepared.c_module.is_some());

    // C emission: the materialised function contains a DirectCall with no MaterializedCall
    // record, which the module verifier refuses before emitting C.
    let mut emission_fixture = Function::new("emission_fallback", Type::Int);
    let zero = emission_fixture.alloc_value("zero", facts(Type::Int, Repr::Scalar(Scalar::I32)));
    let entry = emission_fixture.entry;
    emission_fixture.blocks[entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    emission_fixture.blocks[entry].insts.push(Instruction::new(
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("missing_callee"),
            args: Vec::new(),
        },
    ));
    emission_fixture.blocks[entry].term = Some(Terminator::Return { value: zero });
    verify(&emission_fixture).expect("emission fallback fixture verifies");
    let prepared = prepare_fact_function(
        &emission_fixture,
        &FunctionMetadata::new(),
        &options.cost_model,
    );
    let fallback = prepared
        .report
        .fallback
        .as_ref()
        .expect("emission fixture falls back");
    assert_eq!(fallback.stage, FactPipelineStage::CEmission, "{fallback}");
    assert!(
        fallback.message.contains("matching call record"),
        "{fallback}"
    );
    assert!(prepared.report.planned && prepared.report.materialized);
    assert!(!prepared.report.emitted_c);
    assert!(prepared.materialized.is_some() && prepared.c_module.is_none());
}
