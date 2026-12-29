//! Integration test: plan the real lowered benchmark Core functions and compare reference
//! execution of the planned translation with the source fact-preserving evaluator.

use std::path::{Path, PathBuf};

use emela_driver::{Input, Lower, OsFs, Target, check};
use emela_ir::plan::{
    CostModel, FunctionMetadata, PlanFunction, interpret_plan, loop_body_blocks, plan_function,
    plan_op_counts, plan_op_counts_in_blocks, verify_plan_function,
};
use emela_ir::{EvalValue, Function, OpCounts, Outcome, eval_with_limit, lower_function, verify};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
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

fn find_fn(core: &emela_core::Module, name: &str) -> emela_core::FnId {
    core.functions
        .iter()
        .find_map(|(id, f)| (f.name == name).then_some(id))
        .unwrap_or_else(|| panic!("function {name} not found"))
}

fn lower_named(core: &emela_core::Module, name: &str) -> Function {
    let id = find_fn(core, name);
    let f = lower_function(core, id).unwrap_or_else(|e| {
        panic!(
            "lowering {name} failed:\n{}",
            e.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    verify(&f).unwrap_or_else(|errors| {
        panic!(
            "verify {name} failed:\n{}",
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    f
}

fn plan_and_verify(f: &Function) -> PlanFunction {
    let plan = plan_function(f, &FunctionMetadata::new(), &CostModel::default())
        .unwrap_or_else(|e| panic!("planning {} failed: {e}", f.name));
    verify_plan_function(&plan).unwrap_or_else(|errors| {
        panic!(
            "plan verify {} failed:\n{}",
            f.name,
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let counts = plan_op_counts(&plan);
    let mut loop_rc_ops = 0u32;
    for (bid, _) in f.blocks.iter() {
        if let Some(blocks) = loop_body_blocks(f, bid) {
            loop_rc_ops += plan_op_counts_in_blocks(&plan, &blocks).rc_or_drop_ops();
        }
    }
    eprintln!(
        "plan {}: values={} stack={} inline={} borrowed={} unique={} region={} rc={} deopts={} rc_dups={} releases={} aliases={} loop_rc_ops={}",
        f.name,
        plan.values.len(),
        plan.stats.stack_values,
        plan.stats.inline_values,
        plan.stats.borrowed_values,
        plan.stats.unique_values,
        plan.stats.region_values,
        plan.stats.reference_counted_values,
        plan.stats.deopt_values,
        counts.rc_dups,
        counts.release_ops,
        counts.aliases,
        loop_rc_ops,
    );
    plan
}

fn int_array(values: impl IntoIterator<Item = i32>) -> EvalValue {
    EvalValue::Array(values.into_iter().map(EvalValue::Int).collect())
}

fn outcome(source: &Function, plan: &PlanFunction, args: &[EvalValue], limit: u64) -> Outcome {
    let source_result = eval_with_limit(source, args, limit);
    let planned = interpret_plan(&plan, args);
    assert_eq!(
        planned.result.result.outcome, source_result.outcome,
        "planned translation must match the reference evaluator"
    );
    eprintln!(
        "  eval {}: {} planned_rc_dups={} planned_releases={}",
        source.name,
        OpCounts::summary(&planned.eval_counts),
        planned.plan_counts.rc_dups,
        planned.plan_counts.release_ops,
    );
    planned.result.result.outcome
}

#[test]
fn real_fannkuch_and_nbody_core_functions_plan_and_verify() {
    let fannkuch = benchmark_core("benchmark/problems/fannkuch-redux/emela");
    let mut fannkuch_plans = Vec::new();
    for name in ["run", "next", "count_flips", "flip", "shift", "refill"] {
        let f = lower_named(&fannkuch, name);
        let plan = plan_and_verify(&f);
        fannkuch_plans.push((f, plan));
    }
    let n = 5usize;
    let run = &fannkuch_plans[0];
    let args = [
        int_array(0..n as i32),
        int_array(std::iter::repeat_n(0, n)),
        EvalValue::Int(n as i32),
        EvalValue::Int(n as i32),
        EvalValue::Int(0),
        EvalValue::Int(0),
        EvalValue::Int(0),
    ];
    let result = outcome(&run.0, &run.1, &args, 50_000_000);
    match result {
        Outcome::Returned(EvalValue::Record(ref fields)) => {
            assert_eq!(
                fields,
                &vec![EvalValue::Int(11), EvalValue::Int(7)],
                "fannkuch n=5 planned outcome"
            );
        }
        other => panic!("fannkuch run did not return a pair: {other:?}"),
    }
    let run_counts = plan_op_counts(&run.1);
    assert_eq!(
        run_counts.rc_dups, 6,
        "fannkuch run retains six fallback RcShare operations"
    );
    assert_eq!(run_counts.release_ops, 0);
    assert_eq!(
        loop_rc_ops(&run.0, &run.1),
        8,
        "fannkuch run fallback RC operations in loop blocks"
    );

    let nbody = benchmark_core("benchmark/problems/n-body/emela");
    let planets = lower_named(&nbody, "planets");
    let planets_plan = plan_and_verify(&planets);
    let planets_out = outcome(&planets, &planets_plan, &[], 1_000_000);
    let Outcome::Returned(bodies) = planets_out else {
        panic!("planets did not return");
    };
    let offset = lower_named(&nbody, "offset_momentum");
    let offset_plan = plan_and_verify(&offset);
    let offset_out = outcome(&offset, &offset_plan, &[bodies.clone()], 1_000_000);
    let Outcome::Returned(bodies) = offset_out else {
        panic!("offset_momentum did not return");
    };
    let energy = lower_named(&nbody, "energy$outer");
    let energy_plan = plan_and_verify(&energy);
    let attract = lower_named(&nbody, "attract");
    let attract_plan = plan_and_verify(&attract);
    let positions = lower_named(&nbody, "positions");
    let positions_plan = plan_and_verify(&positions);
    for (name, source, plan) in [
        ("planets", &planets, &planets_plan),
        ("offset_momentum", &offset, &offset_plan),
        ("energy$outer", &energy, &energy_plan),
        ("attract", &attract, &attract_plan),
        ("positions", &positions, &positions_plan),
    ] {
        assert_eq!(
            loop_rc_ops(source, plan),
            0,
            "{name} planned loop contains RC/drop ops"
        );
    }
    let n_bodies = match &bodies {
        EvalValue::Array(values) => values.len() as i32,
        _ => panic!("bodies is not an array"),
    };
    let energy_out = outcome(
        &energy,
        &energy_plan,
        &[
            EvalValue::Int(n_bodies),
            bodies,
            EvalValue::Int(0),
            EvalValue::Float(0.0),
        ],
        5_000_000,
    );
    let Outcome::Returned(EvalValue::Float(energy)) = energy_out else {
        panic!("energy did not return a float");
    };
    assert_eq!(energy.to_bits(), 0xbfc5a441459acfc8u64);
    for name in ["velocities", "simulate"] {
        let f = lower_named(&nbody, name);
        let _ = plan_and_verify(&f);
    }
}

fn loop_rc_ops(source: &Function, plan: &PlanFunction) -> u32 {
    let mut total = 0u32;
    for (bid, _) in source.blocks.iter() {
        if let Some(blocks) = loop_body_blocks(source, bid) {
            total += plan_op_counts_in_blocks(plan, &blocks).rc_or_drop_ops();
        }
    }
    total
}
