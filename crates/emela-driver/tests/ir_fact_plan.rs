//! Integration test: plan the real lowered benchmark Core functions and compare reference
//! execution of the planned translation with the source fact-preserving evaluator.

use std::path::{Path, PathBuf};

use emela_driver::{Input, Lower, OsFs, Target, check};
use emela_ir::plan::{
    CostModel, MaterializedFunction, PlanFunction, analyze_function, derive_core_function_metadata,
    interpret_plan, loop_body_blocks, materialize_function, plan_function, plan_op_counts,
    plan_op_counts_in_blocks, verify_materialized_function, verify_plan_function,
};
use emela_ir::{
    EvalValue, Function, InstOp, OpCounts, Outcome, eval_traced_with_limit, lower_function, verify,
};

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

fn plan_and_verify(
    core: &emela_core::Module,
    name: &str,
    f: &Function,
) -> (PlanFunction, MaterializedFunction) {
    let id = find_fn(core, name);
    let metadata = derive_core_function_metadata(core, id, f)
        .unwrap_or_else(|e| panic!("deriving metadata for {} failed: {e}", f.name));
    let proofs = analyze_function(f).unwrap_or_else(|e| panic!("analyzing {} failed: {e}", f.name));
    let proofs_again = analyze_function(f).expect("analysis is deterministic");
    assert_eq!(
        proofs, proofs_again,
        "analysis must be deterministic for {}",
        f.name
    );
    assert_eq!(proofs.name, f.name);
    let read_only = proofs
        .values
        .values()
        .filter(|constraints| constraints.read_only)
        .count();
    let proven_unique = proofs
        .values
        .values()
        .filter(|constraints| constraints.proven_unique)
        .count();
    let static_unique = proofs
        .values
        .values()
        .filter(|constraints| constraints.static_unique)
        .count();
    let ranged = proofs
        .values
        .values()
        .filter(|constraints| constraints.range.is_some())
        .count();
    let sized = proofs
        .values
        .values()
        .filter(|constraints| !constraints.sizes.is_empty())
        .count();
    let escaping = proofs
        .values
        .values()
        .filter(|constraints| constraints.escape == emela_ir::plan::EscapeState::Escaping)
        .count();
    let unknown_escape = proofs
        .values
        .values()
        .filter(|constraints| constraints.escape == emela_ir::plan::EscapeState::Unknown)
        .count();
    let plan = plan_function(f, &metadata, &CostModel::default())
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
    let loop_rc_ops = loop_rc_ops(f, &plan);
    assert_eq!(
        counts.rc_dups, 0,
        "{} has no planned RcShare operations",
        f.name
    );
    assert_eq!(
        counts.release_ops, 0,
        "{} has no planned Release operations",
        f.name
    );
    assert_eq!(
        loop_rc_ops, 0,
        "{} has no planned RC/drop operations in loop blocks",
        f.name
    );
    let materialized = materialize_function(&plan)
        .unwrap_or_else(|e| panic!("materialising {} failed: {e}", f.name));
    verify_materialized_function(&materialized)
        .unwrap_or_else(|errors| panic!("materialised {} failed verification: {errors:?}", f.name));
    let materialized_loop_rc = materialized_loop_rc_ops(&materialized);
    eprintln!(
        "plan {}: values={} stack={} inline={} borrowed={} unique={} region={} rc={} deopts={} rc_dups={} releases={} aliases={} loop_rc_ops={} | proofs: read_only={} proven_unique={} static_unique={} ranged={} sized={} escaping={} unknown_escape={} pure={} | materialised: conversions={} aliases={} rc_shares={} releases={} resets={} loop_rc_ops={}",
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
        read_only,
        proven_unique,
        static_unique,
        ranged,
        sized,
        escaping,
        unknown_escape,
        proofs.pure,
        materialized.conversions.len(),
        materialized
            .function
            .blocks
            .iter()
            .flat_map(|(_, block)| &block.insts)
            .filter(|inst| matches!(inst.op, InstOp::Alias { .. }))
            .count(),
        materialized
            .function
            .blocks
            .iter()
            .flat_map(|(_, block)| &block.insts)
            .filter(|inst| matches!(inst.op, InstOp::Share { .. }))
            .count(),
        materialized
            .function
            .blocks
            .iter()
            .flat_map(|(_, block)| &block.insts)
            .filter(|inst| matches!(inst.op, InstOp::Drop { .. }))
            .count(),
        materialized
            .function
            .blocks
            .iter()
            .flat_map(|(_, block)| &block.insts)
            .filter(|inst| matches!(inst.op, InstOp::RegionReset { .. }))
            .count(),
        materialized_loop_rc,
    );
    assert_eq!(
        materialized_loop_rc, loop_rc_ops,
        "materialised loop RC/drop instructions must match the plan fallback count"
    );
    (plan, materialized)
}

fn materialized_loop_rc_ops(materialized: &MaterializedFunction) -> u32 {
    let source = &materialized.function;
    let mut loop_blocks = std::collections::BTreeSet::new();
    for (bid, _) in source.blocks.iter() {
        if let Some(blocks) = loop_body_blocks(source, bid) {
            loop_blocks.extend(blocks);
        }
    }
    source
        .blocks
        .iter()
        .filter(|(block_id, _)| loop_blocks.contains(block_id))
        .flat_map(|(_, block)| &block.insts)
        .filter(|inst| matches!(inst.op, InstOp::Share { .. } | InstOp::Drop { .. }))
        .count() as u32
}

fn int_array(values: impl IntoIterator<Item = i32>) -> EvalValue {
    EvalValue::Array(values.into_iter().map(EvalValue::Int).collect())
}

fn outcome(
    source: &Function,
    plan: &PlanFunction,
    materialized: &MaterializedFunction,
    args: &[EvalValue],
    limit: u64,
) -> (Outcome, OpCounts) {
    let source_result = eval_traced_with_limit(source, args, limit);
    let planned = interpret_plan(plan, args).expect("plan interprets");
    assert_eq!(
        planned.result.result.outcome, source_result.result.outcome,
        "planned translation must match the reference evaluator"
    );
    let low_result = eval_traced_with_limit(&materialized.function, args, limit);
    assert_eq!(
        low_result.result.outcome, source_result.result.outcome,
        "materialised Low SSA must match the reference evaluator"
    );
    eprintln!(
        "  eval {}: {} planned_rc_dups={} planned_releases={} low_rc_shares={} low_drops={} low_resets={}",
        source.name,
        OpCounts::summary(&planned.eval_counts),
        planned.plan_counts.rc_dups,
        planned.plan_counts.release_ops,
        low_result.result.counts.shares,
        low_result.result.counts.drops,
        low_result.result.counts.region_resets,
    );
    // Observation, defect and failure events and their order are preserved exactly. A source
    // Drop is preserved unless its release point was explicitly proved elidable; the expected
    // materialised trace removes exactly those elided drops.
    let mut drop_flags: std::collections::HashMap<emela_ir::ValueId, Vec<bool>> =
        std::collections::HashMap::new();
    for point in &plan.release_points {
        if let emela_ir::plan::ReleaseKind::Drop { value } = point.kind {
            drop_flags.entry(value).or_default().push(point.preserved);
        }
    }
    let mut drop_occurrence: std::collections::HashMap<emela_ir::ValueId, usize> =
        std::collections::HashMap::new();
    let expected_trace: Vec<_> = source_result
        .trace
        .iter()
        .filter_map(|event| match event {
            emela_ir::TraceEvent::Drop { value } => {
                let flags = drop_flags.get(value);
                let index = drop_occurrence.entry(*value).or_insert(0);
                let preserved = flags
                    .and_then(|flags| flags.get(*index).copied().or_else(|| flags.last().copied()))
                    .unwrap_or(true);
                *index += 1;
                preserved.then(|| event.clone())
            }
            _ => Some(event.clone()),
        })
        .collect();
    assert_eq!(
        low_result.trace, expected_trace,
        "materialised observations, defects and preserved/elided drops must match the source order"
    );
    (
        source_result.result.outcome,
        low_result.result.counts.clone(),
    )
}

#[test]
fn real_fannkuch_and_nbody_core_functions_plan_and_verify() {
    let fannkuch = benchmark_core("benchmark/problems/fannkuch-redux/emela");
    let mut fannkuch_plans = Vec::new();
    for name in ["run", "next", "count_flips", "flip", "shift", "refill"] {
        let f = lower_named(&fannkuch, name);
        let (plan, materialized) = plan_and_verify(&fannkuch, name, &f);
        fannkuch_plans.push((f, plan, materialized));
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
    let (result, run_low_counts) = outcome(&run.0, &run.1, &run.2, &args, 50_000_000);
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
        run_counts.rc_dups, 0,
        "fannkuch run has no fallback RcShare operations"
    );
    assert_eq!(run_counts.release_ops, 0);
    assert_eq!(
        loop_rc_ops(&run.0, &run.1),
        0,
        "fannkuch run has no RC/drop operations in loop blocks"
    );
    assert_eq!(
        run_low_counts.shares, 0,
        "fannkuch run n=5 materialised dynamic Share executions"
    );
    assert_eq!(run_low_counts.drops, 0);
    assert_eq!(
        run_low_counts.value_copies, 122,
        "fannkuch run n=5 executes two entry copies and 120 live-Share snapshot copies"
    );

    let nbody = benchmark_core("benchmark/problems/n-body/emela");
    let planets = lower_named(&nbody, "planets");
    let (planets_plan, planets_mat) = plan_and_verify(&nbody, "planets", &planets);
    let (planets_out, _) = outcome(&planets, &planets_plan, &planets_mat, &[], 1_000_000);
    let Outcome::Returned(bodies) = planets_out else {
        panic!("planets did not return");
    };
    let offset = lower_named(&nbody, "offset_momentum");
    let (offset_plan, offset_mat) = plan_and_verify(&nbody, "offset_momentum", &offset);
    let (offset_out, _) = outcome(
        &offset,
        &offset_plan,
        &offset_mat,
        std::slice::from_ref(&bodies),
        1_000_000,
    );
    let Outcome::Returned(bodies) = offset_out else {
        panic!("offset_momentum did not return");
    };
    let energy = lower_named(&nbody, "energy$outer");
    let (energy_plan, energy_mat) = plan_and_verify(&nbody, "energy$outer", &energy);
    let attract = lower_named(&nbody, "attract");
    let (attract_plan, _attract_mat) = plan_and_verify(&nbody, "attract", &attract);
    let positions = lower_named(&nbody, "positions");
    let (positions_plan, _positions_mat) = plan_and_verify(&nbody, "positions", &positions);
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
    let (energy_out, _) = outcome(
        &energy,
        &energy_plan,
        &energy_mat,
        &[
            EvalValue::Int(n_bodies),
            bodies.clone(),
            EvalValue::Int(0),
            EvalValue::Float(0.0),
        ],
        5_000_000,
    );
    let Outcome::Returned(EvalValue::Float(energy_value)) = energy_out else {
        panic!("energy did not return a float");
    };
    assert_eq!(energy_value.to_bits(), 0xbfc5a441459acfc8u64);
    let mut simulate_pair = None;
    let mut velocities_pair = None;
    for name in ["velocities", "simulate"] {
        let f = lower_named(&nbody, name);
        let pair = plan_and_verify(&nbody, name, &f);
        if name == "simulate" {
            simulate_pair = Some((f, pair));
        } else {
            velocities_pair = Some((f, pair));
        }
    }
    let (simulate, (simulate_plan, simulate_mat)) = simulate_pair.expect("simulate lowered");
    for (iterations, expected_bits) in
        [(1i32, 0xbfc5a43f830e2430u64), (2i32, 0xbfc5a43dbe5b5e1au64)]
    {
        let (sim_out, _) = outcome(
            &simulate,
            &simulate_plan,
            &simulate_mat,
            &[bodies.clone(), EvalValue::Int(iterations)],
            5_000_000,
        );
        let Outcome::Returned(simulated_bodies) = sim_out else {
            panic!("simulate did not return bodies");
        };
        let (simulated_energy, _) = outcome(
            &energy,
            &energy_plan,
            &energy_mat,
            &[
                EvalValue::Int(n_bodies),
                simulated_bodies,
                EvalValue::Int(0),
                EvalValue::Float(0.0),
            ],
            5_000_000,
        );
        let Outcome::Returned(EvalValue::Float(value)) = simulated_energy else {
            panic!("simulated energy did not return a float");
        };
        assert_eq!(
            value.to_bits(),
            expected_bits,
            "materialised n-body energy after {iterations} simulation iteration(s)"
        );
    }
    let _ = velocities_pair.expect("velocities lowered");
}

fn loop_rc_ops(source: &Function, plan: &PlanFunction) -> u32 {
    let mut loop_blocks = std::collections::BTreeSet::new();
    for (bid, _) in source.blocks.iter() {
        if let Some(blocks) = loop_body_blocks(source, bid) {
            loop_blocks.extend(blocks);
        }
    }
    let loop_blocks: Vec<_> = loop_blocks.into_iter().collect();
    plan_op_counts_in_blocks(plan, &loop_blocks).rc_or_drop_ops()
}
