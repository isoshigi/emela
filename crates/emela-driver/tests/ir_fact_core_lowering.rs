//! Differential integration tests lowering real benchmark Core IR into `emela-ir`.
//!
//! Each test compiles the actual benchmark source through the public frontend
//! (`emela_driver::check` with the lowering frontend), takes the resulting
//! monomorphic Core module, lowers the hot functions into fact-preserving SSA,
//! verifies them, executes them with the reference evaluator, and compares the
//! observable output with the existing compiler path (native C backend and
//! executable, or the Core path's output) plus the C baseline bits where the
//! old CLI only prints rounded decimal output.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use emela_driver::{Input, Lower, OsFs, Output, RunOptions, Target, cc_command, check, run};
use emela_ir::{
    EvalResult, EvalValue, Function, OpCounts, Outcome, eval_with_limit, lower_function, verify,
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
        .unwrap_or_else(|| {
            let names: Vec<&str> = core
                .functions
                .iter()
                .map(|(_, f)| f.name.as_str())
                .collect();
            panic!("function {name} not found; available: {names:?}")
        })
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
    if let Err(errors) = verify(&f) {
        panic!(
            "verify {name} failed:\n{}",
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        );
    }
    f
}

fn eval_ok(f: &Function, args: &[EvalValue], what: &str) -> EvalResult {
    let result = eval_with_limit(f, args, 100_000_000);
    assert!(
        matches!(result.outcome, Outcome::Returned(_)),
        "{what} did not return normally: {:?}",
        result.outcome
    );
    result
}

fn returned<'a>(result: &'a EvalResult, what: &str) -> &'a EvalValue {
    match &result.outcome {
        Outcome::Returned(value) => value,
        other => panic!("{what} did not return normally: {other:?}"),
    }
}

fn counts_line(label: &str, counts: &OpCounts) -> String {
    format!(
        "{label}: {} sum_new={} sum_tag={} sum_field={} share={}",
        counts.summary(),
        counts.enum_new,
        counts.enum_tag,
        counts.enum_field,
        counts.shares
    )
}

/// Runs the existing native compiler path on a benchmark project and returns
/// its stdout (one output line per element). Requires a working C compiler.
fn run_old_native(relative: &str, args: &[&str]) -> Vec<String> {
    let path = repo_root().join(relative);
    let input = Input::resolve(&OsFs, &path).expect("benchmark input resolves");
    let (cc, flags) = cc_command();
    let flag_refs: Vec<&str> = flags.iter().map(String::as_str).collect();
    let mut backend = crate::c_common::with_cached_runtime(&cc, &flag_refs);
    static SEQ: AtomicUsize = AtomicUsize::new(0);
    let out_dir = std::env::temp_dir().join(format!(
        "emela-ir-fact-core-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let options = RunOptions {
        out_dir: out_dir.clone(),
        js_host: emela_driver::js_host_program(),
        args: args.iter().map(|a| (*a).into()).collect(),
        output: Output::Capture,
    };
    let (analysis, output) = run(
        &OsFs,
        &input,
        &mut Lower::default().with_target(Target::Native),
        &mut backend,
        &options,
        |_, _| {},
    );
    let _ = std::fs::remove_dir_all(&out_dir);
    assert!(
        !analysis.has_errors(),
        "old compiler path failed:\n{}",
        analysis
            .diagnostics
            .iter()
            .map(|d| format!("{d:?}"))
            .collect::<Vec<_>>()
            .join("\n")
    );
    let output = output.expect("old compiler path produced output");
    assert_eq!(
        output.code,
        0,
        "old path exited with {}; stderr: {}",
        output.code,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout)
        .expect("stdout is UTF-8")
        .lines()
        .map(str::to_owned)
        .collect()
}

fn int_array(values: impl IntoIterator<Item = i32>) -> EvalValue {
    EvalValue::Array(values.into_iter().map(EvalValue::Int).collect())
}

#[test]
fn fannkuch_real_core_lowering_matches_old_compiler() {
    let core = benchmark_core("benchmark/problems/fannkuch-redux/emela");
    let run_fn = lower_named(&core, "run");
    // Lower and verify the other hot functions too; they are inlined into `run`
    // and are also directly lowerable verification units.
    for name in ["next", "count_flips", "flip", "shift", "refill"] {
        let f = lower_named(&core, name);
        assert!(!f.blocks.is_empty());
    }

    for n in [5usize, 7usize] {
        let perm = int_array(0..n as i32);
        let count = int_array(std::iter::repeat_n(0, n));
        let args = [
            perm,
            count,
            EvalValue::Int(n as i32),
            EvalValue::Int(n as i32),
            EvalValue::Int(0),
            EvalValue::Int(0),
            EvalValue::Int(0),
        ];
        let result = eval_ok(&run_fn, &args, &format!("fannkuch run n={n}"));
        let EvalValue::Record(fields) = returned(&result, "fannkuch run") else {
            panic!(
                "fannkuch run returned {:?}, expected a pair record",
                result.outcome
            );
        };
        assert_eq!(fields.len(), 2);
        let (sum, most) = match (&fields[0], &fields[1]) {
            (EvalValue::Int(sum), EvalValue::Int(most)) => (*sum, *most),
            other => panic!("fannkuch pair fields are not Ints: {other:?}"),
        };

        let old = run_old_native("benchmark/problems/fannkuch-redux/emela", &[&n.to_string()]);
        assert_eq!(old.len(), 2, "fannkuch old compiler output: {old:?}");
        assert_eq!(
            old[0],
            sum.to_string(),
            "fannkuch n={n} sum vs old compiler path"
        );
        assert_eq!(
            old[1],
            most.to_string(),
            "fannkuch n={n} most vs old compiler path"
        );
        // Published C baseline values (checked alongside the old path output).
        let expected = if n == 5 { (11, 7) } else { (228, 16) };
        assert_eq!((sum, most), expected, "fannkuch n={n} C baseline pair");
        let counts = &result.counts;
        assert_eq!(counts.defects_raised, 0);
        assert_eq!(
            counts.array_get_proven, 0,
            "lowering must not invent range/size proof facts"
        );
        assert!(counts.bounds_guards > 0, "explicit bounds guards remain");
        assert!(counts.ownership_guards > 0, "explicit COW probes remain");
        assert!(counts.array_set_unique > 0 && counts.array_set_copy > 0);
        assert!(counts.enum_new > 0 && counts.enum_tag > 0 && counts.enum_field > 0);
        eprintln!(
            "{}",
            counts_line(&format!("fannkuch run n={n}"), &result.counts)
        );
    }
}

fn body_bits(fields: &[EvalValue]) -> [u64; 7] {
    let mut bits = [0u64; 7];
    for (i, field) in fields.iter().enumerate() {
        let EvalValue::Float(value) = field else {
            panic!("body field {i} is not Float: {field:?}");
        };
        bits[i] = value.to_bits();
    }
    bits
}

fn bodies_from_planets(f: &Function, offset_momentum: &Function) -> (EvalResult, EvalResult) {
    let planets = eval_ok(f, &[], "planets");
    let planets_value = returned(&planets, "planets").clone();
    let offset = eval_ok(offset_momentum, &[planets_value], "offset_momentum");
    (planets, offset)
}

fn energy_bits(energy: &Function, bodies: &EvalValue) -> (u64, i64, EvalResult) {
    let n = match bodies {
        EvalValue::Array(elements) => elements.len() as i32,
        _ => panic!("bodies is not an array"),
    };
    let result = eval_ok(
        energy,
        &[
            EvalValue::Int(n),
            bodies.clone(),
            EvalValue::Int(0),
            EvalValue::Float(0.0),
        ],
        "energy",
    );
    let EvalValue::Float(value) = returned(&result, "energy") else {
        panic!("energy returned {:?}, expected Float", result.outcome);
    };
    let rounded = (value * 1_000_000_000.0).round() as i64;
    (value.to_bits(), rounded, result)
}

/// Builds a Core wrapper `fn(p0..pn) -> (Array[Body], Array[Body])` that calls `attract`
/// once and returns both the original array value and the updated array from the same
/// evaluation, so input preservation is observed directly inside the evaluator.
fn attract_wrapper(core: &emela_core::Module, attract: emela_core::FnId) -> Function {
    let mut core = core.clone();
    let params = core.functions[attract].params.clone();
    let ret = core.functions[attract].ret;
    let param_tys: Vec<emela_core::TypeId> = params.iter().map(|p| core.locals[*p].ty).collect();
    let pair_ty = core.tuple(vec![ret, ret]);
    let wrapper = core.declare("attract_wrapper", false);
    let wrapper_params: Vec<emela_core::Local> = param_tys
        .iter()
        .enumerate()
        .map(|(i, ty)| core.local(&format!("p{i}"), *ty))
        .collect();
    let call = emela_core::Expr::Call {
        callee: emela_core::Callee::Direct {
            f: attract,
            ty_args: Vec::new(),
        },
        args: wrapper_params
            .iter()
            .map(|p| emela_core::Expr::Var(*p))
            .collect(),
        fails: false,
        suspends: false,
    };
    let body = emela_core::Expr::Tuple(vec![emela_core::Expr::Var(wrapper_params[0]), call]);
    core.define(wrapper, wrapper_params, pair_ty, body);
    lower_named(&core, "attract_wrapper")
}

const INITIAL_ENERGY_BITS: u64 = 0xbfc5a441459acfc8;
const ONE_SIMULATION_ENERGY_BITS: u64 = 0xbfc5a43f830e2430;
const TWO_SIMULATIONS_ENERGY_BITS: u64 = 0xbfc5a43dbe5b5e1a;

#[test]
fn nbody_real_core_lowering_matches_old_compiler() {
    let core = benchmark_core("benchmark/problems/n-body/emela");
    let planets = lower_named(&core, "planets");
    let offset_momentum = lower_named(&core, "offset_momentum");
    let energy = lower_named(&core, "energy$outer");
    let attract = lower_named(&core, "attract");
    let positions = lower_named(&core, "positions");
    let velocities = lower_named(&core, "velocities");
    let simulate = lower_named(&core, "simulate");

    // Build the concrete initial bodies from the real lowered `planets` and
    // `offset_momentum` functions rather than pasting constants.
    let (planets_result, offset_result) = bodies_from_planets(&planets, &offset_momentum);
    let bodies = returned(&offset_result, "offset_momentum").clone();
    let EvalValue::Array(body_elements) = &bodies else {
        panic!(
            "offset_momentum returned non-array {:?}",
            offset_result.outcome
        );
    };
    assert_eq!(body_elements.len(), 5);
    assert!(matches!(&body_elements[0], EvalValue::Record(fields) if fields.len() == 7));
    let _ = body_bits(match &body_elements[0] {
        EvalValue::Record(fields) => fields,
        _ => unreachable!(),
    });
    eprintln!("{}", counts_line("nbody planets", &planets_result.counts));
    eprintln!(
        "{}",
        counts_line("nbody offset_momentum", &offset_result.counts)
    );

    let (initial_bits, initial_rounded, initial_eval) = energy_bits(&energy, &bodies);
    assert_eq!(
        initial_bits, INITIAL_ENERGY_BITS,
        "initial energy exact bits"
    );
    assert_eq!(initial_eval.counts.defects_raised, 0);
    assert_eq!(initial_eval.counts.array_get_proven, 0);
    assert_eq!(initial_eval.counts.array_get, 15);
    assert_eq!(initial_eval.counts.bounds_guards, 15);
    eprintln!(
        "{}",
        counts_line("nbody energy initial", &initial_eval.counts)
    );

    // Old compiler path output for 0, 1 and 2 simulation steps.
    let old_zero = run_old_native("benchmark/problems/n-body/emela", &["0"]);
    let old_one = run_old_native("benchmark/problems/n-body/emela", &["1"]);
    let old_two = run_old_native("benchmark/problems/n-body/emela", &["2"]);
    assert_eq!(old_zero.len(), 2, "n-body old output (0): {old_zero:?}");
    assert_eq!(old_one.len(), 2, "n-body old output (1): {old_one:?}");
    assert_eq!(old_two.len(), 2, "n-body old output (2): {old_two:?}");
    assert_eq!(
        old_zero[0],
        initial_rounded.to_string(),
        "initial energy vs old path"
    );
    assert_eq!(
        old_one[0],
        initial_rounded.to_string(),
        "initial energy vs old path (n=1)"
    );
    assert_eq!(
        old_two[0],
        initial_rounded.to_string(),
        "initial energy vs old path (n=2)"
    );

    // `simulate` with 0 steps returns the same bodies.
    let sim0 = eval_ok(
        &simulate,
        &[bodies.clone(), EvalValue::Int(0)],
        "simulate 0",
    );
    let (bits0, rounded0, _) = energy_bits(&energy, returned(&sim0, "simulate 0"));
    assert_eq!(bits0, INITIAL_ENERGY_BITS);
    assert_eq!(rounded0, initial_rounded);
    assert_eq!(
        old_zero[1],
        rounded0.to_string(),
        "0-step energy vs old path"
    );

    for (iterations, old, expected_bits) in [
        (1i32, &old_one, ONE_SIMULATION_ENERGY_BITS),
        (2i32, &old_two, TWO_SIMULATIONS_ENERGY_BITS),
    ] {
        let sim = eval_ok(
            &simulate,
            &[bodies.clone(), EvalValue::Int(iterations)],
            &format!("simulate {iterations}"),
        );
        let (bits, rounded, energy_eval) =
            energy_bits(&energy, returned(&sim, &format!("simulate {iterations}")));
        assert_eq!(
            bits, expected_bits,
            "{iterations}-iteration energy exact bits"
        );
        assert_eq!(
            old[1],
            rounded.to_string(),
            "{iterations}-iteration energy vs old path"
        );
        assert_eq!(sim.counts.defects_raised, 0);
        assert_eq!(sim.counts.array_get_proven, 0);
        assert!(sim.counts.bounds_guards > 0);
        assert!(sim.counts.ownership_guards > 0);
        assert!(sim.counts.array_set_unique > 0 && sim.counts.array_set_copy > 0);
        eprintln!(
            "{}",
            counts_line(&format!("nbody simulate {iterations}"), &sim.counts)
        );
        eprintln!(
            "{}",
            counts_line(
                &format!("nbody energy after {iterations}"),
                &energy_eval.counts
            )
        );
    }

    // Exercise the lowered `velocities`, `positions` and `attract` functions
    // directly: positions(velocities(bodies)) must equal simulate(bodies, 1).
    let vel = eval_ok(
        &velocities,
        &[bodies.clone(), EvalValue::Int(0), EvalValue::Float(0.01)],
        "velocities",
    );
    let pos = eval_ok(
        &positions,
        &[
            returned(&vel, "velocities").clone(),
            EvalValue::Int(0),
            EvalValue::Float(0.01),
        ],
        "positions",
    );
    let (direct_bits, direct_rounded, _) = energy_bits(&energy, returned(&pos, "positions"));
    assert_eq!(
        direct_bits, ONE_SIMULATION_ENERGY_BITS,
        "direct velocities+positions bits"
    );
    assert_eq!(direct_rounded, old_one[1].parse::<i64>().unwrap());
    let attract_args = [
        bodies.clone(),
        body_elements[0].clone(),
        EvalValue::Int(0),
        EvalValue::Int(1),
        EvalValue::Float(0.01),
    ];
    let updated = eval_ok(&attract, &attract_args, "attract");
    let EvalValue::Array(updated_bodies) = returned(&updated, "attract") else {
        panic!("attract did not return an array");
    };
    assert_eq!(updated_bodies.len(), 5);
    assert!(
        updated.counts.array_set_unique > 0 && updated.counts.array_set_copy > 0,
        "attract must exercise both the unique and copy Array.set arms: {}",
        updated.counts.summary()
    );

    // Evaluate a wrapper that calls attract and returns both the original and updated arrays
    // from the same evaluation, proving attract's copy-on-write path leaves its input unchanged.
    let wrapper = attract_wrapper(&core, find_fn(&core, "attract"));
    let wrapped = eval_ok(&wrapper, &attract_args, "attract wrapper");
    let EvalValue::Record(wrapped_fields) = returned(&wrapped, "attract wrapper") else {
        panic!("attract wrapper did not return a pair record");
    };
    assert_eq!(wrapped_fields.len(), 2);
    assert_eq!(
        wrapped_fields[0], bodies,
        "attract must not mutate its input"
    );
    assert_ne!(
        wrapped_fields[1], bodies,
        "attract must return the updated array"
    );
    let (_, _, original_energy) = energy_bits(&energy, &wrapped_fields[0]);
    assert_eq!(
        returned(&original_energy, "energy input unchanged"),
        &EvalValue::Float(f64::from_bits(INITIAL_ENERGY_BITS))
    );
    assert!(
        wrapped.counts.array_set_unique > 0 && wrapped.counts.array_set_copy > 0,
        "attract wrapper must exercise both Array.set arms: {}",
        wrapped.counts.summary()
    );
    eprintln!("{}", counts_line("nbody velocities", &vel.counts));
    eprintln!("{}", counts_line("nbody positions", &pos.counts));
    eprintln!("{}", counts_line("nbody attract", &updated.counts));
    eprintln!("{}", counts_line("nbody attract wrapper", &wrapped.counts));
}
