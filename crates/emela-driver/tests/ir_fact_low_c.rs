//! Differential tests for the explicit Low SSA C emission path.
//!
//! Each test plans and materialises real or synthetic fact-preserving Low SSA functions, emits
//! C through `emela_codegen_c::low`, compiles it with the repository's native compiler flags and
//! runtime conventions, runs the executable, and compares the printed trace/outcome with the
//! reference evaluator (`eval_traced_with_limit`/`eval_module_traced_with_limit`). Real
//! benchmark functions are also compared with the existing native compiler path and the
//! published C baselines where the existing CLI exposes those outputs.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use emela_codegen_c::low::{
    LOW_RUNTIME_C_FILE, LOW_RUNTIME_FILES, emit_low_function_program, emit_low_module,
    emit_low_program,
};
use emela_driver::{
    Input, Lower, OsFs, Output, RunOptions, Target, build_executable, cc_command, check, run,
    run_native,
};
use emela_ir::eval::{
    EvalValue, Outcome, TraceEvent, TracedEvalResult, eval_module_traced_with_limit,
};
use emela_ir::facts::{
    ArrayElementLayout, DefectKind, EffectAtom, Facts, IntRange, Ownership, Provenance, Repr, Row,
    Scalar, SizeFact, SizeRelation, SizeTerm, Type,
};
use emela_ir::ir::{
    BinaryOp, Block, BlockId, Branch, Const, ConversionKind, Defect, DefectMessage, Event,
    EventKind, FloatOp, Function, InstOp, Instruction, OrderToken, RegionKind, Terminator, ValueId,
};
use emela_ir::plan::{
    CallSiteInput, CallSpecialization, ConstraintState, Convention, CostModel, FallbackCode,
    FallbackPlan, FallbackReason, FunctionMetadata, MaterializedCall, MaterializedFunction,
    MaterializedModule, Obligations, PlanInput, analyze_function, derive_core_function_metadata,
    derive_function_metadata, derive_plan_input_from_functions, interpret_plan,
    materialize_function, materialize_module, plan_function, plan_module,
    verify_materialized_function, verify_materialized_module, verify_plan, verify_plan_function,
};
use emela_ir::{eval_traced_with_limit, lower_function, verify};
use smol_str::SmolStr;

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

fn plan_and_materialize(core: &emela_core::Module, name: &str) -> MaterializedFunction {
    let f = lower_named(core, name);
    let id = find_fn(core, name);
    let metadata = derive_core_function_metadata(core, id, &f)
        .unwrap_or_else(|e| panic!("deriving metadata for {name} failed: {e}"));
    let _proofs = analyze_function(&f).unwrap_or_else(|e| panic!("analyzing {name} failed: {e}"));
    let plan = plan_function(&f, &metadata, &CostModel::default())
        .unwrap_or_else(|e| panic!("planning {name} failed: {e}"));
    verify_plan_function(&plan).unwrap_or_else(|errors| {
        panic!(
            "plan verify {name} failed:\n{}",
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let materialized =
        materialize_function(&plan).unwrap_or_else(|e| panic!("materialising {name} failed: {e}"));
    verify_materialized_function(&materialized)
        .unwrap_or_else(|errors| panic!("materialised {name} failed verification: {errors:?}"));
    materialized
}

fn single_module(function: &MaterializedFunction) -> MaterializedModule {
    let module = MaterializedModule {
        functions: vec![function.clone()],
        calls: Vec::new(),
        stats: Default::default(),
    };
    verify_materialized_module(&module).expect("single-function module verifies");
    module
}

static RUN_SEQ: AtomicUsize = AtomicUsize::new(0);

fn compile_low_source(source: &str, label: &str) -> String {
    let seq = RUN_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "emela-low-c-{}-{}-{seq}",
        std::process::id(),
        label.replace(|c: char| !c.is_ascii_alphanumeric(), "_")
    ));
    std::fs::create_dir_all(&dir).expect("create low C build dir");
    std::fs::write(dir.join("main.c"), source).expect("write main.c");
    for (name, contents) in LOW_RUNTIME_FILES {
        std::fs::write(dir.join(name), contents).expect("write runtime file");
    }
    let (cc, flags) = cc_command();
    let sources = [PathBuf::from("main.c"), PathBuf::from(LOW_RUNTIME_C_FILE)];
    let executable = build_executable(&cc, &[], &flags, &dir, &sources).unwrap_or_else(|d| {
        panic!("failed to compile Low SSA C for {label}: {d:?}\n--- source ---\n{source}")
    });
    let output = run_native(&executable, &[], Output::Capture).expect("run low C executable");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(
        output.code,
        0,
        "low C program {label} exited with {}; stderr: {}",
        output.code,
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("low C stdout is UTF-8")
}

fn run_low_module(
    module: &MaterializedModule,
    entry: usize,
    args: &[EvalValue],
    label: &str,
) -> String {
    let program = emit_low_program(module, entry, args)
        .unwrap_or_else(|e| panic!("emitting Low SSA C for {label} failed: {e}"));
    compile_low_source(&program.source, label)
}

fn run_low_function(function: &MaterializedFunction, args: &[EvalValue], label: &str) -> String {
    let program = emit_low_function_program(function, args)
        .unwrap_or_else(|e| panic!("emitting Low SSA C for {label} failed: {e}"));
    compile_low_source(&program.source, label)
}

fn hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        out.push_str(&format!("{byte:02x}"));
    }
    out
}

fn defect_name(kind: DefectKind) -> &'static str {
    match kind {
        DefectKind::DivideByZero => "divide_by_zero",
        DefectKind::IndexOutOfBounds => "index_out_of_bounds",
        DefectKind::OwnershipViolation => "ownership_violation",
        DefectKind::AssertFailed => "assert_failed",
        DefectKind::HostException => "host_exception",
        DefectKind::Panic => "panic",
    }
}

fn observation_name(kind: &EventKind) -> String {
    match kind {
        EventKind::Effect(atom) => match atom {
            EffectAtom::ReadMemory => "effect_read_memory",
            EffectAtom::WriteMemory => "effect_write_memory",
            EffectAtom::Allocate => "effect_allocate",
            EffectAtom::Free => "effect_free",
            EffectAtom::HostCall => "effect_host_call",
            EffectAtom::Output => "effect_output",
            EffectAtom::Suspend => "effect_suspend",
        }
        .to_owned(),
        EventKind::WithRelease => "with_release".to_owned(),
        EventKind::Suspend => "suspend".to_owned(),
        EventKind::HostCall => "host_call".to_owned(),
    }
}

fn opt_bytes(text: Option<&str>) -> String {
    match text {
        None => "-".to_owned(),
        Some(text) => format!("hex:{}", hex(text.as_bytes())),
    }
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

fn trace_line(event: &TraceEvent) -> String {
    match event {
        TraceEvent::Observation {
            kind,
            order,
            detail,
        } => format!(
            "trace obs {} {} {}",
            observation_name(kind),
            order.0,
            opt_bytes(detail.as_deref())
        ),
        TraceEvent::Drop { value } => {
            format!("trace drop {}", u32::from(value.into_raw()))
        }
        TraceEvent::Defect { kind, order } => {
            format!("trace defect {} {}", defect_name(*kind), order.0)
        }
        TraceEvent::Fail { order } => format!("trace fail {}", order.0),
    }
}

fn outcome_line(outcome: &Outcome) -> String {
    match outcome {
        Outcome::Returned(value) => format!("outcome returned {}", serialize_eval_value(value)),
        Outcome::Defect {
            kind,
            order,
            message,
        } => format!(
            "outcome defect {} {} {}",
            defect_name(*kind),
            order.map_or_else(|| "-".to_owned(), |o| o.0.to_string()),
            opt_bytes(message.as_deref())
        ),
        Outcome::Failed { error, order } => {
            format!("outcome failed {} {}", order.0, serialize_eval_value(error))
        }
        Outcome::Unreachable => "outcome unreachable".to_owned(),
        Outcome::StepLimit => "outcome step_limit".to_owned(),
        Outcome::InvalidProgram(message) => {
            format!("outcome invalid hex:{}", hex(message.as_bytes()))
        }
    }
}

fn expected_output(result: &TracedEvalResult) -> String {
    let mut out = String::new();
    for event in &result.trace {
        out.push_str(&trace_line(event));
        out.push('\n');
    }
    out.push_str(&outcome_line(&result.result.outcome));
    out.push('\n');
    out
}

fn parse_serialized_value(text: &str) -> Result<(EvalValue, &str), String> {
    fn strip<'a>(text: &'a str, prefix: &str) -> Option<&'a str> {
        text.strip_prefix(prefix)
    }
    if let Some(rest) = strip(text, "i:") {
        let end = rest
            .find(|c: char| !(c.is_ascii_digit() || c == '-'))
            .unwrap_or(rest.len());
        let value = rest[..end]
            .parse::<i32>()
            .map_err(|e| format!("bad Int value: {e}"))?;
        return Ok((EvalValue::Int(value), &rest[end..]));
    }
    if let Some(rest) = strip(text, "b:") {
        if let Some(rest) = rest.strip_prefix('0') {
            return Ok((EvalValue::Bool(false), rest));
        }
        if let Some(rest) = rest.strip_prefix('1') {
            return Ok((EvalValue::Bool(true), rest));
        }
        return Err("bad Bool value".to_owned());
    }
    if let Some(rest) = strip(text, "f:0x") {
        if rest.len() < 16 {
            return Err("short Float value".to_owned());
        }
        let bits =
            u64::from_str_radix(&rest[..16], 16).map_err(|e| format!("bad Float bits: {e}"))?;
        return Ok((EvalValue::Float(f64::from_bits(bits)), &rest[16..]));
    }
    if let Some(rest) = strip(text, "s:") {
        let end = rest
            .find(|c: char| !c.is_ascii_hexdigit())
            .unwrap_or(rest.len());
        let bytes = decode_hex(&rest[..end])?;
        let value = String::from_utf8(bytes).map_err(|e| format!("bad String UTF-8: {e}"))?;
        return Ok((EvalValue::String(value), &rest[end..]));
    }
    if let Some(rest) = strip(text, "e:") {
        let end = rest
            .find(|c: char| !c.is_ascii_hexdigit())
            .unwrap_or(rest.len());
        let bytes = decode_hex(&rest[..end])?;
        let value = String::from_utf8(bytes).map_err(|e| format!("bad Error UTF-8: {e}"))?;
        return Ok((EvalValue::Error(value), &rest[end..]));
    }
    if let Some(rest) = strip(text, "r(") {
        let mut fields = Vec::new();
        let mut rest = rest;
        if let Some(next) = rest.strip_prefix(')') {
            return Ok((EvalValue::Record(fields), next));
        }
        loop {
            let (value, next) = parse_serialized_value(rest)?;
            fields.push(value);
            if let Some(next) = next.strip_prefix(',') {
                rest = next;
            } else if let Some(next) = next.strip_prefix(')') {
                return Ok((EvalValue::Record(fields), next));
            } else {
                return Err(format!("expected ',' or ')' in record, found {next:?}"));
            }
        }
    }
    if let Some(rest) = strip(text, "v") {
        let end = rest
            .find('(')
            .ok_or_else(|| "missing '(' in sum".to_owned())?;
        let variant = rest[..end]
            .parse::<usize>()
            .map_err(|e| format!("bad sum variant: {e}"))?;
        let mut rest = &rest[end + 1..];
        let mut fields = Vec::new();
        if let Some(next) = rest.strip_prefix(')') {
            return Ok((EvalValue::Sum { variant, fields }, next));
        }
        loop {
            let (value, next) = parse_serialized_value(rest)?;
            fields.push(value);
            if let Some(next) = next.strip_prefix(',') {
                rest = next;
            } else if let Some(next) = next.strip_prefix(')') {
                return Ok((EvalValue::Sum { variant, fields }, next));
            } else {
                return Err(format!("expected ',' or ')' in sum, found {next:?}"));
            }
        }
    }
    if let Some(rest) = strip(text, "a[") {
        let mut elements = Vec::new();
        let mut rest = rest;
        if let Some(next) = rest.strip_prefix(']') {
            return Ok((EvalValue::Array(elements), next));
        }
        loop {
            let (value, next) = parse_serialized_value(rest)?;
            elements.push(value);
            if let Some(next) = next.strip_prefix(',') {
                rest = next;
            } else if let Some(next) = next.strip_prefix(']') {
                return Ok((EvalValue::Array(elements), next));
            } else {
                return Err(format!("expected ',' or ']' in array, found {next:?}"));
            }
        }
    }
    Err(format!("unknown serialized value prefix in {text:?}"))
}

fn decode_hex(text: &str) -> Result<Vec<u8>, String> {
    if !text.len().is_multiple_of(2) {
        return Err(format!("odd hex length in {text:?}"));
    }
    let mut bytes = Vec::with_capacity(text.len() / 2);
    for i in (0..text.len()).step_by(2) {
        let byte =
            u8::from_str_radix(&text[i..i + 2], 16).map_err(|e| format!("bad hex byte: {e}"))?;
        bytes.push(byte);
    }
    Ok(bytes)
}

fn parse_returned_value(output: &str) -> EvalValue {
    let line = output
        .lines()
        .rev()
        .find(|line| line.starts_with("outcome returned "))
        .unwrap_or_else(|| panic!("no returned outcome in {output:?}"));
    let rest = &line["outcome returned ".len()..];
    let (value, tail) = parse_serialized_value(rest)
        .unwrap_or_else(|e| panic!("cannot parse returned value {rest:?}: {e}"));
    assert!(tail.is_empty(), "trailing value text {tail:?}");
    value
}

fn int_array(values: impl IntoIterator<Item = i32>) -> EvalValue {
    EvalValue::Array(values.into_iter().map(EvalValue::Int).collect())
}

fn run_old_native(relative: &str, args: &[&str]) -> Vec<String> {
    let path = repo_root().join(relative);
    let input = Input::resolve(&OsFs, &path).expect("benchmark input resolves");
    let (cc, flags) = cc_command();
    let flag_refs: Vec<&str> = flags.iter().map(String::as_str).collect();
    let mut backend = crate::c_common::with_cached_runtime(&cc, &flag_refs);
    let seq = RUN_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_dir = std::env::temp_dir().join(format!(
        "emela-ir-fact-low-old-{}-{seq}",
        std::process::id()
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

fn assert_low_matches_eval(
    function: &MaterializedFunction,
    args: &[EvalValue],
    limit: u64,
    label: &str,
) -> String {
    let expected = eval_traced_with_limit(&function.function, args, limit);
    let output = run_low_function(function, args, label);
    assert_eq!(
        output,
        expected_output(&expected),
        "{label}: emitted C output must equal the reference evaluator"
    );
    output
}

fn returned_float_bits(output: &str, what: &str) -> u64 {
    match parse_returned_value(output) {
        EvalValue::Float(value) => value.to_bits(),
        other => panic!("{what}: expected a Float result, got {other:?}"),
    }
}

const INITIAL_ENERGY_BITS: u64 = 0xbfc5a441459acfc8;
const ONE_SIMULATION_ENERGY_BITS: u64 = 0xbfc5a43f830e2430;
const TWO_SIMULATIONS_ENERGY_BITS: u64 = 0xbfc5a43dbe5b5e1a;

fn attract_wrapper(
    core: &emela_core::Module,
    attract: emela_core::FnId,
) -> (emela_core::Module, Function) {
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
    let function = lower_named(&core, "attract_wrapper");
    (core, function)
}

#[test]
fn nbody_low_ssa_c_matches_evaluator_and_native() {
    let core = benchmark_core("benchmark/problems/n-body/emela");
    let planets = plan_and_materialize(&core, "planets");
    let offset = plan_and_materialize(&core, "offset_momentum");
    let energy = plan_and_materialize(&core, "energy$outer");
    let attract = plan_and_materialize(&core, "attract");
    let positions = plan_and_materialize(&core, "positions");
    let velocities = plan_and_materialize(&core, "velocities");
    let simulate = plan_and_materialize(&core, "simulate");

    let planets_out = assert_low_matches_eval(&planets, &[], 1_000_000, "nbody_planets");
    let planets_bodies = parse_returned_value(&planets_out);
    let offset_out = assert_low_matches_eval(
        &offset,
        &[planets_bodies],
        1_000_000,
        "nbody_offset_momentum",
    );
    let bodies = parse_returned_value(&offset_out);
    let EvalValue::Array(body_elements) = &bodies else {
        panic!("offset_momentum returned non-array: {bodies:?}");
    };
    assert_eq!(body_elements.len(), 5);

    let n = 5i32;
    let energy_args = |bodies: &EvalValue| {
        [
            EvalValue::Int(n),
            bodies.clone(),
            EvalValue::Int(0),
            EvalValue::Float(0.0),
        ]
    };
    let initial_energy_out = assert_low_matches_eval(
        &energy,
        &energy_args(&bodies),
        5_000_000,
        "nbody_energy_initial",
    );
    assert_eq!(
        returned_float_bits(&initial_energy_out, "initial energy"),
        INITIAL_ENERGY_BITS
    );

    let old_zero = run_old_native("benchmark/problems/n-body/emela", &["0"]);
    let old_one = run_old_native("benchmark/problems/n-body/emela", &["1"]);
    let old_two = run_old_native("benchmark/problems/n-body/emela", &["2"]);
    let initial_value = match parse_returned_value(&initial_energy_out) {
        EvalValue::Float(value) => value,
        _ => unreachable!(),
    };
    let initial_rounded = (initial_value * 1_000_000_000.0).round() as i64;
    assert_eq!(old_zero.len(), 2);
    assert_eq!(old_zero[0], initial_rounded.to_string());
    assert_eq!(old_one[0], initial_rounded.to_string());
    assert_eq!(old_two[0], initial_rounded.to_string());

    for (iterations, expected_bits, old) in [
        (1i32, ONE_SIMULATION_ENERGY_BITS, &old_one),
        (2i32, TWO_SIMULATIONS_ENERGY_BITS, &old_two),
    ] {
        let sim_out = assert_low_matches_eval(
            &simulate,
            &[bodies.clone(), EvalValue::Int(iterations)],
            5_000_000,
            &format!("nbody_simulate_{iterations}"),
        );
        let simulated_bodies = parse_returned_value(&sim_out);
        let simulated_energy_out = assert_low_matches_eval(
            &energy,
            &energy_args(&simulated_bodies),
            5_000_000,
            &format!("nbody_energy_after_{iterations}"),
        );
        assert_eq!(
            returned_float_bits(
                &simulated_energy_out,
                &format!("energy after {iterations} steps")
            ),
            expected_bits
        );
        let EvalValue::Float(value) = parse_returned_value(&simulated_energy_out) else {
            unreachable!()
        };
        let rounded = (value * 1_000_000_000.0).round() as i64;
        assert_eq!(old[1], rounded.to_string());
    }

    let vel_out = assert_low_matches_eval(
        &velocities,
        &[bodies.clone(), EvalValue::Int(0), EvalValue::Float(0.01)],
        5_000_000,
        "nbody_velocities",
    );
    let vel_bodies = parse_returned_value(&vel_out);
    let pos_out = assert_low_matches_eval(
        &positions,
        &[vel_bodies, EvalValue::Int(0), EvalValue::Float(0.01)],
        5_000_000,
        "nbody_positions",
    );
    let pos_bodies = parse_returned_value(&pos_out);
    let pos_energy_out = assert_low_matches_eval(
        &energy,
        &energy_args(&pos_bodies),
        5_000_000,
        "nbody_energy_positions",
    );
    assert_eq!(
        returned_float_bits(&pos_energy_out, "velocities+positions energy"),
        ONE_SIMULATION_ENERGY_BITS
    );

    let attract_out = assert_low_matches_eval(
        &attract,
        &[
            bodies.clone(),
            body_elements[0].clone(),
            EvalValue::Int(0),
            EvalValue::Int(1),
            EvalValue::Float(0.01),
        ],
        5_000_000,
        "nbody_attract",
    );
    let updated = parse_returned_value(&attract_out);
    assert!(matches!(&updated, EvalValue::Array(values) if values.len() == 5));
    assert_ne!(updated, bodies);

    let (wrapper_core, wrapper) = attract_wrapper(&core, find_fn(&core, "attract"));
    let wrapper_materialized = {
        let id = find_fn(&wrapper_core, "attract_wrapper");
        let metadata = derive_core_function_metadata(&wrapper_core, id, &wrapper)
            .expect("wrapper metadata derives");
        let plan =
            plan_function(&wrapper, &metadata, &CostModel::default()).expect("wrapper plans");
        verify_plan_function(&plan).expect("wrapper plan verifies");
        let materialized = materialize_function(&plan).expect("wrapper materializes");
        verify_materialized_function(&materialized).expect("wrapper verifies");
        materialized
    };
    let wrapper_out = assert_low_matches_eval(
        &wrapper_materialized,
        &[
            bodies.clone(),
            body_elements[0].clone(),
            EvalValue::Int(0),
            EvalValue::Int(1),
            EvalValue::Float(0.01),
        ],
        5_000_000,
        "nbody_attract_wrapper",
    );
    let EvalValue::Record(fields) = parse_returned_value(&wrapper_out) else {
        panic!("attract wrapper did not return a record");
    };
    assert_eq!(fields.len(), 2);
    assert_eq!(fields[0], bodies, "attract must not mutate its input");
    assert_ne!(fields[1], bodies, "attract returns the updated bodies");
}

#[test]
fn fannkuch_low_ssa_c_matches_evaluator_and_native() {
    let core = benchmark_core("benchmark/problems/fannkuch-redux/emela");
    let materialized = plan_and_materialize(&core, "run");
    for n in [5usize, 7usize] {
        let args = [
            int_array(0..n as i32),
            int_array(std::iter::repeat_n(0, n)),
            EvalValue::Int(n as i32),
            EvalValue::Int(n as i32),
            EvalValue::Int(0),
            EvalValue::Int(0),
            EvalValue::Int(0),
        ];
        let expected = eval_traced_with_limit(&materialized.function, &args, 50_000_000);
        let output = run_low_function(&materialized, &args, &format!("fannkuch_run_n{n}"));
        assert_eq!(output, expected_output(&expected), "fannkuch n={n} output");
        let value = parse_returned_value(&output);
        assert_eq!(
            value,
            EvalValue::Record(vec![
                EvalValue::Int(if n == 5 { 11 } else { 228 }),
                EvalValue::Int(if n == 5 { 7 } else { 16 }),
            ])
        );
        let old = run_old_native("benchmark/problems/fannkuch-redux/emela", &[&n.to_string()]);
        assert_eq!(old.len(), 2);
        assert_eq!(old[0], if n == 5 { "11" } else { "228" });
        assert_eq!(old[1], if n == 5 { "7" } else { "16" });
    }
    let _ = emit_low_module(&single_module(&materialized)).expect("module emits");
}

// ---- Synthetic Low SSA fixtures ----

fn base_facts(ty: Type, repr: Repr) -> Facts {
    let mut facts = Facts::new(ty, repr);
    facts.effects = Some(Row::pure());
    facts.defects = Some(Row::pure());
    facts
}

fn int_facts() -> Facts {
    base_facts(Type::Int, Repr::Scalar(Scalar::I32))
}

fn bool_facts() -> Facts {
    base_facts(Type::Bool, Repr::Scalar(Scalar::I32))
}

fn float_facts() -> Facts {
    base_facts(Type::Float, Repr::Scalar(Scalar::F64))
}

fn string_facts() -> Facts {
    base_facts(Type::String, Repr::Ref)
}

fn array_facts(
    elem: Type,
    ownership: Option<Ownership>,
    layout: ArrayElementLayout,
    sizes: Vec<SizeFact>,
) -> Facts {
    let mut facts = base_facts(Type::Array(Box::new(elem)), Repr::Ref);
    facts.ownership = ownership;
    facts.element_layout = Some(layout);
    facts.sizes = sizes;
    facts
}

fn result_facts(
    op: &InstOp,
    ty: Type,
    repr: Repr,
    ownership: Option<Ownership>,
    layout: Option<ArrayElementLayout>,
    sizes: Vec<SizeFact>,
) -> Facts {
    let mut facts = base_facts(ty, repr);
    facts.ownership = ownership;
    facts.element_layout = layout;
    facts.sizes = sizes;
    if let Some(cid) = emela_ir::contract_for_op(op) {
        let spec = emela_ir::contract(cid);
        facts.effects = Some(Row::effects(spec.effects.iter().copied()));
        facts.defects = Some(Row::pure());
    }
    facts
}

struct B {
    f: Function,
    next_token: u32,
    next_name: usize,
}

impl B {
    fn new(name: &str, ret_ty: Type) -> Self {
        B {
            f: Function::new(SmolStr::from(name), ret_ty),
            next_token: 0,
            next_name: 0,
        }
    }

    fn fresh(&mut self, base: &str) -> SmolStr {
        self.next_name += 1;
        SmolStr::from(format!("{base}{}", self.next_name))
    }

    fn param(&mut self, base: &str, mut facts: Facts) -> ValueId {
        facts.provenance = Provenance::Parameter;
        let name = self.fresh(base);
        let value = self.f.alloc_value(name, facts);
        self.f.params.push(value);
        value
    }

    fn block_param(&mut self, block: BlockId, base: &str, mut facts: Facts) -> ValueId {
        facts.provenance = Provenance::Parameter;
        let name = self.fresh(base);
        let value = self.f.alloc_value(name, facts);
        self.f.blocks[block].params.push(value);
        value
    }

    fn alloc(&mut self, base: &str, facts: Facts) -> ValueId {
        let name = self.fresh(base);
        self.f.alloc_value(name, facts)
    }

    fn block(&mut self, base: &str) -> BlockId {
        let name = self.fresh(base);
        self.f.blocks.alloc(Block::new(name))
    }

    fn token(&mut self) -> OrderToken {
        let token = OrderToken(self.next_token);
        self.next_token += 1;
        token
    }

    fn emit(&mut self, block: BlockId, result: Option<ValueId>, op: InstOp) {
        self.f.blocks[block]
            .insts
            .push(Instruction::new(result, op));
    }

    fn term(&mut self, block: BlockId, term: Terminator) {
        self.f.blocks[block].term = Some(term);
    }

    fn br(&mut self, block: BlockId, target: BlockId, args: Vec<ValueId>) {
        self.term(block, Terminator::Br(Branch::new(target, args)));
    }

    fn c_int(&mut self, block: BlockId, value: i32) -> ValueId {
        let result = self.alloc("int", int_facts());
        self.emit(block, Some(result), InstOp::Const(Const::Int(value as i64)));
        result
    }

    fn c_bool(&mut self, block: BlockId, value: bool) -> ValueId {
        let result = self.alloc("bool", bool_facts());
        self.emit(block, Some(result), InstOp::Const(Const::Bool(value)));
        result
    }

    fn bin(&mut self, block: BlockId, op: BinaryOp, lhs: ValueId, rhs: ValueId) -> ValueId {
        let ty = match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Rem => Type::Int,
            _ => Type::Bool,
        };
        let repr = Repr::Scalar(Scalar::I32);
        let op_value = InstOp::Binary { op, lhs, rhs };
        let facts = result_facts(&op_value, ty, repr, None, None, Vec::new());
        let result = self.alloc("bin", facts);
        self.emit(block, Some(result), op_value);
        result
    }

    fn float_bin(&mut self, block: BlockId, op: FloatOp, lhs: ValueId, rhs: ValueId) -> ValueId {
        let ty = if op.is_comparison() {
            Type::Bool
        } else {
            Type::Float
        };
        let repr = if op.is_comparison() {
            Repr::Scalar(Scalar::I32)
        } else {
            Repr::Scalar(Scalar::F64)
        };
        let op_value = InstOp::FloatBinary { op, lhs, rhs };
        let facts = result_facts(&op_value, ty, repr, None, None, Vec::new());
        let result = self.alloc("float_bin", facts);
        self.emit(block, Some(result), op_value);
        result
    }

    fn float_neg(&mut self, block: BlockId, value: ValueId) -> ValueId {
        let op = InstOp::FloatNeg { value };
        let facts = result_facts(
            &op,
            Type::Float,
            Repr::Scalar(Scalar::F64),
            None,
            None,
            Vec::new(),
        );
        let result = self.alloc("float_neg", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn sqrt(&mut self, block: BlockId, value: ValueId) -> ValueId {
        let op = InstOp::Sqrt { value };
        let facts = result_facts(
            &op,
            Type::Float,
            Repr::Scalar(Scalar::F64),
            None,
            None,
            Vec::new(),
        );
        let result = self.alloc("sqrt", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn array_len(&mut self, block: BlockId, array: ValueId) -> ValueId {
        let op = InstOp::ArrayLen { array };
        let facts = result_facts(
            &op,
            Type::Int,
            Repr::Scalar(Scalar::I32),
            None,
            None,
            Vec::new(),
        );
        let result = self.alloc("len", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn array_repeat(
        &mut self,
        block: BlockId,
        value: ValueId,
        len: ValueId,
        elem_ty: Type,
        layout: ArrayElementLayout,
    ) -> ValueId {
        let op = InstOp::ArrayRepeat { value, len };
        let sizes = vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Int(len),
        }];
        let facts = result_facts(
            &op,
            Type::Array(Box::new(elem_ty)),
            Repr::Ref,
            Some(Ownership::Unique),
            Some(layout),
            sizes,
        );
        let result = self.alloc("array_repeat", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn array_from_list(
        &mut self,
        block: BlockId,
        elems: Vec<ValueId>,
        elem_ty: Type,
        layout: ArrayElementLayout,
    ) -> ValueId {
        let op = InstOp::ArrayFromList {
            elems: elems.clone(),
        };
        let sizes = vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(elems.len() as u64),
        }];
        let facts = result_facts(
            &op,
            Type::Array(Box::new(elem_ty)),
            Repr::Ref,
            Some(Ownership::Unique),
            Some(layout),
            sizes,
        );
        let result = self.alloc("array_from_list", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn share(&mut self, block: BlockId, value: ValueId, layout: ArrayElementLayout) -> ValueId {
        let op = InstOp::Share { value };
        let ty = self.f.values[value].facts.ty.clone();
        let sizes = self.f.values[value].facts.sizes.clone();
        let facts = result_facts(
            &op,
            ty,
            Repr::Ref,
            Some(Ownership::Shared),
            Some(layout),
            sizes,
        );
        let result = self.alloc("share", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn ret(&mut self, block: BlockId, value: ValueId) {
        self.term(block, Terminator::Return { value });
    }
}

fn plan_with_derived(function: &Function) -> emela_ir::plan::PlanFunction {
    verify(function).unwrap_or_else(|errors| {
        panic!(
            "source {} failed verification: {:?}",
            function.name,
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    let metadata = derive_function_metadata(function);
    let plan = plan_function(function, &metadata, &CostModel::default()).expect("plan succeeds");
    verify_plan_function(&plan).unwrap_or_else(|errors| {
        panic!(
            "plan {} failed verification: {:?}",
            plan.name,
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    plan
}

fn plan_and_materialize_function(function: &Function) -> MaterializedFunction {
    let plan = plan_with_derived(function);
    let materialized = materialize_function(&plan).expect("materialises");
    verify_materialized_function(&materialized).expect("materialised function verifies");
    materialized
}

fn manual_materialized(function: Function) -> MaterializedFunction {
    verify(&function).unwrap_or_else(|errors| {
        panic!(
            "manual function {} failed verification: {:?}",
            function.name,
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    let materialized = MaterializedFunction {
        function,
        conversions: Vec::new(),
        value_map: Default::default(),
        plan_counts: Default::default(),
    };
    verify_materialized_function(&materialized).expect("manual materialised function verifies");
    materialized
}

#[test]
fn strict_float_low_ssa_c_preserves_bits() {
    const FLOAT_FIELDS: usize = 7;
    let record_ty = Type::Record(
        std::iter::repeat_n(Type::Float, FLOAT_FIELDS)
            .chain(std::iter::repeat_n(Type::Bool, 6))
            .collect(),
    );
    let mut b = B::new("float_checks", record_ty.clone());
    let a = b.param("a", float_facts());
    let bv = b.param("b", float_facts());
    let c = b.param("c", float_facts());
    let entry = b.f.entry;
    let add = b.float_bin(entry, FloatOp::Add, a, bv);
    let sub = b.float_bin(entry, FloatOp::Sub, a, bv);
    let mul = b.float_bin(entry, FloatOp::Mul, a, bv);
    let div = b.float_bin(entry, FloatOp::Div, a, bv);
    let prod = b.float_bin(entry, FloatOp::Mul, a, bv);
    let fused = b.float_bin(entry, FloatOp::Add, prod, c);
    let neg = b.float_neg(entry, a);
    let root = b.sqrt(entry, a);
    let eq = b.float_bin(entry, FloatOp::Eq, a, bv);
    let ne = b.float_bin(entry, FloatOp::Ne, a, bv);
    let lt = b.float_bin(entry, FloatOp::Lt, a, bv);
    let le = b.float_bin(entry, FloatOp::Le, a, bv);
    let gt = b.float_bin(entry, FloatOp::Gt, a, bv);
    let ge = b.float_bin(entry, FloatOp::Ge, a, bv);
    let record = b.alloc("record", base_facts(record_ty, Repr::InlineAggregate));
    b.emit(
        entry,
        Some(record),
        InstOp::RecordNew {
            fields: vec![add, sub, mul, div, fused, neg, root, eq, ne, lt, le, gt, ge],
        },
    );
    b.ret(entry, record);
    let materialized = plan_and_materialize_function(&b.f);

    let epsilon = 2f64.powi(-27);
    let cases = [
        [
            EvalValue::Float(1.0 + epsilon),
            EvalValue::Float(1.0 + epsilon),
            EvalValue::Float(-1.0),
        ],
        [
            EvalValue::Float(0.0),
            EvalValue::Float(-0.0),
            EvalValue::Float(1.0),
        ],
        [
            EvalValue::Float(f64::from_bits(0x7ff8_0000_0000_1234)),
            EvalValue::Float(1.0),
            EvalValue::Float(f64::NEG_INFINITY),
        ],
        [
            EvalValue::Float(-1.0),
            EvalValue::Float(f64::INFINITY),
            EvalValue::Float(0.5),
        ],
        [
            EvalValue::Float(f64::from_bits(1)),
            EvalValue::Float(f64::from_bits(0x000f_ffff_ffff_ffff)),
            EvalValue::Float(-0.0),
        ],
    ];
    for (index, case) in cases.iter().enumerate() {
        assert_low_matches_eval(&materialized, case, 1000, &format!("float_checks_{index}"));
    }
}

#[test]
fn conversions_low_ssa_c_matches_evaluator() {
    // Scalar Box then Unbox roundtrip.
    let mut b = B::new("box_roundtrip", Type::Int);
    let x = b.param("x", int_facts());
    let entry = b.f.entry;
    let mut boxed_facts = base_facts(Type::Int, Repr::Box);
    boxed_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("test-box"),
        sources: vec![x],
    };
    let boxed = b.alloc("boxed", boxed_facts);
    b.emit(
        entry,
        Some(boxed),
        InstOp::ReprConvert {
            value: x,
            to: Repr::Box,
            kind: ConversionKind::Box,
        },
    );
    let mut unboxed_facts = base_facts(Type::Int, Repr::Scalar(Scalar::I32));
    unboxed_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("test-unbox"),
        sources: vec![boxed],
    };
    let unboxed = b.alloc("unboxed", unboxed_facts);
    b.emit(
        entry,
        Some(unboxed),
        InstOp::ReprConvert {
            value: boxed,
            to: Repr::Scalar(Scalar::I32),
            kind: ConversionKind::Unbox,
        },
    );
    b.ret(entry, unboxed);
    let materialized = manual_materialized(b.f);
    assert_low_matches_eval(&materialized, &[EvalValue::Int(42)], 1000, "box_roundtrip");

    // Record ToRef then Inline roundtrip, reading a field after the conversions.
    let record_ty = Type::Record(vec![Type::Int, Type::Int]);
    let mut b = B::new("record_ref_roundtrip", Type::Int);
    let entry = b.f.entry;
    let two = b.c_int(entry, 2);
    let three = b.c_int(entry, 3);
    let record = b.alloc(
        "record",
        base_facts(record_ty.clone(), Repr::InlineAggregate),
    );
    b.emit(
        entry,
        Some(record),
        InstOp::RecordNew {
            fields: vec![two, three],
        },
    );
    let mut ref_facts = base_facts(record_ty.clone(), Repr::Ref);
    ref_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("test-toref"),
        sources: vec![record],
    };
    let reference = b.alloc("reference", ref_facts);
    b.emit(
        entry,
        Some(reference),
        InstOp::ReprConvert {
            value: record,
            to: Repr::Ref,
            kind: ConversionKind::ToRef,
        },
    );
    let mut inline_facts = base_facts(record_ty.clone(), Repr::InlineAggregate);
    inline_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("test-inline"),
        sources: vec![reference],
    };
    let inline = b.alloc("inline", inline_facts);
    b.emit(
        entry,
        Some(inline),
        InstOp::ReprConvert {
            value: reference,
            to: Repr::InlineAggregate,
            kind: ConversionKind::Inline,
        },
    );
    let get_op = InstOp::RecordGet {
        base: inline,
        index: 1,
    };
    let get_facts = result_facts(
        &get_op,
        Type::Int,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let get = b.alloc("get", get_facts);
    b.emit(entry, Some(get), get_op);
    b.ret(entry, get);
    let materialized = manual_materialized(b.f);
    let output = assert_low_matches_eval(&materialized, &[], 1000, "record_ref_roundtrip");
    assert_eq!(parse_returned_value(&output), EvalValue::Int(3));
}

#[test]
fn region_alias_share_cow_low_ssa_c_matches_evaluator() {
    let layout = ArrayElementLayout::Word;

    // Region + non-observable Share materialises as Alias with a Region conversion and reset.
    let mut b = B::new("region_alias_plan", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let array = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let shared = b.share(entry, array, layout.clone());
    let len_a = b.array_len(entry, array);
    let len_b = b.array_len(entry, shared);
    let out = b.bin(entry, BinaryOp::Add, len_a, len_b);
    b.ret(entry, out);
    let plan = plan_with_derived(&b.f);
    let materialized = materialize_function(&plan).expect("region alias plan materialises");
    verify_materialized_function(&materialized).expect("region alias materialised verifies");
    assert!(
        materialized.function.blocks.iter().any(|(_, block)| {
            block
                .insts
                .iter()
                .any(|inst| matches!(inst.op, InstOp::Alias { .. }))
        }),
        "non-observable Share must materialise as an explicit Alias"
    );
    assert!(materialized.function.blocks.iter().any(|(_, block)| {
        block.insts.iter().any(|inst| {
            matches!(
                inst.op,
                InstOp::ReprConvert {
                    kind: ConversionKind::ToRegion,
                    ..
                }
            )
        })
    }));
    let module = single_module(&materialized);
    let c_module = emit_low_module(&module).expect("emit region alias module");
    assert_eq!(c_module.stats.functions[0].region_resets, 1);
    assert!(c_module.source.contains("emela_low_region_reset"));
    let output = assert_low_matches_eval(&materialized, &[], 1000, "region_alias_plan");
    assert_eq!(
        output,
        expected_output(&interpret_plan(&plan, &[]).result),
        "emitted C must also match interpret_plan"
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(2));

    // Explicit Share + OwnershipUnique + Drop keeps balanced reference operations.
    let bool2 = Type::Record(vec![Type::Bool, Type::Bool]);
    let mut b = B::new("share_drop_probe", bool2.clone());
    let array = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let shared = b.share(entry, array, layout.clone());
    let probe_op = InstOp::OwnershipUnique { value: array };
    let probe_facts = result_facts(
        &probe_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let before = b.alloc("before", probe_facts.clone());
    b.emit(entry, Some(before), probe_op.clone());
    b.emit(entry, None, InstOp::Drop { value: shared });
    let after = b.alloc("after", probe_facts);
    b.emit(entry, Some(after), probe_op);
    let record = b.alloc("record", base_facts(bool2, Repr::InlineAggregate));
    b.emit(
        entry,
        Some(record),
        InstOp::RecordNew {
            fields: vec![before, after],
        },
    );
    b.ret(entry, record);
    let materialized = plan_and_materialize_function(&b.f);
    assert!(materialized.function.blocks.iter().any(|(_, block)| {
        block
            .insts
            .iter()
            .any(|inst| matches!(inst.op, InstOp::Share { .. }))
    }));
    assert!(materialized.function.blocks.iter().any(|(_, block)| {
        block
            .insts
            .iter()
            .any(|inst| matches!(inst.op, InstOp::Drop { .. }))
    }));
    let module = single_module(&materialized);
    let c_module = emit_low_module(&module).expect("emit share/drop module");
    assert_eq!(c_module.stats.functions[0].array_shares, 1);
    assert_eq!(c_module.stats.functions[0].array_drops, 1);
    let output = assert_low_matches_eval(
        &materialized,
        &[int_array([1, 2, 3])],
        1000,
        "share_drop_probe",
    );
    assert_eq!(
        parse_returned_value(&output),
        EvalValue::Record(vec![EvalValue::Bool(false), EvalValue::Bool(true)])
    );

    // Explicit COW copy: the source array is unchanged and the returned copy has the write.
    let pair_ty = Type::Record(vec![
        Type::Array(Box::new(Type::Int)),
        Type::Array(Box::new(Type::Int)),
    ]);
    let mut b = B::new("cow_preserves_input", pair_ty.clone());
    let array = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let len = b.array_len(entry, array);
    let bounds = b.bin(entry, BinaryOp::Lt, zero, len);
    let pass = b.block("pass");
    let defect = b.block("defect");
    let order = b.token();
    b.term(
        defect,
        Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order,
            message: DefectMessage::Static(SmolStr::from("oob")),
        }),
    );
    b.term(
        entry,
        Terminator::Guard {
            cond: bounds,
            pass: Some(Branch::new(pass, Vec::new())),
            fail: Some(Branch::new(defect, Vec::new())),
        },
    );
    let nine = b.c_int(pass, 9);
    let copy_op = InstOp::ArraySetCopy {
        array,
        index: zero,
        value: nine,
        bounds_guard: bounds,
    };
    let mut copy_facts = result_facts(
        &copy_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    copy_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
        EffectAtom::Allocate,
    ]));
    copy_facts.defects = Some(Row::pure());
    let copied = b.alloc("copied", copy_facts);
    b.emit(pass, Some(copied), copy_op);
    let record = b.alloc("record", base_facts(pair_ty, Repr::InlineAggregate));
    b.emit(
        pass,
        Some(record),
        InstOp::RecordNew {
            fields: vec![array, copied],
        },
    );
    b.ret(pass, record);
    let materialized = plan_and_materialize_function(&b.f);
    let output = assert_low_matches_eval(
        &materialized,
        &[int_array([1, 2, 3])],
        1000,
        "cow_preserves_input",
    );
    let EvalValue::Record(fields) = parse_returned_value(&output) else {
        panic!("cow_preserves_input did not return a record");
    };
    assert_eq!(
        fields[0],
        EvalValue::Array(vec![
            EvalValue::Int(1),
            EvalValue::Int(2),
            EvalValue::Int(3)
        ])
    );
    assert_eq!(
        fields[1],
        EvalValue::Array(vec![
            EvalValue::Int(9),
            EvalValue::Int(2),
            EvalValue::Int(3)
        ])
    );
}

fn nested_record_with_array(values: &[i32], tag: i32) -> EvalValue {
    EvalValue::Record(vec![
        EvalValue::Array(values.iter().copied().map(EvalValue::Int).collect()),
        EvalValue::Int(tag),
    ])
}

fn nested_aggregate_fixture(layout: ArrayElementLayout, elem_repr: Repr) -> MaterializedFunction {
    let inner_ty = Type::Array(Box::new(Type::Int));
    let elem_ty = Type::Record(vec![inner_ty.clone(), Type::Int]);
    let outer_ty = Type::Array(Box::new(elem_ty.clone()));
    let result_ty = Type::Record(vec![
        Type::Bool,
        Type::Bool,
        Type::Bool,
        Type::Bool,
        outer_ty.clone(),
        outer_ty.clone(),
    ]);
    let mut b = B::new("nested_aggregate", result_ty.clone());
    let extract_outer = b.param(
        "extract_outer",
        array_facts(
            elem_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(1),
            }],
        ),
    );
    let cow_outer = b.param(
        "cow_outer",
        array_facts(
            elem_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(2),
            }],
        ),
    );
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
    let one = b.c_int(entry, 1);
    b.f.values[one].facts.range = Some(IntRange { lo: 1, hi: 1 });

    let extract_view_op = InstOp::ArrayGetProven {
        array: extract_outer,
        index: zero,
    };
    let extract_view_facts = result_facts(
        &extract_view_op,
        elem_ty.clone(),
        elem_repr,
        Some(Ownership::Borrowed),
        None,
        Vec::new(),
    );
    let extract_view = b.alloc("extract_view", extract_view_facts);
    b.emit(entry, Some(extract_view), extract_view_op);
    let extract_field_op = InstOp::RecordGet {
        base: extract_view,
        index: 0,
    };
    let extract_field_facts = result_facts(
        &extract_field_op,
        inner_ty.clone(),
        Repr::Ref,
        Some(Ownership::Borrowed),
        Some(ArrayElementLayout::Word),
        Vec::new(),
    );
    let extract_field = b.alloc("extract_field", extract_field_facts);
    b.emit(entry, Some(extract_field), extract_field_op);

    let before_extract_op = InstOp::OwnershipUnique {
        value: extract_field,
    };
    let before_extract_facts = result_facts(
        &before_extract_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let before_extract = b.alloc("before_extract", before_extract_facts);
    b.emit(entry, Some(before_extract), before_extract_op);

    let extract_owning_op = InstOp::ArrayGetProven {
        array: extract_outer,
        index: zero,
    };
    let extract_owning_facts = result_facts(
        &extract_owning_op,
        elem_ty.clone(),
        elem_repr,
        Some(Ownership::Shared),
        None,
        Vec::new(),
    );
    let extract_owning = b.alloc("extract_owning", extract_owning_facts);
    b.emit(entry, Some(extract_owning), extract_owning_op);

    let after_extract_op = InstOp::OwnershipUnique {
        value: extract_field,
    };
    let after_extract_facts = result_facts(
        &after_extract_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let after_extract = b.alloc("after_extract", after_extract_facts);
    b.emit(entry, Some(after_extract), after_extract_op);

    let cow_view_op = InstOp::ArrayGetProven {
        array: cow_outer,
        index: zero,
    };
    let cow_view_facts = result_facts(
        &cow_view_op,
        elem_ty.clone(),
        elem_repr,
        Some(Ownership::Borrowed),
        None,
        Vec::new(),
    );
    let cow_view = b.alloc("cow_view", cow_view_facts);
    b.emit(entry, Some(cow_view), cow_view_op);
    let cow_field_op = InstOp::RecordGet {
        base: cow_view,
        index: 0,
    };
    let cow_field_facts = result_facts(
        &cow_field_op,
        inner_ty.clone(),
        Repr::Ref,
        Some(Ownership::Borrowed),
        Some(ArrayElementLayout::Word),
        Vec::new(),
    );
    let cow_field = b.alloc("cow_field", cow_field_facts);
    b.emit(entry, Some(cow_field), cow_field_op);

    let before_cow_op = InstOp::OwnershipUnique { value: cow_field };
    let before_cow_facts = result_facts(
        &before_cow_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let before_cow = b.alloc("before_cow", before_cow_facts);
    b.emit(entry, Some(before_cow), before_cow_op);

    let ninety_nine = b.c_int(entry, 99);
    let new_inner = b.array_from_list(
        entry,
        vec![ninety_nine],
        Type::Int,
        ArrayElementLayout::Word,
    );
    let seven = b.c_int(entry, 7);
    let new_record = b.alloc("new_record", base_facts(elem_ty.clone(), elem_repr));
    b.emit(
        entry,
        Some(new_record),
        InstOp::RecordNew {
            fields: vec![new_inner, seven],
        },
    );

    let cond = b.c_bool(entry, true);
    let cow_block = b.block("cow");
    let defect_block = b.block("defect");
    let order = b.token();
    b.term(
        defect_block,
        Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order,
            message: DefectMessage::Static(SmolStr::from("oob")),
        }),
    );
    b.term(
        entry,
        Terminator::Guard {
            cond,
            pass: Some(Branch::new(cow_block, Vec::new())),
            fail: Some(Branch::new(defect_block, Vec::new())),
        },
    );

    let copy_op = InstOp::ArraySetCopy {
        array: cow_outer,
        index: one,
        value: new_record,
        bounds_guard: cond,
    };
    let copy_facts = result_facts(
        &copy_op,
        outer_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(2),
        }],
    );
    let copy = b.alloc("copy", copy_facts);
    b.emit(cow_block, Some(copy), copy_op);

    let after_cow_op = InstOp::OwnershipUnique { value: cow_field };
    let after_cow_facts = result_facts(
        &after_cow_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let after_cow = b.alloc("after_cow", after_cow_facts);
    b.emit(cow_block, Some(after_cow), after_cow_op);

    let result = b.alloc("result", base_facts(result_ty, Repr::InlineAggregate));
    b.emit(
        cow_block,
        Some(result),
        InstOp::RecordNew {
            fields: vec![
                before_extract,
                after_extract,
                before_cow,
                after_cow,
                cow_outer,
                copy,
            ],
        },
    );
    b.ret(cow_block, result);
    manual_materialized(b.f)
}

#[test]
fn nested_aggregate_owner_counts_low_ssa_c_matches_evaluator() {
    for (layout, elem_repr, label) in [
        (
            ArrayElementLayout::InlineAggregate {
                fields: vec![Repr::Ref, Repr::Scalar(Scalar::I32)],
            },
            Repr::InlineAggregate,
            "nested_inline_aggregate",
        ),
        (ArrayElementLayout::Word, Repr::Ref, "nested_word_boxed"),
    ] {
        let materialized = nested_aggregate_fixture(layout, elem_repr);
        let args = [
            EvalValue::Array(vec![nested_record_with_array(&[1, 2], 3)]),
            EvalValue::Array(vec![
                nested_record_with_array(&[1, 2], 3),
                nested_record_with_array(&[4, 5], 6),
            ]),
        ];
        let output = assert_low_matches_eval(&materialized, &args, 100_000, label);
        let EvalValue::Record(fields) = parse_returned_value(&output) else {
            panic!("{label}: expected a record result");
        };
        assert_eq!(
            fields[0..4],
            [
                EvalValue::Bool(true),
                EvalValue::Bool(false),
                EvalValue::Bool(true),
                EvalValue::Bool(false),
            ],
            "{label}: nested owner-count probes"
        );
        assert_eq!(fields[4], args[1], "{label}: source array is unchanged");
        assert_eq!(
            fields[5],
            EvalValue::Array(vec![
                nested_record_with_array(&[1, 2], 3),
                nested_record_with_array(&[99], 7),
            ]),
            "{label}: COW result shares the unchanged nested element and replaces the copied one"
        );
    }
}

#[test]
fn region_reset_extraction_low_ssa_c_matches_evaluator() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_extract_escape", Type::Array(Box::new(Type::Int)));
    let region = b.f.add_region(SmolStr::from("frame"), RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let inner = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let outer = b.array_from_list(
        entry,
        vec![inner],
        Type::Array(Box::new(Type::Int)),
        layout.clone(),
    );
    b.f.values[outer].facts.repr = Repr::Region;
    b.f.values[outer].facts.region = Some(region);
    let index = b.c_int(entry, 0);
    b.f.values[index].facts.range = Some(IntRange { lo: 0, hi: 0 });
    let get_op = InstOp::ArrayGetProven {
        array: outer,
        index,
    };
    let mut get_facts = result_facts(
        &get_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Shared),
        Some(layout),
        Vec::new(),
    );
    get_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    get_facts.defects = Some(Row::pure());
    let get = b.alloc("get", get_facts);
    b.emit(entry, Some(get), get_op);
    b.emit(entry, None, InstOp::RegionReset { region });
    b.ret(entry, get);
    let materialized = manual_materialized(b.f);
    let module = single_module(&materialized);
    let c_module = emit_low_module(&module).expect("emit region reset module");
    assert_eq!(c_module.stats.functions[0].region_resets, 1);
    let output = assert_low_matches_eval(&materialized, &[], 1000, "region_extract_escape");
    assert_eq!(
        parse_returned_value(&output),
        EvalValue::Array(vec![EvalValue::Int(0)])
    );
}

fn array_branch_param(
    b: &mut B,
    block: BlockId,
    base: &str,
    ty: &Type,
    ownership: Ownership,
) -> ValueId {
    let mut facts = Facts::new(ty.clone(), Repr::Ref);
    facts.ownership = Some(ownership);
    b.block_param(block, base, facts)
}

/// Builds an entry block with an inner array stored inside `outer`, then branches to `body`
/// with two parameter aliases of the inner array. The returned `(inner, outer)` values are
/// available in `body`; dropping `inner` and the two parameter aliases frees the inner array
/// while `outer` still holds its pointer, exercising recursive export liveness.
fn emit_freed_nested_outer(
    b: &mut B,
    layout: &ArrayElementLayout,
    record_layer: Option<Repr>,
    body: BlockId,
) -> (ValueId, ValueId) {
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let inner_ty = Type::Array(Box::new(Type::Int));
    let inner = b.array_repeat(entry, zero, one, Type::Int, ArrayElementLayout::Word);
    let (inner_value, outer) = match record_layer {
        None => {
            let outer = b.array_from_list(entry, vec![inner], inner_ty.clone(), layout.clone());
            (inner, outer)
        }
        Some(elem_repr) => {
            let record_ty = Type::Record(vec![inner_ty.clone()]);
            let record = b.alloc("record", base_facts(record_ty.clone(), elem_repr));
            b.emit(
                entry,
                Some(record),
                InstOp::RecordNew {
                    fields: vec![inner],
                },
            );
            let outer = b.array_from_list(entry, vec![record], record_ty, layout.clone());
            (inner, outer)
        }
    };
    let p1 = array_branch_param(b, body, "p1", &inner_ty, Ownership::Unique);
    if record_layer.is_some() {
        let p2 = array_branch_param(b, body, "p2", &inner_ty, Ownership::Unique);
        b.br(entry, body, vec![inner_value, inner_value]);
        b.emit(body, None, InstOp::Drop { value: inner_value });
        b.emit(body, None, InstOp::Drop { value: p1 });
        b.emit(body, None, InstOp::Drop { value: p2 });
    } else {
        b.br(entry, body, vec![inner_value]);
        b.emit(body, None, InstOp::Drop { value: inner_value });
        b.emit(body, None, InstOp::Drop { value: p1 });
    }
    (inner_value, outer)
}

#[test]
fn export_liveness_recurses_into_nested_arrays_low_ssa_c_matches_evaluator() {
    // Direct Array[Array[Int]] return with a freed element.
    for (layout, record_repr, label) in [
        (ArrayElementLayout::Word, None, "nested_direct_return"),
        (
            ArrayElementLayout::InlineAggregate {
                fields: vec![Repr::Ref],
            },
            Some(Repr::InlineAggregate),
            "nested_inline_return_liveness",
        ),
        (
            ArrayElementLayout::Word,
            Some(Repr::Ref),
            "nested_boxed_return_liveness",
        ),
    ] {
        let outer_ty = match record_repr {
            None => Type::Array(Box::new(Type::Array(Box::new(Type::Int)))),
            Some(_) => Type::Array(Box::new(Type::Record(vec![Type::Array(Box::new(
                Type::Int,
            ))]))),
        };
        let mut b = B::new(label, outer_ty);
        let body = b.block("body");
        let (_inner, outer) = emit_freed_nested_outer(&mut b, &layout, record_repr, body);
        b.ret(body, outer);
        let materialized = manual_materialized(b.f);
        let output = assert_low_matches_eval(&materialized, &[], 10_000, label);
        assert!(
            output.contains("outcome defect ownership_violation - -\n"),
            "{label}: recursive export liveness must detect the freed nested array: {output}"
        );
    }

    // DirectCall argument liveness uses the same recursive export check and must not enter the
    // callee when a nested element is freed.
    for (layout, record_repr, label) in [
        (
            ArrayElementLayout::Word,
            None,
            "nested_direct_call_liveness",
        ),
        (
            ArrayElementLayout::InlineAggregate {
                fields: vec![Repr::Ref],
            },
            Some(Repr::InlineAggregate),
            "nested_inline_direct_call_liveness",
        ),
        (
            ArrayElementLayout::Word,
            Some(Repr::Ref),
            "nested_boxed_direct_call_liveness",
        ),
    ] {
        let (outer_ty, elem_ty) = match record_repr {
            None => (
                Type::Array(Box::new(Type::Array(Box::new(Type::Int)))),
                Type::Array(Box::new(Type::Int)),
            ),
            Some(_) => {
                let elem = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
                (Type::Array(Box::new(elem.clone())), elem)
            }
        };
        let callee_name = format!("callee_observe_{label}");
        let mut callee = B::new(&callee_name, Type::Int);
        let callee_param = callee.param(
            "a",
            array_facts(elem_ty, Some(Ownership::Shared), layout.clone(), Vec::new()),
        );
        let callee_entry = callee.f.entry;
        callee.emit(
            callee_entry,
            None,
            InstOp::Observe(Event {
                kind: EventKind::Effect(EffectAtom::Output),
                order: OrderToken(0),
                detail: None,
            }),
        );
        let _ = callee_param;
        let zero = callee.c_int(callee_entry, 0);
        callee.ret(callee_entry, zero);
        let callee_m = manual_materialized(callee.f);

        let mut caller = B::new(&format!("caller_{label}"), Type::Int);
        let body = caller.block("body");
        let (_inner, outer) = emit_freed_nested_outer(&mut caller, &layout, record_repr, body);
        let call_index = caller.f.blocks[body].insts.len();
        caller.emit(
            body,
            None,
            InstOp::DirectCall {
                callee: SmolStr::from(callee_name.clone()),
                args: vec![outer],
            },
        );
        let result = caller.c_int(body, 0);
        caller.ret(body, result);
        let caller_m = manual_materialized(caller.f);
        let _ = outer_ty;
        let module = MaterializedModule {
            functions: vec![caller_m, callee_m],
            calls: vec![MaterializedCall {
                site: 0,
                caller: 0,
                callee: 1,
                block: body,
                instruction: call_index,
                args: vec![outer],
                result: None,
                plan_result_slot: None,
                arg_conventions: vec![Convention::Value],
                result_convention: Some(Convention::Value),
                may_fail: ConstraintState::Known(false),
                may_suspend: ConstraintState::Known(false),
                host_interaction: false,
                specialization: CallSpecialization::None,
                fallback: Some(FallbackPlan::deopt(FallbackReason::simple(
                    FallbackCode::ProofUnavailable,
                ))),
            }],
            stats: Default::default(),
        };
        verify_materialized_module(&module).expect("recursive-liveness call module verifies");
        let functions: Vec<Function> = module
            .functions
            .iter()
            .map(|f| f.function.clone())
            .collect();
        let args: [EvalValue; 0] = [];
        let expected = eval_module_traced_with_limit(&functions, 0, &args, 10_000);
        let output = run_low_module(&module, 0, &args, label);
        assert_eq!(output, expected_output(&expected), "{label}");
        assert!(
            output.contains("outcome defect ownership_violation - -\n"),
            "{label}: direct call argument liveness must detect the freed nested array: {output}"
        );
        assert!(
            !output.contains("trace obs"),
            "{label}: a rejected direct call must not execute the callee: {output}"
        );
    }
}

#[test]
fn direct_call_module_low_ssa_c_matches_evaluator() {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("callee_len", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let clen = callee.array_len(centry, ca);
    callee.ret(centry, clen);
    let callee_index = input.add_function(callee.f);

    let mut caller = B::new("caller_call", Type::Int);
    let cx = caller.param(
        "x",
        array_facts(Type::Int, Some(Ownership::Shared), layout, Vec::new()),
    );
    let slot = caller.param("slot", int_facts());
    let entry = caller.f.entry;
    caller.ret(entry, slot);
    let caller_index = input.add_function(caller.f);
    input.add_call(
        CallSiteInput::direct(caller_index, callee_index, vec![cx])
            .with_block(entry)
            .with_result(slot),
    );
    let input = derive_plan_input_from_functions(
        input.functions.into_iter().map(|f| f.function).collect(),
        input.calls,
    )
    .expect("derived input");
    let module = plan_module(&input, &CostModel::default()).expect("module plans");
    verify_plan(&module).expect("module plan verifies");
    let materialized = materialize_module(&module).expect("module materializes");
    verify_materialized_module(&materialized).expect("materialized module verifies");
    assert_eq!(materialized.calls.len(), 1);
    assert_eq!(materialized.calls[0].result_convention.is_some(), true);
    assert!(matches!(
        materialized.calls[0].result_convention,
        Some(
            Convention::Value
                | Convention::Unique
                | Convention::ReferenceCounted
                | Convention::Deopt
        )
    ));

    let args = [int_array([1, 2, 3]), EvalValue::Int(99)];
    let functions: Vec<Function> = materialized
        .functions
        .iter()
        .map(|f| f.function.clone())
        .collect();
    let expected = eval_module_traced_with_limit(&functions, caller_index, &args, 100_000);
    let output = run_low_module(&materialized, caller_index, &args, "direct_call_module");
    assert_eq!(output, expected_output(&expected));
    assert_eq!(parse_returned_value(&output), EvalValue::Int(3));
}

#[test]
fn recursive_direct_call_depth_guard_matches_evaluator() {
    let mut b = B::new("recursive_countdown", Type::Int);
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let positive = b.bin(entry, BinaryOp::Gt, n, zero);
    let recurse_block = b.block("recurse");
    let base_block = b.block("base");
    b.term(
        entry,
        Terminator::CondBr {
            cond: positive,
            then_branch: Branch::new(recurse_block, Vec::new()),
            else_branch: Branch::new(base_block, Vec::new()),
        },
    );
    let next = b.bin(recurse_block, BinaryOp::Sub, n, one);
    let call_op = InstOp::DirectCall {
        callee: SmolStr::from("recursive_countdown"),
        args: vec![next],
    };
    let call_result = b.alloc(
        "call_result",
        result_facts(
            &call_op,
            Type::Int,
            Repr::Scalar(Scalar::I32),
            None,
            None,
            Vec::new(),
        ),
    );
    let call_index = b.f.blocks[recurse_block].insts.len();
    b.emit(recurse_block, Some(call_result), call_op);
    b.ret(recurse_block, call_result);
    b.ret(base_block, zero);
    let materialized = manual_materialized(b.f);
    let module = MaterializedModule {
        functions: vec![materialized],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 0,
            block: recurse_block,
            instruction: call_index,
            args: vec![next],
            result: Some(call_result),
            plan_result_slot: None,
            arg_conventions: vec![Convention::Value],
            result_convention: Some(Convention::Value),
            may_fail: ConstraintState::Known(false),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization: CallSpecialization::None,
            fallback: Some(FallbackPlan::deopt(FallbackReason::simple(
                FallbackCode::ProofUnavailable,
            ))),
        }],
        stats: Default::default(),
    };
    verify_materialized_module(&module).expect("recursive module verifies");
    let functions: Vec<Function> = module
        .functions
        .iter()
        .map(|f| f.function.clone())
        .collect();

    for n in [0i32, 3, 64] {
        let args = [EvalValue::Int(n)];
        let expected = eval_module_traced_with_limit(&functions, 0, &args, 10_000);
        let output = run_low_module(&module, 0, &args, &format!("recursive_{n}"));
        assert_eq!(output, expected_output(&expected), "recursive depth {n}");
        assert_eq!(parse_returned_value(&output), EvalValue::Int(0));
    }
    for n in [65i32, 100_000] {
        let args = [EvalValue::Int(n)];
        let expected = eval_module_traced_with_limit(&functions, 0, &args, 10_000);
        let output = run_low_module(&module, 0, &args, &format!("recursive_guard_{n}"));
        assert_eq!(output, expected_output(&expected), "recursive guard {n}");
        let expected_message = format!(
            "outcome invalid hex:{}\n",
            hex(b"direct call nesting exceeds 64")
        );
        assert_eq!(output, expected_message, "recursive call depth limit {n}");
    }
}

#[test]
fn guards_defects_low_ssa_c_matches_evaluator() {
    let mut b = B::new("defect_dispatch", Type::Int);
    let kind = b.param("kind", int_facts());
    let msg = b.param("msg", string_facts());
    let index = b.param("index", int_facts());
    let size = b.param("size", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let check0 = b.bin(entry, BinaryOp::Eq, kind, zero);
    let static_block = b.block("static_defect");
    let check1 = b.block("check1");
    let value_block = b.block("value_defect");
    let array_set_block = b.block("array_set_defect");
    let t0 = b.token();
    let t1 = b.token();
    let t2 = b.token();
    b.term(
        static_block,
        Terminator::Defect(Defect {
            kind: DefectKind::Panic,
            order: t0,
            message: DefectMessage::Static(SmolStr::from("static-message")),
        }),
    );
    b.term(
        value_block,
        Terminator::Defect(Defect {
            kind: DefectKind::Panic,
            order: t1,
            message: DefectMessage::Value(msg),
        }),
    );
    b.term(
        array_set_block,
        Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order: t2,
            message: DefectMessage::ArraySetOutOfRange { index, size },
        }),
    );
    b.term(
        entry,
        Terminator::Guard {
            cond: check0,
            pass: Some(Branch::new(static_block, Vec::new())),
            fail: Some(Branch::new(check1, Vec::new())),
        },
    );
    let check1_eq = b.bin(check1, BinaryOp::Eq, kind, one);
    b.term(
        check1,
        Terminator::CondBr {
            cond: check1_eq,
            then_branch: Branch::new(value_block, Vec::new()),
            else_branch: Branch::new(array_set_block, Vec::new()),
        },
    );
    let defects = manual_materialized(b.f);
    let cases = [
        (
            vec![
                EvalValue::Int(0),
                EvalValue::String("ignored".to_owned()),
                EvalValue::Int(0),
                EvalValue::Int(0),
            ],
            "defect_static",
        ),
        (
            vec![
                EvalValue::Int(1),
                EvalValue::String("dynamic-\u{00e9}".to_owned()),
                EvalValue::Int(0),
                EvalValue::Int(0),
            ],
            "defect_dynamic",
        ),
        (
            vec![
                EvalValue::Int(2),
                EvalValue::String("ignored".to_owned()),
                EvalValue::Int(-3),
                EvalValue::Int(12),
            ],
            "defect_array_set",
        ),
    ];
    for (args, label) in &cases {
        let output = assert_low_matches_eval(&defects, args, 1000, label);
        assert!(output.contains("trace defect "), "{label}: {output}");
        assert!(output.contains("outcome defect "), "{label}: {output}");
    }

    // Runtime bounds check stays defensive even behind a trusted guard condition.
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("bounds_defect", Type::Int);
    let index = b.param("index", int_facts());
    let array = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let cond = b.c_bool(entry, true);
    let pass = b.block("pass");
    let fail = b.block("fail");
    let order = b.token();
    b.term(
        fail,
        Terminator::Defect(Defect {
            kind: DefectKind::Panic,
            order,
            message: DefectMessage::Static(SmolStr::from("unexpected")),
        }),
    );
    b.term(
        entry,
        Terminator::Guard {
            cond,
            pass: Some(Branch::new(pass, Vec::new())),
            fail: Some(Branch::new(fail, Vec::new())),
        },
    );
    let get_op = InstOp::ArrayGet {
        array,
        index,
        guard: cond,
    };
    let get_facts = result_facts(
        &get_op,
        Type::Int,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let get = b.alloc("get", get_facts);
    b.emit(pass, Some(get), get_op);
    b.ret(pass, get);
    let bounds = manual_materialized(b.f);
    assert_low_matches_eval(
        &bounds,
        &[EvalValue::Int(1), int_array([1, 2])],
        1000,
        "bounds_defect_in_range",
    );
    let out_of_range = assert_low_matches_eval(
        &bounds,
        &[EvalValue::Int(5), int_array([1, 2])],
        1000,
        "bounds_defect_out_of_range",
    );
    assert!(
        out_of_range.contains("outcome defect index_out_of_bounds - -"),
        "{out_of_range}"
    );

    // Runtime ownership check stays defensive for a duplicated array token.
    let mut b = B::new("unique_violation", Type::Array(Box::new(Type::Int)));
    let array = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let len = b.array_len(entry, array);
    let bounds_cond = b.bin(entry, BinaryOp::Lt, zero, len);
    let pass = b.block("pass");
    let defect = b.block("defect");
    let order = b.token();
    b.term(
        defect,
        Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order,
            message: DefectMessage::Static(SmolStr::from("oob")),
        }),
    );
    b.term(
        entry,
        Terminator::Guard {
            cond: bounds_cond,
            pass: Some(Branch::new(pass, Vec::new())),
            fail: Some(Branch::new(defect, Vec::new())),
        },
    );
    let _shared = b.share(pass, array, layout.clone());
    let set_op = InstOp::ArraySetUnique {
        array,
        index: zero,
        value: one,
        bounds_guard: bounds_cond,
        unique_guard: None,
    };
    let set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        Vec::new(),
    );
    let set = b.alloc("set", set_facts);
    b.emit(pass, Some(set), set_op);
    b.ret(pass, set);
    let unique = manual_materialized(b.f);
    let output =
        assert_low_matches_eval(&unique, &[int_array([1, 2, 3])], 1000, "unique_violation");
    assert!(
        output.contains("outcome defect ownership_violation - -"),
        "{output}"
    );

    // Fail terminator exports the error value and its order token.
    let mut b = B::new("fail_value", Type::Int);
    let error = b.param("error", base_facts(Type::Error, Repr::Ref));
    let entry = b.f.entry;
    let order = b.token();
    b.term(entry, Terminator::Fail { error, order });
    let fail = manual_materialized(b.f);
    let output = assert_low_matches_eval(
        &fail,
        &[EvalValue::Error("boom".to_owned())],
        1000,
        "fail_value",
    );
    assert!(output.contains("trace fail 0\n"), "{output}");
    assert!(output.contains("outcome failed 0 e:626f6f6d\n"), "{output}");
}

#[test]
fn release_observe_low_ssa_c_preserves_order() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("resource", Type::Int);
    let array = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            layout.clone(),
            Vec::new(),
        ),
    );
    let mut string_param_facts = base_facts(Type::String, Repr::Ref);
    string_param_facts.ownership = Some(Ownership::Owned);
    let string_param = b.param("s", string_param_facts);
    let entry = b.f.entry;
    for (token, detail) in [(0u32, "open"), (1, "close")] {
        let order = OrderToken(token);
        b.next_token = b.next_token.max(token + 1);
        b.emit(
            entry,
            None,
            InstOp::Observe(Event {
                kind: EventKind::WithRelease,
                order,
                detail: Some(SmolStr::from(detail)),
            }),
        );
        if token == 0 {
            b.emit(entry, None, InstOp::Drop { value: array });
        } else {
            b.emit(
                entry,
                None,
                InstOp::Drop {
                    value: string_param,
                },
            );
        }
    }
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let metadata = FunctionMetadata::new()
        .with_type_obligations(
            Type::Array(Box::new(Type::Int)),
            Obligations::pure_data().with_finalizer(),
        )
        .with_type_obligations(Type::String, Obligations::pure_data().with_with_release());
    verify(&b.f).expect("release fixture verifies");
    let plan = plan_function(&b.f, &metadata, &CostModel::default()).expect("release plan");
    verify_plan_function(&plan).expect("release plan verifies");
    let materialized = materialize_function(&plan).expect("release materialises");
    verify_materialized_function(&materialized).expect("release materialised verifies");
    let args = [
        EvalValue::Array(vec![EvalValue::Int(1)]),
        EvalValue::String("x".to_owned()),
    ];
    let source = eval_traced_with_limit(&b.f, &args, 1000);
    let output = assert_low_matches_eval(&materialized, &args, 1000, "release_observe");
    let materialized_expected = eval_traced_with_limit(&materialized.function, &args, 1000);
    assert_eq!(output, expected_output(&materialized_expected));
    assert_eq!(
        output,
        expected_output(&interpret_plan(&plan, &args).result),
        "C release/observation order matches interpret_plan"
    );
    assert_eq!(materialized_expected.trace, source.trace);
    let lines: Vec<&str> = output.lines().collect();
    assert!(lines[0].starts_with("trace obs with_release 0 hex:6f70656e"));
    assert!(lines[1].starts_with("trace drop "));
    assert!(lines[2].starts_with("trace obs with_release 1 hex:636c6f7365"));
    assert!(lines[3].starts_with("trace drop "));
    assert_eq!(lines[4], "outcome returned i:0");
    assert_eq!(lines.len(), 5);

    // Pure-data drop elision: the source trace has a Drop, the emitted C trace does not.
    let mut b = B::new("elide_drop", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let array = b.array_repeat(entry, zero, four, Type::Int, layout);
    let len = b.array_len(entry, array);
    b.emit(entry, None, InstOp::Drop { value: array });
    b.ret(entry, len);
    let materialized = plan_and_materialize_function(&b.f);
    let source = eval_traced_with_limit(&b.f, &[], 1000);
    assert!(matches!(source.trace.as_slice(), [TraceEvent::Drop { .. }]));
    let output = assert_low_matches_eval(&materialized, &[], 1000, "elide_drop");
    assert_eq!(output, "outcome returned i:4\n");

    // Every observation token kind is emitted with its order and optional detail.
    let mut b = B::new("observe_all", Type::Int);
    let entry = b.f.entry;
    let events = [
        (EventKind::Effect(EffectAtom::ReadMemory), None),
        (EventKind::Effect(EffectAtom::WriteMemory), Some("w")),
        (EventKind::Effect(EffectAtom::Allocate), None),
        (EventKind::Effect(EffectAtom::Free), Some("f")),
        (EventKind::Effect(EffectAtom::HostCall), None),
        (EventKind::Effect(EffectAtom::Output), Some("o")),
        (EventKind::Effect(EffectAtom::Suspend), None),
        (EventKind::WithRelease, Some("with")),
        (EventKind::Suspend, None),
        (EventKind::HostCall, Some("host")),
    ];
    for (kind, detail) in events {
        let order = b.token();
        b.emit(
            entry,
            None,
            InstOp::Observe(Event {
                kind,
                order,
                detail: detail.map(SmolStr::from),
            }),
        );
    }
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let materialized = manual_materialized(b.f);
    let output = assert_low_matches_eval(&materialized, &[], 1000, "observe_all");
    assert_eq!(output.lines().count(), 11);
}

#[test]
fn defect_none_unreachable_and_order_token_range_low_ssa_c_match_evaluator() {
    // OrderToken is a u32 in the IR and the evaluator prints it as unsigned decimal.
    let mut b = B::new("observe_order_range", Type::Int);
    let entry = b.f.entry;
    for (order, detail) in [
        (OrderToken(0), None),
        (OrderToken(3_000_000_000), Some("large")),
        (OrderToken(u32::MAX), None),
    ] {
        b.emit(
            entry,
            None,
            InstOp::Observe(Event {
                kind: EventKind::Effect(EffectAtom::Output),
                order,
                detail: detail.map(SmolStr::from),
            }),
        );
    }
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let materialized = manual_materialized(b.f);
    let output = assert_low_matches_eval(&materialized, &[], 1000, "observe_order_range");
    assert_eq!(
        output,
        concat!(
            "trace obs effect_output 0 -\n",
            "trace obs effect_output 3000000000 hex:6c61726765\n",
            "trace obs effect_output 4294967295 -\n",
            "outcome returned i:0\n"
        )
    );

    // DefectMessage::None has no message and keeps the full u32 order token.
    let mut b = B::new("defect_none_large_order", Type::Int);
    let entry = b.f.entry;
    b.term(
        entry,
        Terminator::Defect(Defect {
            kind: DefectKind::DivideByZero,
            order: OrderToken(3_000_000_000),
            message: DefectMessage::None,
        }),
    );
    let materialized = manual_materialized(b.f);
    let output = assert_low_matches_eval(&materialized, &[], 1000, "defect_none_large_order");
    assert_eq!(
        output,
        concat!(
            "trace defect divide_by_zero 3000000000\n",
            "outcome defect divide_by_zero 3000000000 -\n"
        )
    );

    // Fail also keeps the full u32 order token in both trace and outcome.
    let mut b = B::new("fail_large_order", Type::Int);
    let error = b.param("error", base_facts(Type::Error, Repr::Ref));
    let entry = b.f.entry;
    b.term(
        entry,
        Terminator::Fail {
            error,
            order: OrderToken(3_000_000_000),
        },
    );
    let materialized = manual_materialized(b.f);
    let output = assert_low_matches_eval(
        &materialized,
        &[EvalValue::Error("boom".to_owned())],
        1000,
        "fail_large_order",
    );
    assert_eq!(
        output,
        concat!(
            "trace fail 3000000000\n",
            "outcome failed 3000000000 e:626f6f6d\n"
        )
    );

    // Terminator::Unreachable sets the unreachable outcome without a trace event.
    let mut b = B::new("unreachable_terminator", Type::Int);
    let entry = b.f.entry;
    b.term(entry, Terminator::Unreachable);
    let materialized = manual_materialized(b.f);
    let output = assert_low_matches_eval(&materialized, &[], 1000, "unreachable_terminator");
    assert_eq!(output, "outcome unreachable\n");
}

#[test]
fn loop_region_and_string_append_low_ssa_c_matches_evaluator() {
    // Loop-iteration region reset with block parameters and a back edge.
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_loop", Type::Int);
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    b.br(entry, header, vec![zero, zero]);
    let i = b.block_param(header, "i", int_facts());
    let total = b.block_param(header, "total", int_facts());
    let cond = b.bin(header, BinaryOp::Lt, i, n);
    b.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, vec![total]),
        },
    );
    let out = b.block_param(exit, "out", int_facts());
    let four = b.c_int(body, 4);
    let loop_array = b.array_repeat(body, i, four, Type::Int, layout);
    let len = b.array_len(body, loop_array);
    let total2 = b.bin(body, BinaryOp::Add, total, len);
    let i2 = b.bin(body, BinaryOp::Add, i, one);
    b.br(body, header, vec![i2, total2]);
    b.ret(exit, out);
    let materialized = plan_and_materialize_function(&b.f);
    assert!(materialized.function.blocks.iter().any(|(_, block)| {
        block.insts.iter().any(|inst| {
            matches!(
                inst.op,
                InstOp::ReprConvert {
                    kind: ConversionKind::ToRegion,
                    ..
                }
            )
        })
    }));
    let module = single_module(&materialized);
    let c_module = emit_low_module(&module).expect("emit loop region module");
    assert!(c_module.stats.functions[0].region_resets >= 1);
    let output =
        assert_low_matches_eval(&materialized, &[EvalValue::Int(3)], 100_000, "region_loop");
    assert_eq!(parse_returned_value(&output), EvalValue::Int(12));

    // StringAppend allocates fresh bytes and ArrayLen returns the byte length.
    let mut b = B::new("string_checks", Type::Int);
    let lhs = b.param("lhs", string_facts());
    let rhs = b.param("rhs", string_facts());
    let entry = b.f.entry;
    let append_op = InstOp::StringAppend { lhs, rhs };
    let append_facts = result_facts(
        &append_op,
        Type::String,
        Repr::Ref,
        Some(Ownership::Unique),
        None,
        Vec::new(),
    );
    let appended = b.alloc("appended", append_facts);
    b.emit(entry, Some(appended), append_op);
    let len = b.array_len(entry, appended);
    b.ret(entry, len);
    let materialized = manual_materialized(b.f);
    let output = assert_low_matches_eval(
        &materialized,
        &[
            EvalValue::String("hé".to_owned()),
            EvalValue::String("llo!".to_owned()),
        ],
        1000,
        "string_append",
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(7));
}

#[test]
fn low_c_residual_stats_report() {
    let fannkuch_core = benchmark_core("benchmark/problems/fannkuch-redux/emela");
    let nbody_core = benchmark_core("benchmark/problems/n-body/emela");
    let cases: Vec<(&str, &emela_core::Module, &str)> = vec![
        ("fannkuch", &fannkuch_core, "run"),
        ("fannkuch", &fannkuch_core, "next"),
        ("fannkuch", &fannkuch_core, "count_flips"),
        ("fannkuch", &fannkuch_core, "flip"),
        ("fannkuch", &fannkuch_core, "shift"),
        ("fannkuch", &fannkuch_core, "refill"),
        ("nbody", &nbody_core, "planets"),
        ("nbody", &nbody_core, "offset_momentum"),
        ("nbody", &nbody_core, "energy$outer"),
        ("nbody", &nbody_core, "attract"),
        ("nbody", &nbody_core, "positions"),
        ("nbody", &nbody_core, "velocities"),
        ("nbody", &nbody_core, "simulate"),
    ];
    for (bench, core, name) in cases {
        let materialized = plan_and_materialize(core, name);
        let module = single_module(&materialized);
        let c_module = emit_low_module(&module).expect("emit benchmark module");
        let stats = c_module.stats.functions[0];
        let mut ir_loop_blocks = std::collections::HashSet::new();
        for (bid, _) in materialized.function.blocks.iter() {
            if let Some(blocks) = emela_ir::plan::loop_body_blocks(&materialized.function, bid) {
                ir_loop_blocks.extend(blocks);
            }
        }
        let mut ir_shares = 0u32;
        let mut ir_drops = 0u32;
        let mut ir_loop_shares = 0u32;
        let mut ir_loop_drops = 0u32;
        for (bid, block) in materialized.function.blocks.iter() {
            for inst in &block.insts {
                match inst.op {
                    InstOp::Share { .. } => {
                        ir_shares += 1;
                        if ir_loop_blocks.contains(&bid) {
                            ir_loop_shares += 1;
                        }
                    }
                    InstOp::Drop { .. } => {
                        ir_drops += 1;
                        if ir_loop_blocks.contains(&bid) {
                            ir_loop_drops += 1;
                        }
                    }
                    _ => {}
                }
            }
        }
        assert_eq!(stats.array_shares, ir_shares, "{name}: emitted share sites");
        assert_eq!(
            stats.loop_array_shares, ir_loop_shares,
            "{name}: loop share sites"
        );
        assert_eq!(
            stats.array_drops, 0,
            "{name}: no explicit drops in real hot functions"
        );
        assert_eq!(
            stats.array_releases, 0,
            "{name}: no nested releases in real hot functions"
        );
        assert_eq!(stats.loop_array_drops, 0, "{name}: no loop drops");
        assert_eq!(stats.loop_array_releases, 0, "{name}: no loop releases");
        match name {
            "energy$outer" => {
                assert_eq!(stats.rc_or_drop_ops(), 0);
                assert_eq!(stats.loop_rc_or_drop_ops(), 0);
                assert_eq!(stats.array_allocs, 0);
                assert_eq!(stats.array_copies, 0);
            }
            "planets" => {
                assert_eq!(stats.rc_or_drop_ops(), 0);
                assert_eq!(stats.loop_rc_or_drop_ops(), 0);
                assert_eq!(stats.array_allocs, 1);
                assert_eq!(stats.loop_array_copies, 0);
            }
            "offset_momentum" => {
                assert_eq!(stats.rc_or_drop_ops(), 0);
                assert_eq!(stats.loop_rc_or_drop_ops(), 0);
                assert_eq!(stats.array_copies, 1);
                assert_eq!(stats.loop_array_copies, 0);
            }
            "attract" => {
                assert_eq!(stats.array_shares, 1);
                assert_eq!(stats.loop_rc_or_drop_ops(), 0);
                assert_eq!(stats.array_copies, 2);
                assert_eq!(stats.loop_array_copies, 1);
                assert_eq!(stats.array_retains, 0);
            }
            "positions" => {
                assert_eq!(stats.array_shares, 1);
                assert_eq!(stats.loop_rc_or_drop_ops(), 0);
                assert_eq!(stats.array_copies, 1);
                assert_eq!(stats.loop_array_copies, 1);
                assert_eq!(stats.array_retains, 0);
            }
            "velocities" => {
                assert_eq!(stats.array_shares, 2);
                assert_eq!(stats.loop_array_shares, 1);
                assert_eq!(stats.loop_array_copies, 2);
                assert_eq!(stats.array_retains, 0);
            }
            "simulate" => {
                assert_eq!(stats.array_shares, 4);
                assert_eq!(stats.loop_array_shares, 3);
                assert_eq!(stats.loop_array_copies, 3);
                assert_eq!(stats.array_retains, 0);
            }
            "run" => {
                assert_eq!(stats.array_shares, 6);
                assert_eq!(stats.loop_array_shares, 6);
                assert_eq!(stats.array_retains, 4);
                assert_eq!(stats.loop_array_retains, 4);
                assert_eq!(stats.loop_array_copies, 6);
            }
            "next" => {
                assert_eq!(stats.array_shares, 3);
                assert_eq!(stats.loop_array_shares, 1);
                assert_eq!(stats.array_retains, 2);
                assert_eq!(stats.loop_array_retains, 0);
            }
            "count_flips" => {
                assert_eq!(stats.array_shares, 1);
                assert_eq!(stats.loop_array_shares, 1);
                assert_eq!(stats.loop_array_copies, 2);
            }
            "flip" => {
                assert_eq!(stats.array_shares, 1);
                assert_eq!(stats.loop_array_shares, 0);
                assert_eq!(stats.loop_array_copies, 2);
            }
            "shift" | "refill" => {
                assert_eq!(stats.array_shares, 1);
                assert_eq!(stats.loop_array_shares, 0);
                assert_eq!(stats.loop_array_copies, 1);
            }
            other => panic!("unexpected function {other}"),
        }
        eprintln!(
            "low-c stats {bench} {name}: ir_share={ir_shares} ir_drop={ir_drops} ir_loop_share={ir_loop_shares} ir_loop_drop={ir_loop_drops} | emitted alloc={} copy={} share={} drop={} retain={} release={} reset={} call={} | loop alloc={} copy={} share={} drop={} retain={} release={} reset={} call={}",
            stats.array_allocs,
            stats.array_copies,
            stats.array_shares,
            stats.array_drops,
            stats.array_retains,
            stats.array_releases,
            stats.region_resets,
            stats.direct_calls,
            stats.loop_array_allocs,
            stats.loop_array_copies,
            stats.loop_array_shares,
            stats.loop_array_drops,
            stats.loop_array_retains,
            stats.loop_array_releases,
            stats.loop_region_resets,
            stats.loop_direct_calls
        );
    }
}
