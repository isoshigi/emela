//! Differential tests for the explicit Low SSA C emission path.
//!
//! Each test plans and materialises real or synthetic fact-preserving Low SSA functions, emits
//! C through `emela_codegen_c::low`, compiles it with the repository's native compiler flags and
//! runtime conventions, runs the executable, and compares the printed trace/outcome with the
//! reference evaluator (`eval_traced_with_limit` for standalone functions and
//! `eval_materialized_module_traced_with_limit` for modules with call records). Real
//! benchmark functions are also compared with the existing native compiler path and the
//! published C baselines where the existing CLI exposes those outputs.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use emela_codegen_c::low::{
    LOW_RUNTIME_C_FILE, LOW_RUNTIME_FILES, emit_low_function, emit_low_function_program,
    emit_low_module, emit_low_program,
};
use emela_driver::{
    Input, Lower, OsFs, Output, RunOptions, Target, build_executable, cc_command, check, run,
    run_native,
};
use emela_ir::eval::{
    EvalValue, Outcome, TraceEvent, TracedEvalResult, eval_materialized_module_traced_with_limit,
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

fn assert_low_module_matches_eval(
    module: &MaterializedModule,
    entry: usize,
    args: &[EvalValue],
    limit: u64,
    label: &str,
) -> String {
    let functions: Vec<Function> = module
        .functions
        .iter()
        .map(|f| f.function.clone())
        .collect();
    let expected =
        eval_materialized_module_traced_with_limit(&functions, &module.calls, entry, args, limit);
    let output = run_low_module(module, entry, args, label);
    assert_eq!(
        output,
        expected_output(&expected),
        "{label}: emitted C output must equal the convention-aware reference evaluator"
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

    fn guard_br(&mut self, block: BlockId, cond: ValueId, pass: Branch, fail: Branch) {
        self.term(
            block,
            Terminator::Guard {
                cond,
                pass: Some(pass),
                fail: Some(fail),
            },
        );
    }

    fn defect_block(&mut self, base: &str, kind: DefectKind) -> BlockId {
        let block = self.block(base);
        let order = self.token();
        self.term(
            block,
            Terminator::Defect(Defect {
                kind,
                order,
                message: DefectMessage::None,
            }),
        );
        block
    }

    fn ret(&mut self, block: BlockId, value: ValueId) {
        self.term(block, Terminator::Return { value });
    }
}

fn assert_module_rejected(module: &MaterializedModule, needles: &[&str]) {
    let errors = verify_materialized_module(module).unwrap_err();
    for needle in needles {
        assert!(
            errors.iter().any(|error| error.message.contains(needle)),
            "expected {needle:?} in verification errors: {errors:?}"
        );
    }
    let emit_err = emit_low_module(module).unwrap_err();
    assert_eq!(emit_err.kind, emela_codegen_c::LowCErrorKind::InvalidModule);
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

#[allow(clippy::too_many_arguments)]
fn manual_call_module(
    callee: Function,
    caller: Function,
    block: BlockId,
    instruction: usize,
    args: Vec<ValueId>,
    result: Option<ValueId>,
    arg_conventions: Vec<Convention>,
    result_convention: Convention,
) -> MaterializedModule {
    let callee_index = 1;
    let unique_params: Vec<usize> = arg_conventions
        .iter()
        .enumerate()
        .filter_map(|(index, convention)| (*convention == Convention::Unique).then_some(index))
        .collect();
    let borrowed_params: Vec<usize> = arg_conventions
        .iter()
        .enumerate()
        .filter_map(|(index, convention)| (*convention == Convention::Borrowed).then_some(index))
        .collect();
    let region_params: Vec<usize> = arg_conventions
        .iter()
        .enumerate()
        .filter_map(|(index, convention)| {
            matches!(convention, Convention::Region(_)).then_some(index)
        })
        .collect();
    let result_unique = result_convention == Convention::Unique;
    let specialization = if !unique_params.is_empty() || result_unique {
        CallSpecialization::Unique {
            params: unique_params,
            result_unique,
            proof: SmolStr::from("manual unique call fixture"),
        }
    } else if !borrowed_params.is_empty() {
        CallSpecialization::Borrowed {
            params: borrowed_params,
            proof: SmolStr::from("manual borrowed call fixture"),
        }
    } else if !region_params.is_empty() {
        CallSpecialization::Region {
            params: region_params,
            proof: SmolStr::from("manual region call fixture"),
        }
    } else if result_convention == Convention::Deopt || arg_conventions.contains(&Convention::Deopt)
    {
        CallSpecialization::Deopt {
            reason: FallbackReason::simple(FallbackCode::ProofUnavailable),
        }
    } else if result_convention == Convention::ReferenceCounted
        || arg_conventions.contains(&Convention::ReferenceCounted)
    {
        CallSpecialization::RcFallback {
            reason: FallbackReason::simple(FallbackCode::CallConvention),
        }
    } else {
        CallSpecialization::None
    };
    let fallback = match &specialization {
        CallSpecialization::Deopt { .. } => {
            FallbackPlan::deopt(FallbackReason::simple(FallbackCode::CallConvention))
        }
        _ => FallbackPlan::rc(
            FallbackReason::simple(FallbackCode::CallConvention),
            Vec::new(),
        ),
    };
    let callee_m = manual_materialized(callee);
    let caller_m = manual_materialized(caller);
    MaterializedModule {
        functions: vec![caller_m, callee_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: callee_index,
            block,
            instruction,
            args,
            result,
            plan_result_slot: None,
            arg_conventions,
            result_convention: Some(result_convention),
            may_fail: ConstraintState::Known(false),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization,
            fallback: Some(fallback),
        }],
        stats: Default::default(),
    }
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
        expected_output(&interpret_plan(&plan, &[]).expect("plan interprets").result),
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
                arg_conventions: vec![Convention::Borrowed],
                result_convention: Some(Convention::Value),
                may_fail: ConstraintState::Known(false),
                may_suspend: ConstraintState::Known(false),
                host_interaction: false,
                specialization: CallSpecialization::Borrowed {
                    params: vec![0],
                    proof: SmolStr::from("direct call liveness fixture passes a read-only view"),
                },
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
        let expected =
            eval_materialized_module_traced_with_limit(&functions, &module.calls, 0, &args, 10_000);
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
    assert!(materialized.calls[0].result_convention.is_some());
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
    let expected = eval_materialized_module_traced_with_limit(
        &functions,
        &materialized.calls,
        caller_index,
        &args,
        100_000,
    );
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
        let expected =
            eval_materialized_module_traced_with_limit(&functions, &module.calls, 0, &args, 10_000);
        let output = run_low_module(&module, 0, &args, &format!("recursive_{n}"));
        assert_eq!(output, expected_output(&expected), "recursive depth {n}");
        assert_eq!(parse_returned_value(&output), EvalValue::Int(0));
    }
    for n in [65i32, 100_000] {
        let args = [EvalValue::Int(n)];
        let expected =
            eval_materialized_module_traced_with_limit(&functions, &module.calls, 0, &args, 10_000);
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
        expected_output(
            &interpret_plan(&plan, &args)
                .expect("plan interprets")
                .result
        ),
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
fn direct_call_contract_shared_heap_low_ssa_c_matches_evaluator() {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));

    // ---- Unique transfer: same object, in-place mutation, returned ownership ----
    let mut callee = B::new("unique_clobber", array_ty.clone());
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let own_op = InstOp::OwnershipUnique { value: ca };
    let own = callee.alloc(
        "own",
        result_facts(
            &own_op,
            Type::Bool,
            Repr::Scalar(Scalar::I32),
            None,
            None,
            Vec::new(),
        ),
    );
    callee.emit(centry, Some(own), own_op);
    let bounds_block = callee.block("bounds");
    let not_unique = callee.defect_block("not_unique", DefectKind::OwnershipViolation);
    callee.guard_br(
        centry,
        own,
        Branch::new(bounds_block, Vec::new()),
        Branch::new(not_unique, Vec::new()),
    );
    let zero = callee.c_int(bounds_block, 0);
    let len = callee.array_len(bounds_block, ca);
    let in_bounds = callee.bin(bounds_block, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let fail = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        bounds_block,
        in_bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(fail, Vec::new()),
    );
    let seven = callee.c_int(pass, 7);
    let set_op = InstOp::ArraySetUnique {
        array: ca,
        index: zero,
        value: seven,
        bounds_guard: in_bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        array_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    let set = callee.alloc("set", set_facts);
    callee.emit(pass, Some(set), set_op);
    callee.ret(pass, set);
    let callee_m = manual_materialized(callee.f);

    let mut caller = B::new("unique_caller", array_ty.clone());
    let a = caller.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let result = caller.alloc(
        "result",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("unique_clobber"),
            args: vec![a],
        },
    );
    caller.ret(entry, result);
    let caller_m = manual_materialized(caller.f);
    let mut module = MaterializedModule {
        functions: vec![caller_m, callee_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 1,
            block: entry,
            instruction: call_index,
            args: vec![a],
            result: Some(result),
            plan_result_slot: None,
            arg_conventions: vec![Convention::Unique],
            result_convention: Some(Convention::Unique),
            may_fail: ConstraintState::Known(false),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization: CallSpecialization::Unique {
                params: vec![0],
                result_unique: true,
                proof: SmolStr::from("unique transfer fixture"),
            },
            fallback: Some(FallbackPlan::rc(
                FallbackReason::simple(FallbackCode::CallConvention),
                Vec::new(),
            )),
        }],
        stats: Default::default(),
    };
    verify_materialized_module(&module).expect("unique transfer module verifies");
    let c_module = emit_low_module(&module).expect("unique transfer module emits");
    assert_eq!(c_module.stats.functions[0].call_boundary_copies, 0);
    assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[int_array([1, 2, 3])],
        10_000,
        "unique_transfer",
    );
    assert_eq!(parse_returned_value(&output), int_array([7, 2, 3]));

    // ---- Reference-counted copy: caller value and owner count unchanged ----
    let mut callee = B::new("rc_mutate_copy", array_ty.clone());
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let zero = callee.c_int(centry, 0);
    let len = callee.array_len(centry, ca);
    let in_bounds = callee.bin(centry, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let fail = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        centry,
        in_bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(fail, Vec::new()),
    );
    let nine = callee.c_int(pass, 9);
    let set_op = InstOp::ArraySetUnique {
        array: ca,
        index: zero,
        value: nine,
        bounds_guard: in_bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        array_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    let set = callee.alloc("set", set_facts);
    callee.emit(pass, Some(set), set_op);
    callee.ret(pass, set);
    let callee_m = manual_materialized(callee.f);

    let pair_ty = Type::Record(vec![array_ty.clone(), array_ty.clone()]);
    let mut caller = B::new("rc_caller", pair_ty.clone());
    let orig = caller.param(
        "orig",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let result = caller.alloc(
        "result",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("rc_mutate_copy"),
            args: vec![orig],
        },
    );
    let probe_op = InstOp::OwnershipUnique { value: orig };
    let probe = caller.alloc(
        "probe",
        result_facts(
            &probe_op,
            Type::Bool,
            Repr::Scalar(Scalar::I32),
            None,
            None,
            Vec::new(),
        ),
    );
    caller.emit(entry, Some(probe), probe_op);
    let record_op = InstOp::RecordNew {
        fields: vec![result, orig],
    };
    let mut record_facts = base_facts(pair_ty.clone(), Repr::InlineAggregate);
    record_facts.ownership = Some(Ownership::Unique);
    let record = caller.alloc("pair", record_facts);
    caller.emit(entry, Some(record), record_op);
    // Return the record; `probe` must be true: the caller still holds its original one-owner
    // array and no boundary retain leaked. Check it via a defect guard.
    let good = caller.block("good");
    let bad = caller.defect_block("owner_leaked", DefectKind::OwnershipViolation);
    caller.guard_br(
        entry,
        probe,
        Branch::new(good, Vec::new()),
        Branch::new(bad, Vec::new()),
    );
    caller.ret(good, record);
    let caller_m = manual_materialized(caller.f);
    module = MaterializedModule {
        functions: vec![caller_m, callee_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 1,
            block: entry,
            instruction: call_index,
            args: vec![orig],
            result: Some(result),
            plan_result_slot: None,
            arg_conventions: vec![Convention::ReferenceCounted],
            result_convention: Some(Convention::Unique),
            may_fail: ConstraintState::Known(false),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization: CallSpecialization::RcFallback {
                reason: FallbackReason::simple(FallbackCode::CallConvention),
            },
            fallback: Some(FallbackPlan::rc(
                FallbackReason::simple(FallbackCode::CallConvention),
                Vec::new(),
            )),
        }],
        stats: Default::default(),
    };
    verify_materialized_module(&module).expect("reference-counted copy module verifies");
    let c_module = emit_low_module(&module).expect("reference-counted copy module emits");
    assert_eq!(c_module.stats.functions[0].call_boundary_copies, 1);
    assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
    let output =
        assert_low_module_matches_eval(&module, 0, &[int_array([1, 2, 3])], 10_000, "rc_copy");
    assert_eq!(
        parse_returned_value(&output),
        EvalValue::Record(vec![int_array([9, 2, 3]), int_array([1, 2, 3])])
    );

    // ---- Nested array copy: fresh nested objects and returned copy ----
    let inner_ty = Type::Array(Box::new(Type::Int));
    let outer_ty = Type::Array(Box::new(inner_ty.clone()));
    let mut callee = B::new("nested_copy", outer_ty.clone());
    let ca = callee.param(
        "a",
        array_facts(
            inner_ty.clone(),
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let zero = callee.c_int(centry, 0);
    let len = callee.array_len(centry, ca);
    let in_bounds = callee.bin(centry, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let fail = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        centry,
        in_bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(fail, Vec::new()),
    );
    let three = callee.c_int(pass, 3);
    let replacement = callee.array_repeat(pass, three, three, Type::Int, layout.clone());
    let set_op = InstOp::ArraySetUnique {
        array: ca,
        index: zero,
        value: replacement,
        bounds_guard: in_bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        outer_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    let set = callee.alloc("set", set_facts);
    callee.emit(pass, Some(set), set_op);
    callee.ret(pass, set);
    let callee_m = manual_materialized(callee.f);

    let mut caller = B::new("nested_caller", outer_ty.clone());
    let orig = caller.param(
        "orig",
        array_facts(
            inner_ty.clone(),
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let result = caller.alloc(
        "result",
        array_facts(
            inner_ty.clone(),
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("nested_copy"),
            args: vec![orig],
        },
    );
    caller.ret(entry, result);
    let caller_m = manual_materialized(caller.f);
    module = MaterializedModule {
        functions: vec![caller_m, callee_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 1,
            block: entry,
            instruction: call_index,
            args: vec![orig],
            result: Some(result),
            plan_result_slot: None,
            arg_conventions: vec![Convention::ReferenceCounted],
            result_convention: Some(Convention::Unique),
            may_fail: ConstraintState::Known(false),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization: CallSpecialization::RcFallback {
                reason: FallbackReason::simple(FallbackCode::CallConvention),
            },
            fallback: Some(FallbackPlan::rc(
                FallbackReason::simple(FallbackCode::CallConvention),
                Vec::new(),
            )),
        }],
        stats: Default::default(),
    };
    verify_materialized_module(&module).expect("nested copy module verifies");
    let c_module = emit_low_module(&module).expect("nested copy module emits");
    assert_eq!(c_module.stats.functions[0].call_boundary_copies, 1);
    assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[EvalValue::Array(vec![int_array([1, 2, 3])])],
        10_000,
        "nested_copy",
    );
    assert_eq!(
        parse_returned_value(&output),
        EvalValue::Array(vec![int_array([3, 3, 3])])
    );
}

#[test]
fn direct_call_region_transfer_resets_do_not_cross_low_ssa_c_matches_evaluator() {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("region_callee", Type::Int);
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
    let zero = callee.c_int(centry, 0);
    let two = callee.c_int(centry, 2);
    let local = callee.array_repeat(centry, zero, two, Type::Int, layout.clone());
    let local_len = callee.array_len(centry, local);
    let a_len = callee.array_len(centry, ca);
    let total = callee.bin(centry, BinaryOp::Add, local_len, a_len);
    callee.ret(centry, total);
    let callee_index = input.add_function(callee.f);

    let mut caller = B::new("region_caller", Type::Int);
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    let four = caller.c_int(entry, 4);
    let arr = caller.array_repeat(entry, zero, four, Type::Int, layout.clone());
    let after = caller.block("after");
    let mut p_facts = caller.f.values[arr].facts.clone();
    p_facts.ownership = Some(Ownership::Owned);
    p_facts.provenance = Provenance::Parameter;
    let p = caller.block_param(after, "p", p_facts);
    caller.br(entry, after, vec![arr]);
    let len_after = caller.array_len(after, p);
    caller.ret(after, len_after);
    let caller_index = input.add_function(caller.f);
    // The materialiser inserts the DirectCall at the end of `entry`, before its branch to
    // `after`. `after` then reads the caller array after the callee has run its own reset.
    input.add_call(CallSiteInput::direct(caller_index, callee_index, vec![arr]).with_block(entry));
    let module = plan_module(&input, &CostModel::default()).expect("region module plans");
    verify_plan(&module).expect("region module plan verifies");
    let materialized = materialize_module(&module).expect("region module materializes");
    verify_materialized_module(&materialized).expect("region module verifies");
    assert!(
        materialized.functions[caller_index]
            .function
            .blocks
            .iter()
            .flat_map(|(_, block)| &block.insts)
            .any(|inst| matches!(inst.op, InstOp::RegionReset { .. })),
        "caller should have a function-region reset"
    );
    assert!(
        materialized.functions[callee_index]
            .function
            .blocks
            .iter()
            .flat_map(|(_, block)| &block.insts)
            .any(|inst| matches!(inst.op, InstOp::RegionReset { .. })),
        "callee should have its own function-region reset"
    );
    assert!(matches!(
        materialized.calls[0].arg_conventions[0],
        Convention::Region(_)
    ));
    let functions: Vec<Function> = materialized
        .functions
        .iter()
        .map(|f| f.function.clone())
        .collect();
    let expected = eval_materialized_module_traced_with_limit(
        &functions,
        &materialized.calls,
        caller_index,
        &[],
        100_000,
    );
    assert_eq!(
        expected.result.outcome,
        Outcome::Returned(EvalValue::Int(4)),
        "caller array must remain live after the callee's own region reset"
    );
    let c_module = emit_low_module(&materialized).expect("region module emits");
    assert_eq!(
        c_module.stats.functions[caller_index].call_boundary_copies,
        0
    );
    assert_eq!(
        c_module.stats.functions[caller_index].loop_call_boundary_copies,
        0
    );
    let output = run_low_module(&materialized, caller_index, &[], "region_cross_call");
    assert_eq!(output, expected_output(&expected), "region cross-call");
    assert_eq!(parse_returned_value(&output), EvalValue::Int(4));
}

#[test]
fn direct_call_deopt_failure_and_trace_order_low_ssa_c_matches_evaluator() {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));

    // Deopt argument with a failing callee: caller values are deep-copied, callee mutations stay
    // in the copy, and the observation/defect trace and outcome order match the evaluator.
    let mut callee = B::new("deopt_fail", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let o0 = callee.token();
    let o1 = callee.token();
    let defect_order = callee.token();
    callee.emit(
        centry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::Effect(EffectAtom::Output),
            order: o0,
            detail: None,
        }),
    );
    let zero = callee.c_int(centry, 0);
    let len = callee.array_len(centry, ca);
    let in_bounds = callee.bin(centry, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let fail = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        centry,
        in_bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(fail, Vec::new()),
    );
    let nine = callee.c_int(pass, 9);
    let set_op = InstOp::ArraySetUnique {
        array: ca,
        index: zero,
        value: nine,
        bounds_guard: in_bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        array_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    let set = callee.alloc("set", set_facts);
    callee.emit(pass, Some(set), set_op);
    callee.emit(
        pass,
        None,
        InstOp::Observe(Event {
            kind: EventKind::Effect(EffectAtom::WriteMemory),
            order: o1,
            detail: Some(SmolStr::from("copy")),
        }),
    );
    callee.term(
        pass,
        Terminator::Defect(Defect {
            kind: DefectKind::Panic,
            order: defect_order,
            message: DefectMessage::Static(SmolStr::from("stop")),
        }),
    );
    let callee_m = manual_materialized(callee.f);

    let mut caller = B::new("deopt_caller", array_ty.clone());
    let orig = caller.param(
        "orig",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("deopt_fail"),
            args: vec![orig],
        },
    );
    caller.ret(entry, orig);
    let caller_m = manual_materialized(caller.f);
    let module = MaterializedModule {
        functions: vec![caller_m, callee_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 1,
            block: entry,
            instruction: call_index,
            args: vec![orig],
            result: None,
            plan_result_slot: None,
            arg_conventions: vec![Convention::Deopt],
            result_convention: Some(Convention::Value),
            may_fail: ConstraintState::Known(true),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization: CallSpecialization::Deopt {
                reason: FallbackReason::simple(FallbackCode::CallConvention),
            },
            fallback: Some(FallbackPlan::deopt(FallbackReason::simple(
                FallbackCode::CallConvention,
            ))),
        }],
        stats: Default::default(),
    };
    verify_materialized_module(&module).expect("deopt failure module verifies");
    let c_module = emit_low_module(&module).expect("deopt failure module emits");
    assert_eq!(c_module.stats.functions[0].call_boundary_copies, 1);
    assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[int_array([1, 2, 3])],
        10_000,
        "deopt_failure",
    );
    assert!(output.starts_with("trace obs effect_output 0 -\ntrace obs effect_write_memory 1 hex:636f7079\ntrace defect panic "), "{output}");
    assert!(output.contains("outcome defect panic "), "{output}");
}

#[test]
fn direct_call_reference_counted_drop_and_fail_low_ssa_c_matches_evaluator() {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));

    // A callee that drops its deep-copied argument must not affect the caller's token.
    let mut callee = B::new("drop_copy_callee", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    callee.emit(centry, None, InstOp::Drop { value: ca });
    let zero = callee.c_int(centry, 0);
    callee.ret(centry, zero);
    let callee_m = manual_materialized(callee.f);

    let mut caller = B::new("drop_copy_caller", array_ty.clone());
    let a = caller.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let result = caller.alloc("result", int_facts());
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("drop_copy_callee"),
            args: vec![a],
        },
    );
    let probe_op = InstOp::OwnershipUnique { value: a };
    let probe = caller.alloc(
        "probe",
        result_facts(
            &probe_op,
            Type::Bool,
            Repr::Scalar(Scalar::I32),
            None,
            None,
            Vec::new(),
        ),
    );
    caller.emit(entry, Some(probe), probe_op);
    let good = caller.block("good");
    let bad = caller.defect_block("owner_lost", DefectKind::OwnershipViolation);
    caller.guard_br(
        entry,
        probe,
        Branch::new(good, Vec::new()),
        Branch::new(bad, Vec::new()),
    );
    caller.ret(good, a);
    let caller_m = manual_materialized(caller.f);
    let module = MaterializedModule {
        functions: vec![caller_m, callee_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 1,
            block: entry,
            instruction: call_index,
            args: vec![a],
            result: Some(result),
            plan_result_slot: None,
            arg_conventions: vec![Convention::ReferenceCounted],
            result_convention: Some(Convention::Value),
            may_fail: ConstraintState::Known(false),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization: CallSpecialization::RcFallback {
                reason: FallbackReason::simple(FallbackCode::CallConvention),
            },
            fallback: Some(FallbackPlan::rc(
                FallbackReason::simple(FallbackCode::CallConvention),
                Vec::new(),
            )),
        }],
        stats: Default::default(),
    };
    verify_materialized_module(&module).expect("drop-copy module verifies");
    let c_module = emit_low_module(&module).expect("drop-copy module emits");
    assert_eq!(c_module.stats.functions[0].call_boundary_copies, 1);
    assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
    let output =
        assert_low_module_matches_eval(&module, 0, &[int_array([1, 2, 3])], 10_000, "drop_copy");
    assert_eq!(parse_returned_value(&output), int_array([1, 2, 3]));
    assert!(output.contains("trace drop "), "{output}");

    // Fail propagation and the ordered suspend observation from the callee.
    let mut callee = B::new("fail_callee", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let err = callee.param("err", base_facts(Type::Error, Repr::Ref));
    let centry = callee.f.entry;
    let suspend_order = callee.token();
    let fail_order = callee.token();
    callee.emit(
        centry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::Suspend,
            order: suspend_order,
            detail: None,
        }),
    );
    let _ = ca;
    callee.term(
        centry,
        Terminator::Fail {
            error: err,
            order: fail_order,
        },
    );
    let callee_m = manual_materialized(callee.f);
    let mut caller = B::new("fail_caller", array_ty.clone());
    let a = caller.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let e = caller.param("e", base_facts(Type::Error, Repr::Ref));
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("fail_callee"),
            args: vec![a, e],
        },
    );
    caller.ret(entry, a);
    let caller_m = manual_materialized(caller.f);
    let module = MaterializedModule {
        functions: vec![caller_m, callee_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 1,
            block: entry,
            instruction: call_index,
            args: vec![a, e],
            result: None,
            plan_result_slot: None,
            arg_conventions: vec![Convention::ReferenceCounted, Convention::ReferenceCounted],
            result_convention: Some(Convention::Value),
            may_fail: ConstraintState::Known(true),
            may_suspend: ConstraintState::Known(true),
            host_interaction: false,
            specialization: CallSpecialization::RcFallback {
                reason: FallbackReason::simple(FallbackCode::MayFail),
            },
            fallback: Some(FallbackPlan::rc(
                FallbackReason::simple(FallbackCode::MayFail),
                Vec::new(),
            )),
        }],
        stats: Default::default(),
    };
    verify_materialized_module(&module).expect("fail-call module verifies");
    let c_module = emit_low_module(&module).expect("fail-call module emits");
    assert_eq!(c_module.stats.functions[0].call_boundary_copies, 2);
    assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[int_array([1, 2, 3]), EvalValue::Error("boom".to_owned())],
        10_000,
        "fail_call",
    );
    assert_eq!(
        output,
        concat!(
            "trace obs suspend 0 -\n",
            "trace fail 1\n",
            "outcome failed 1 e:626f6f6d\n"
        )
    );
}

#[test]
fn direct_call_contract_refuses_unsupported_shapes_low_ssa_c() {
    let layout = ArrayElementLayout::Word;

    // Valid baseline module: caller transfers uniquely-owned array to a callee returning it.
    fn identity_module() -> MaterializedModule {
        let layout = ArrayElementLayout::Word;
        let array_ty = Type::Array(Box::new(Type::Int));
        let mut callee = B::new("take_identity", array_ty.clone());
        let ca = callee.param(
            "a",
            array_facts(
                Type::Int,
                Some(Ownership::Unique),
                layout.clone(),
                Vec::new(),
            ),
        );
        let centry = callee.f.entry;
        callee.ret(centry, ca);
        let callee_m = manual_materialized(callee.f);
        let mut caller = B::new("take_caller", array_ty.clone());
        let a = caller.param(
            "a",
            array_facts(
                Type::Int,
                Some(Ownership::Unique),
                layout.clone(),
                Vec::new(),
            ),
        );
        let entry = caller.f.entry;
        let result = caller.alloc(
            "result",
            array_facts(
                Type::Int,
                Some(Ownership::Unique),
                layout.clone(),
                Vec::new(),
            ),
        );
        let call_index = caller.f.blocks[entry].insts.len();
        caller.emit(
            entry,
            Some(result),
            InstOp::DirectCall {
                callee: SmolStr::from("take_identity"),
                args: vec![a],
            },
        );
        caller.ret(entry, result);
        let caller_m = manual_materialized(caller.f);
        MaterializedModule {
            functions: vec![caller_m, callee_m],
            calls: vec![MaterializedCall {
                site: 0,
                caller: 0,
                callee: 1,
                block: entry,
                instruction: call_index,
                args: vec![a],
                result: Some(result),
                plan_result_slot: None,
                arg_conventions: vec![Convention::Unique],
                result_convention: Some(Convention::Unique),
                may_fail: ConstraintState::Known(false),
                may_suspend: ConstraintState::Known(false),
                host_interaction: false,
                specialization: CallSpecialization::Unique {
                    params: vec![0],
                    result_unique: true,
                    proof: SmolStr::from("identity transfer"),
                },
                fallback: Some(FallbackPlan::rc(
                    FallbackReason::simple(FallbackCode::CallConvention),
                    Vec::new(),
                )),
            }],
            stats: Default::default(),
        }
    }
    let base = identity_module();
    verify_materialized_module(&base).expect("baseline identity module verifies");

    // Heap-bearing value convention is refused rather than silently sharing/copying.
    let mut bad = base.clone();
    bad.calls[0].arg_conventions[0] = Convention::Value;
    bad.calls[0].specialization = CallSpecialization::Borrowed {
        params: Vec::new(),
        proof: SmolStr::from("forged value"),
    };
    let errors = verify_materialized_module(&bad).unwrap_err();
    assert!(
        errors.iter().any(|e| e
            .message
            .contains("value convention cannot pass heap-bearing")),
        "{errors:?}"
    );

    // Using a uniquely transferred caller token after the call is refused.
    let mut caller = B::new("use_after_transfer", Type::Int);
    let a = caller.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let result = caller.alloc(
        "result",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("take_identity"),
            args: vec![a],
        },
    );
    let len = caller.array_len(entry, a);
    let _ = result;
    caller.ret(entry, len);
    let caller_m = manual_materialized(caller.f);
    let mut use_after = base.clone();
    use_after.functions[0] = caller_m;
    use_after.calls[0].block = entry;
    use_after.calls[0].instruction = call_index;
    use_after.calls[0].args = vec![a];
    use_after.calls[0].result = Some(result);
    let errors = verify_materialized_module(&use_after).unwrap_err();
    assert!(
        errors.iter().any(|e| e
            .message
            .contains("unique call transfer is followed by a use")),
        "{errors:?}"
    );

    // A duplicate unique transfer of the same token is refused.
    let mut callee = B::new("take_two", Type::Int);
    let _ = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let _ = callee.param(
        "b",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let zero = callee.c_int(centry, 0);
    callee.ret(centry, zero);
    let callee_m = manual_materialized(callee.f);
    let mut caller = B::new("dup_caller", Type::Int);
    let a = caller.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("take_two"),
            args: vec![a, a],
        },
    );
    caller.ret(entry, zero);
    let caller_m = manual_materialized(caller.f);
    let dup = MaterializedModule {
        functions: vec![caller_m, callee_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 1,
            block: entry,
            instruction: call_index,
            args: vec![a, a],
            result: None,
            plan_result_slot: None,
            arg_conventions: vec![Convention::Unique, Convention::Unique],
            result_convention: Some(Convention::Value),
            may_fail: ConstraintState::Known(false),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization: CallSpecialization::Unique {
                params: vec![0, 1],
                result_unique: false,
                proof: SmolStr::from("duplicate forge"),
            },
            fallback: Some(FallbackPlan::rc(
                FallbackReason::simple(FallbackCode::CallConvention),
                Vec::new(),
            )),
        }],
        stats: Default::default(),
    };
    let errors = verify_materialized_module(&dup).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("transfers argument value")),
        "{errors:?}"
    );

    // A borrowed callee parameter that drops or mutates the argument is refused.
    let mut callee = B::new("bad_borrow_callee", Type::Int);
    let a = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    callee.emit(centry, None, InstOp::Drop { value: a });
    let zero = callee.c_int(centry, 0);
    callee.ret(centry, zero);
    let callee_m = manual_materialized(callee.f);
    let mut caller = B::new("bad_borrow_caller", Type::Int);
    let a = caller.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("bad_borrow_callee"),
            args: vec![a],
        },
    );
    caller.ret(entry, zero);
    let caller_m = manual_materialized(caller.f);
    let bad_borrow = MaterializedModule {
        functions: vec![caller_m, callee_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 1,
            block: entry,
            instruction: call_index,
            args: vec![a],
            result: None,
            plan_result_slot: None,
            arg_conventions: vec![Convention::Borrowed],
            result_convention: Some(Convention::Value),
            may_fail: ConstraintState::Known(false),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization: CallSpecialization::Borrowed {
                params: vec![0],
                proof: SmolStr::from("forged borrow"),
            },
            fallback: Some(FallbackPlan::deopt(FallbackReason::simple(
                FallbackCode::CallConvention,
            ))),
        }],
        stats: Default::default(),
    };
    let errors = verify_materialized_module(&bad_borrow).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("borrowed/region argument 0") && e.message.contains("Drop")),
        "{errors:?}"
    );
    let emit_err = emit_low_module(&bad_borrow).unwrap_err();
    assert_eq!(emit_err.kind, emela_codegen_c::LowCErrorKind::InvalidModule);
    assert!(
        emit_err.message.contains("borrowed/region argument"),
        "{emit_err}"
    );
}

#[test]
fn direct_call_contract_refuses_borrowed_containers_and_owning_extractions_low_ssa_c() {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));
    let outer_ty = Type::Array(Box::new(array_ty.clone()));
    let record_ty = Type::Record(vec![array_ty.clone()]);
    let sum_ty = Type::Sum(vec![vec![array_ty.clone()], vec![Type::Int]]);
    let shared_array = || {
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        )
    };

    // RecordNew stores a borrowed alias (retains it) and the record escapes through Return.
    let mut callee = B::new("borrow_record_new_return", record_ty.clone());
    let a = callee.param("a", shared_array());
    let c_entry = callee.f.entry;
    let record_facts = base_facts(record_ty.clone(), Repr::InlineAggregate);
    let record = callee.alloc("record", record_facts.clone());
    callee.emit(c_entry, Some(record), InstOp::RecordNew { fields: vec![a] });
    callee.ret(c_entry, record);
    let mut caller = B::new("borrow_record_new_return_caller", Type::Int);
    let ca = caller.param("x", shared_array());
    let entry = caller.f.entry;
    let call_result = caller.alloc("call_result", record_facts);
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(call_result),
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_record_new_return"),
            args: vec![ca],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca],
        Some(call_result),
        vec![Convention::Borrowed],
        Convention::ReferenceCounted,
    );
    assert_module_rejected(
        &module,
        &["borrowed/region argument 0", "RecordNew", "Return"],
    );

    // ArrayFromList stores a borrowed alias and the array escapes through Return.
    let mut callee = B::new("borrow_from_list_return", outer_ty.clone());
    let a = callee.param("a", shared_array());
    let c_entry = callee.f.entry;
    let list_op = InstOp::ArrayFromList { elems: vec![a] };
    let list_facts = result_facts(
        &list_op,
        outer_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(1),
        }],
    );
    let list = callee.alloc("list", list_facts.clone());
    callee.emit(c_entry, Some(list), list_op);
    callee.ret(c_entry, list);
    let mut caller = B::new("borrow_from_list_return_caller", Type::Int);
    let ca = caller.param("x", shared_array());
    let entry = caller.f.entry;
    let call_result = caller.alloc("call_result", list_facts);
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(call_result),
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_from_list_return"),
            args: vec![ca],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca],
        Some(call_result),
        vec![Convention::Borrowed],
        Convention::ReferenceCounted,
    );
    assert_module_rejected(&module, &["ArrayFromList", "Return"]);

    // EnumNew stores a borrowed alias.
    let mut callee = B::new("borrow_enum_new", Type::Int);
    let a = callee.param("a", shared_array());
    let c_entry = callee.f.entry;
    let sum_facts = base_facts(sum_ty.clone(), Repr::Ref);
    let sum = callee.alloc("sum", sum_facts);
    callee.emit(
        c_entry,
        Some(sum),
        InstOp::EnumNew {
            variant: 0,
            fields: vec![a],
        },
    );
    let zero = callee.c_int(c_entry, 0);
    callee.ret(c_entry, zero);
    let mut caller = B::new("borrow_enum_new_caller", Type::Int);
    let ca = caller.param("x", shared_array());
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_enum_new"),
            args: vec![ca],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca],
        None,
        vec![Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(&module, &["EnumNew"]);

    // ArrayRepeat retains its repeated borrowed value.
    let mut callee = B::new("borrow_array_repeat", Type::Int);
    let a = callee.param("a", shared_array());
    let c_entry = callee.f.entry;
    let one = callee.c_int(c_entry, 1);
    let _repeated = callee.array_repeat(c_entry, a, one, array_ty.clone(), layout.clone());
    let zero = callee.c_int(c_entry, 0);
    callee.ret(c_entry, zero);
    let mut caller = B::new("borrow_array_repeat_caller", Type::Int);
    let ca = caller.param("x", shared_array());
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_array_repeat"),
            args: vec![ca],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca],
        None,
        vec![Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(&module, &["ArrayRepeat"]);

    // ArraySetCopy copies its array (reading and retaining nested elements).
    let mut callee = B::new("borrow_array_set_copy_array", Type::Int);
    let a = callee.param("a", shared_array());
    let c_entry = callee.f.entry;
    let zero = callee.c_int(c_entry, 0);
    let len = callee.array_len(c_entry, a);
    let bounds = callee.bin(c_entry, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let fail = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        c_entry,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(fail, Vec::new()),
    );
    let nine = callee.c_int(pass, 9);
    let copy_op = InstOp::ArraySetCopy {
        array: a,
        index: zero,
        value: nine,
        bounds_guard: bounds,
    };
    let copy_facts = result_facts(
        &copy_op,
        array_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    let copied = callee.alloc("copied", copy_facts);
    callee.emit(pass, Some(copied), copy_op);
    let result_zero = callee.c_int(pass, 0);
    callee.ret(pass, result_zero);
    let mut caller = B::new("borrow_array_set_copy_array_caller", Type::Int);
    let ca = caller.param("x", shared_array());
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_array_set_copy_array"),
            args: vec![ca],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca],
        None,
        vec![Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(&module, &["ArraySetCopy array"]);

    // ArraySetCopy retains its stored borrowed value.
    let mut callee = B::new("borrow_array_set_copy_value", Type::Int);
    let a = callee.param("a", shared_array());
    let target = callee.param(
        "target",
        array_facts(
            array_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let c_entry = callee.f.entry;
    let zero = callee.c_int(c_entry, 0);
    let len = callee.array_len(c_entry, target);
    let bounds = callee.bin(c_entry, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let fail = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        c_entry,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(fail, Vec::new()),
    );
    let copy_op = InstOp::ArraySetCopy {
        array: target,
        index: zero,
        value: a,
        bounds_guard: bounds,
    };
    let copy_facts = result_facts(
        &copy_op,
        outer_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    let copied = callee.alloc("copied", copy_facts);
    callee.emit(pass, Some(copied), copy_op);
    let result_zero = callee.c_int(pass, 0);
    callee.ret(pass, result_zero);
    let mut caller = B::new("borrow_array_set_copy_value_caller", Type::Int);
    let ca = caller.param("x", shared_array());
    let target = caller.param(
        "target",
        array_facts(
            array_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_array_set_copy_value"),
            args: vec![ca, target],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca, target],
        None,
        vec![Convention::Borrowed, Convention::ReferenceCounted],
        Convention::Value,
    );
    assert_module_rejected(&module, &["ArraySetCopy value"]);

    // ArraySetUnique retains its stored borrowed value.
    let mut callee = B::new("borrow_array_set_unique_value", Type::Int);
    let a = callee.param("a", shared_array());
    let target = callee.param(
        "target",
        array_facts(
            array_ty.clone(),
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let c_entry = callee.f.entry;
    let zero = callee.c_int(c_entry, 0);
    let len = callee.array_len(c_entry, target);
    let bounds = callee.bin(c_entry, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let fail = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        c_entry,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(fail, Vec::new()),
    );
    let set_op = InstOp::ArraySetUnique {
        array: target,
        index: zero,
        value: a,
        bounds_guard: bounds,
        unique_guard: None,
    };
    let set_facts = result_facts(
        &set_op,
        outer_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    let set = callee.alloc("set", set_facts);
    callee.emit(pass, Some(set), set_op);
    let result_zero = callee.c_int(pass, 0);
    callee.ret(pass, result_zero);
    let mut caller = B::new("borrow_array_set_unique_value_caller", Type::Int);
    let ca = caller.param("x", shared_array());
    let target = caller.param(
        "target",
        array_facts(
            array_ty.clone(),
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_array_set_unique_value"),
            args: vec![ca, target],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca, target],
        None,
        vec![Convention::Borrowed, Convention::ReferenceCounted],
        Convention::Value,
    );
    assert_module_rejected(&module, &["ArraySetUnique value"]);

    // Owning RecordGet extraction retains the borrowed field.
    let mut callee = B::new("borrow_record_get_owning", Type::Int);
    let mut record_param_facts = base_facts(record_ty.clone(), Repr::InlineAggregate);
    record_param_facts.ownership = Some(Ownership::Shared);
    let r = callee.param("r", record_param_facts.clone());
    let c_entry = callee.f.entry;
    let field_facts = array_facts(
        Type::Int,
        Some(Ownership::Unique),
        layout.clone(),
        Vec::new(),
    );
    let field = callee.alloc("field", field_facts);
    callee.emit(
        c_entry,
        Some(field),
        InstOp::RecordGet { base: r, index: 0 },
    );
    let zero = callee.c_int(c_entry, 0);
    callee.ret(c_entry, zero);
    let mut caller = B::new("borrow_record_get_owning_caller", Type::Int);
    let cr = caller.param("r", record_param_facts);
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_record_get_owning"),
            args: vec![cr],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![cr],
        None,
        vec![Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(&module, &["owning RecordGet extraction"]);

    // Owning EnumField extraction retains the borrowed field.
    let mut callee = B::new("borrow_enum_field_owning", Type::Int);
    let mut sum_param_facts = base_facts(sum_ty.clone(), Repr::Ref);
    sum_param_facts.ownership = Some(Ownership::Shared);
    let sum_param = callee.param("s", sum_param_facts.clone());
    let c_entry = callee.f.entry;
    let field_facts = array_facts(
        Type::Int,
        Some(Ownership::Owned),
        layout.clone(),
        Vec::new(),
    );
    let field = callee.alloc("field", field_facts);
    callee.emit(
        c_entry,
        Some(field),
        InstOp::EnumField {
            value: sum_param,
            variant: 0,
            index: 0,
        },
    );
    let zero = callee.c_int(c_entry, 0);
    callee.ret(c_entry, zero);
    let mut caller = B::new("borrow_enum_field_owning_caller", Type::Int);
    let cs = caller.param("s", sum_param_facts);
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_enum_field_owning"),
            args: vec![cs],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![cs],
        None,
        vec![Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(&module, &["owning EnumField extraction"]);

    // Owning ArrayGet extraction retains the borrowed element.
    let mut callee = B::new("borrow_array_get_owning", Type::Int);
    let a = callee.param(
        "a",
        array_facts(
            array_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let c_entry = callee.f.entry;
    let zero = callee.c_int(c_entry, 0);
    let len = callee.array_len(c_entry, a);
    let bounds = callee.bin(c_entry, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let fail = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        c_entry,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(fail, Vec::new()),
    );
    let get_op = InstOp::ArrayGet {
        array: a,
        index: zero,
        guard: bounds,
    };
    let elem_facts = result_facts(
        &get_op,
        array_ty.clone(),
        Repr::Ref,
        Some(Ownership::Shared),
        Some(layout.clone()),
        Vec::new(),
    );
    let elem = callee.alloc("elem", elem_facts);
    callee.emit(pass, Some(elem), get_op);
    let result_zero = callee.c_int(pass, 0);
    callee.ret(pass, result_zero);
    let mut caller = B::new("borrow_array_get_owning_caller", Type::Int);
    let ca = caller.param(
        "x",
        array_facts(
            array_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_array_get_owning"),
            args: vec![ca],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca],
        None,
        vec![Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(&module, &["owning ArrayGet extraction"]);

    // Owning ArrayGetProven extraction retains the borrowed element.
    let mut callee = B::new("borrow_array_get_proven_owning", Type::Int);
    let a = callee.param(
        "a",
        array_facts(
            array_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(1),
            }],
        ),
    );
    let c_entry = callee.f.entry;
    let mut index_facts = int_facts();
    index_facts.range = Some(IntRange { lo: 0, hi: 0 });
    let index = callee.alloc("index", index_facts);
    callee.emit(c_entry, Some(index), InstOp::Const(Const::Int(0)));
    let get_op = InstOp::ArrayGetProven { array: a, index };
    let elem_facts = result_facts(
        &get_op,
        array_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    let elem = callee.alloc("elem", elem_facts);
    callee.emit(c_entry, Some(elem), get_op);
    let zero = callee.c_int(c_entry, 0);
    callee.ret(c_entry, zero);
    let mut caller = B::new("borrow_array_get_proven_owning_caller", Type::Int);
    let ca = caller.param(
        "x",
        array_facts(
            array_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_array_get_proven_owning"),
            args: vec![ca],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca],
        None,
        vec![Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(&module, &["owning ArrayGet extraction"]);

    // Fail escapes a borrowed error alias.
    let mut callee = B::new("borrow_fail_alias", Type::Int);
    let mut error_facts = base_facts(Type::Error, Repr::Ref);
    error_facts.ownership = Some(Ownership::Shared);
    let error = callee.param("e", error_facts.clone());
    let c_entry = callee.f.entry;
    let order = callee.token();
    callee.term(c_entry, Terminator::Fail { error, order });
    let mut caller = B::new("borrow_fail_alias_caller", Type::Int);
    let ce = caller.param("e", error_facts);
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_fail_alias"),
            args: vec![ce],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ce],
        None,
        vec![Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(&module, &["Fail"]);

    // Region convention applies the same read-only container rejection.
    let mut callee = B::new("region_record_new", Type::Int);
    let region = callee
        .f
        .add_region(SmolStr::from("callee_region"), RegionKind::Function);
    let a = callee.param("a", shared_array());
    let c_entry = callee.f.entry;
    let sum_facts = base_facts(sum_ty.clone(), Repr::Ref);
    let sum = callee.alloc("sum", sum_facts);
    callee.emit(
        c_entry,
        Some(sum),
        InstOp::EnumNew {
            variant: 0,
            fields: vec![a],
        },
    );
    let zero = callee.c_int(c_entry, 0);
    callee.ret(c_entry, zero);
    let mut caller = B::new("region_record_new_caller", Type::Int);
    let ca = caller.param("x", shared_array());
    let entry = caller.f.entry;
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("region_record_new"),
            args: vec![ca],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![ca],
        None,
        vec![Convention::Region(region)],
        Convention::Value,
    );
    assert_module_rejected(&module, &["borrowed/region argument 0", "EnumNew"]);

    // Read-only uses of a borrowed record (branch forwarding, non-owning extraction, length)
    // remain valid and execute identically in emitted C and the reference evaluator.
    let good_record_ty = Type::Record(vec![array_ty.clone(), Type::Int]);
    let mut good_param_facts = base_facts(good_record_ty.clone(), Repr::InlineAggregate);
    good_param_facts.ownership = Some(Ownership::Shared);
    let mut callee = B::new("borrow_readonly_ok", Type::Int);
    let r = callee.param("r", good_param_facts.clone());
    let c_entry = callee.f.entry;
    let after = callee.block("after");
    let p = callee.block_param(after, "p", good_param_facts.clone());
    callee.br(c_entry, after, vec![r]);
    let field_op = InstOp::RecordGet { base: p, index: 0 };
    let field_facts = result_facts(
        &field_op,
        array_ty.clone(),
        Repr::Ref,
        Some(Ownership::Borrowed),
        Some(layout.clone()),
        Vec::new(),
    );
    let field = callee.alloc("field", field_facts);
    callee.emit(after, Some(field), field_op);
    let len = callee.array_len(after, field);
    callee.ret(after, len);
    let mut caller = B::new("borrow_readonly_ok_caller", Type::Int);
    let cr = caller.param("r", good_param_facts);
    let entry = caller.f.entry;
    let len_slot = caller.alloc("len_slot", int_facts());
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(len_slot),
        InstOp::DirectCall {
            callee: SmolStr::from("borrow_readonly_ok"),
            args: vec![cr],
        },
    );
    caller.ret(entry, len_slot);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![cr],
        Some(len_slot),
        vec![Convention::Borrowed],
        Convention::Value,
    );
    verify_materialized_module(&module).expect("read-only borrowed uses verify");
    emit_low_module(&module).expect("read-only borrowed uses emit C");
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[EvalValue::Record(vec![
            int_array([1, 2, 3]),
            EvalValue::Int(7),
        ])],
        10_000,
        "borrow_readonly_ok",
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(3));
}

#[test]
fn direct_call_contract_refuses_unique_transfers_through_branch_and_conversion_aliases_low_ssa_c() {
    let layout = ArrayElementLayout::Word;
    let unique_array = || {
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        )
    };

    let mut callee = B::new("unique_drop_one", Type::Int);
    let a = callee.param("a", unique_array());
    let entry = callee.f.entry;
    callee.emit(entry, None, InstOp::Drop { value: a });
    let zero = callee.c_int(entry, 0);
    callee.ret(entry, zero);

    // Branching a token into a block parameter and transferring the parameter must still reject
    // a later use of the original value.
    let mut caller = B::new("unique_branch_post_use", Type::Int);
    let a = caller.param("a", unique_array());
    let entry = caller.f.entry;
    let after = caller.block("after");
    let p = caller.block_param(after, "p", unique_array());
    caller.br(entry, after, vec![a]);
    let call_index = caller.f.blocks[after].insts.len();
    caller.emit(
        after,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("unique_drop_one"),
            args: vec![p],
        },
    );
    let len = caller.array_len(after, a);
    caller.ret(after, len);
    let module = manual_call_module(
        callee.f.clone(),
        caller.f,
        after,
        call_index,
        vec![p],
        None,
        vec![Convention::Unique],
        Convention::Value,
    );
    assert_module_rejected(&module, &["unique call transfer is followed by a use"]);

    // Branching the same token into two block parameters and transferring both is a duplicate
    // transfer even though the two argument ValueIds differ.
    let mut callee_two = B::new("unique_drop_two", Type::Int);
    let ca = callee_two.param("a", unique_array());
    let cb = callee_two.param("b", unique_array());
    let centry = callee_two.f.entry;
    callee_two.emit(centry, None, InstOp::Drop { value: ca });
    callee_two.emit(centry, None, InstOp::Drop { value: cb });
    let zero = callee_two.c_int(centry, 0);
    callee_two.ret(centry, zero);
    let mut caller = B::new("unique_duplicate_branch_args", Type::Int);
    let a = caller.param("a", unique_array());
    let entry = caller.f.entry;
    let after = caller.block("after");
    let p = caller.block_param(after, "p", unique_array());
    let q = caller.block_param(after, "q", unique_array());
    caller.br(entry, after, vec![a, a]);
    let call_index = caller.f.blocks[after].insts.len();
    caller.emit(
        after,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("unique_drop_two"),
            args: vec![p, q],
        },
    );
    let zero = caller.c_int(after, 0);
    caller.ret(after, zero);
    let module = manual_call_module(
        callee_two.f,
        caller.f,
        after,
        call_index,
        vec![p, q],
        None,
        vec![Convention::Unique, Convention::Unique],
        Convention::Value,
    );
    assert_module_rejected(&module, &["transfers argument value", "more than once"]);

    // Transferring a ReprConvert result must reject a later use of the conversion source.
    let mut caller = B::new("unique_reverse_conversion", Type::Int);
    let a = caller.param("a", unique_array());
    let entry = caller.f.entry;
    let mut converted_facts = caller.f.values[a].facts.clone();
    converted_facts.repr = Repr::Box;
    converted_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("test-box"),
        sources: vec![a],
    };
    let converted = caller.alloc("converted", converted_facts);
    caller.emit(
        entry,
        Some(converted),
        InstOp::ReprConvert {
            value: a,
            to: Repr::Box,
            kind: ConversionKind::Box,
        },
    );
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("unique_drop_one"),
            args: vec![converted],
        },
    );
    let len = caller.array_len(entry, a);
    caller.ret(entry, len);
    let module = manual_call_module(
        callee.f.clone(),
        caller.f,
        entry,
        call_index,
        vec![converted],
        None,
        vec![Convention::Unique],
        Convention::Value,
    );
    assert_module_rejected(&module, &["unique call transfer is followed by a use"]);

    // A valid branch forwarding with a Unique transfer and no post-transfer use verifies and
    // executes identically in emitted C and the convention-aware evaluator.
    let mut caller = B::new("unique_branch_valid", Type::Int);
    let a = caller.param("a", unique_array());
    let entry = caller.f.entry;
    let after = caller.block("after");
    let p = caller.block_param(after, "p", unique_array());
    caller.br(entry, after, vec![a]);
    let call_index = caller.f.blocks[after].insts.len();
    caller.emit(
        after,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("unique_drop_one"),
            args: vec![p],
        },
    );
    let zero = caller.c_int(after, 0);
    caller.ret(after, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        after,
        call_index,
        vec![p],
        None,
        vec![Convention::Unique],
        Convention::Value,
    );
    verify_materialized_module(&module).expect("valid branch-forwarded unique transfer verifies");
    let c_module = emit_low_module(&module).expect("valid branch-forwarded unique transfer emits");
    assert_eq!(c_module.stats.functions[0].call_boundary_copies, 0);
    assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[int_array([1, 2, 3])],
        10_000,
        "unique_branch_valid",
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(0));
}

#[test]
fn direct_call_contract_checks_resultless_heap_results_low_ssa_c() {
    let layout = ArrayElementLayout::Word;

    // Heap-bearing results cannot be discarded by a resultless Value or Unique call.
    let array_ty = Type::Array(Box::new(Type::Int));
    let mut heap_callee = B::new("resultless_heap_callee", array_ty.clone());
    let entry = heap_callee.f.entry;
    let zero = heap_callee.c_int(entry, 0);
    let one = heap_callee.c_int(entry, 1);
    let array = heap_callee.array_repeat(entry, zero, one, Type::Int, layout);
    heap_callee.ret(entry, array);
    for convention in [Convention::Value, Convention::Unique] {
        let mut caller = B::new("resultless_heap_caller", Type::Int);
        let entry = caller.f.entry;
        let call_index = caller.f.blocks[entry].insts.len();
        caller.emit(
            entry,
            None,
            InstOp::DirectCall {
                callee: SmolStr::from("resultless_heap_callee"),
                args: Vec::new(),
            },
        );
        let result = caller.c_int(entry, 0);
        caller.ret(entry, result);
        let module = manual_call_module(
            heap_callee.f.clone(),
            caller.f,
            entry,
            call_index,
            Vec::new(),
            None,
            Vec::new(),
            convention,
        );
        assert_module_rejected(
            &module,
            &[if convention == Convention::Value {
                "resultless call with value convention cannot discard heap-bearing"
            } else {
                "resultless call with unique convention cannot discard heap-bearing"
            }],
        );
    }

    // Scalar resultless Value/Unique calls remain valid.
    let mut scalar_callee = B::new("resultless_scalar_callee", Type::Int);
    let entry = scalar_callee.f.entry;
    let seven = scalar_callee.c_int(entry, 7);
    scalar_callee.ret(entry, seven);
    for convention in [Convention::Value, Convention::Unique] {
        let mut caller = B::new("resultless_scalar_caller", Type::Int);
        let entry = caller.f.entry;
        let call_index = caller.f.blocks[entry].insts.len();
        caller.emit(
            entry,
            None,
            InstOp::DirectCall {
                callee: SmolStr::from("resultless_scalar_callee"),
                args: Vec::new(),
            },
        );
        let result = caller.c_int(entry, 42);
        caller.ret(entry, result);
        let module = manual_call_module(
            scalar_callee.f.clone(),
            caller.f,
            entry,
            call_index,
            Vec::new(),
            None,
            Vec::new(),
            convention,
        );
        verify_materialized_module(&module).expect("scalar resultless call verifies");
        let c_module = emit_low_module(&module).expect("scalar resultless call emits C");
        assert_eq!(c_module.stats.functions[0].direct_calls, 1);
        assert_eq!(c_module.stats.functions[0].call_boundary_copies, 0);
        let label = if convention == Convention::Value {
            "resultless_scalar_value"
        } else {
            "resultless_scalar_unique"
        };
        let output = assert_low_module_matches_eval(&module, 0, &[], 10_000, label);
        assert_eq!(parse_returned_value(&output), EvalValue::Int(42));
    }

    // Inline aggregate resultless Value/Unique calls remain valid.
    let inline_ty = Type::Record(vec![Type::Int, Type::Int]);
    let mut inline_callee = B::new("resultless_inline_callee", inline_ty.clone());
    let entry = inline_callee.f.entry;
    let first = inline_callee.c_int(entry, 1);
    let second = inline_callee.c_int(entry, 2);
    let inline_facts = base_facts(inline_ty.clone(), Repr::InlineAggregate);
    let inline = inline_callee.alloc("inline", inline_facts);
    inline_callee.emit(
        entry,
        Some(inline),
        InstOp::RecordNew {
            fields: vec![first, second],
        },
    );
    inline_callee.ret(entry, inline);
    for convention in [Convention::Value, Convention::Unique] {
        let mut caller = B::new("resultless_inline_caller", Type::Int);
        let entry = caller.f.entry;
        let call_index = caller.f.blocks[entry].insts.len();
        caller.emit(
            entry,
            None,
            InstOp::DirectCall {
                callee: SmolStr::from("resultless_inline_callee"),
                args: Vec::new(),
            },
        );
        let result = caller.c_int(entry, 0);
        caller.ret(entry, result);
        let module = manual_call_module(
            inline_callee.f.clone(),
            caller.f,
            entry,
            call_index,
            Vec::new(),
            None,
            Vec::new(),
            convention,
        );
        verify_materialized_module(&module).expect("inline resultless call verifies");
        let label = if convention == Convention::Value {
            "resultless_inline_value"
        } else {
            "resultless_inline_unique"
        };
        let output = assert_low_module_matches_eval(&module, 0, &[], 10_000, label);
        assert_eq!(parse_returned_value(&output), EvalValue::Int(0));
    }
}

#[test]
fn direct_call_boundary_copy_record_sum_and_string_low_ssa_c() {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));
    let record_ty = Type::Record(vec![array_ty.clone(), Type::Int]);
    let sum_ty = Type::Sum(vec![vec![array_ty.clone()], vec![Type::Int]]);

    let build_record_module = |convention: Convention| -> MaterializedModule {
        let mut callee = B::new("record_copy_callee", array_ty.clone());
        let mut record_param_facts = base_facts(record_ty.clone(), Repr::InlineAggregate);
        record_param_facts.ownership = Some(Ownership::Unique);
        let r = callee.param("r", record_param_facts.clone());
        let centry = callee.f.entry;
        let field_op = InstOp::RecordGet { base: r, index: 0 };
        let field_facts = result_facts(
            &field_op,
            array_ty.clone(),
            Repr::Ref,
            Some(Ownership::Unique),
            Some(layout.clone()),
            Vec::new(),
        );
        let field = callee.alloc("field", field_facts);
        callee.emit(centry, Some(field), field_op);
        callee.ret(centry, field);

        let mut caller = B::new("record_copy_caller", array_ty.clone());
        let r = caller.param("r", record_param_facts);
        let entry = caller.f.entry;
        let call_result_facts = array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        );
        let call_result = caller.alloc("call_result", call_result_facts);
        let call_index = caller.f.blocks[entry].insts.len();
        caller.emit(
            entry,
            Some(call_result),
            InstOp::DirectCall {
                callee: SmolStr::from("record_copy_callee"),
                args: vec![r],
            },
        );
        let field_op = InstOp::RecordGet { base: r, index: 0 };
        let field_facts = result_facts(
            &field_op,
            array_ty.clone(),
            Repr::Ref,
            Some(Ownership::Borrowed),
            Some(layout.clone()),
            Vec::new(),
        );
        let field = caller.alloc("field", field_facts);
        caller.emit(entry, Some(field), field_op);
        let probe_op = InstOp::OwnershipUnique { value: field };
        let probe = caller.alloc(
            "probe",
            result_facts(
                &probe_op,
                Type::Bool,
                Repr::Scalar(Scalar::I32),
                None,
                None,
                Vec::new(),
            ),
        );
        caller.emit(entry, Some(probe), probe_op);
        let good = caller.block("good");
        let bad = caller.defect_block("owner_lost", DefectKind::OwnershipViolation);
        caller.guard_br(
            entry,
            probe,
            Branch::new(good, Vec::new()),
            Branch::new(bad, Vec::new()),
        );
        caller.ret(good, field);
        manual_call_module(
            callee.f,
            caller.f,
            entry,
            call_index,
            vec![r],
            Some(call_result),
            vec![convention],
            Convention::ReferenceCounted,
        )
    };

    let build_sum_module = |convention: Convention| -> MaterializedModule {
        let mut callee = B::new("sum_copy_callee", array_ty.clone());
        let mut sum_param_facts = base_facts(sum_ty.clone(), Repr::Ref);
        sum_param_facts.ownership = Some(Ownership::Unique);
        let s = callee.param("s", sum_param_facts.clone());
        let centry = callee.f.entry;
        let field_op = InstOp::EnumField {
            value: s,
            variant: 0,
            index: 0,
        };
        let field_facts = result_facts(
            &field_op,
            array_ty.clone(),
            Repr::Ref,
            Some(Ownership::Unique),
            Some(layout.clone()),
            Vec::new(),
        );
        let field = callee.alloc("field", field_facts);
        callee.emit(centry, Some(field), field_op);
        callee.ret(centry, field);

        let mut caller = B::new("sum_copy_caller", array_ty.clone());
        let s = caller.param("s", sum_param_facts);
        let entry = caller.f.entry;
        let call_result_facts = array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        );
        let call_result = caller.alloc("call_result", call_result_facts);
        let call_index = caller.f.blocks[entry].insts.len();
        caller.emit(
            entry,
            Some(call_result),
            InstOp::DirectCall {
                callee: SmolStr::from("sum_copy_callee"),
                args: vec![s],
            },
        );
        let field_op = InstOp::EnumField {
            value: s,
            variant: 0,
            index: 0,
        };
        let field_facts = result_facts(
            &field_op,
            array_ty.clone(),
            Repr::Ref,
            Some(Ownership::Borrowed),
            Some(layout.clone()),
            Vec::new(),
        );
        let field = caller.alloc("field", field_facts);
        caller.emit(entry, Some(field), field_op);
        let probe_op = InstOp::OwnershipUnique { value: field };
        let probe = caller.alloc(
            "probe",
            result_facts(
                &probe_op,
                Type::Bool,
                Repr::Scalar(Scalar::I32),
                None,
                None,
                Vec::new(),
            ),
        );
        caller.emit(entry, Some(probe), probe_op);
        let good = caller.block("good");
        let bad = caller.defect_block("owner_lost", DefectKind::OwnershipViolation);
        caller.guard_br(
            entry,
            probe,
            Branch::new(good, Vec::new()),
            Branch::new(bad, Vec::new()),
        );
        caller.ret(good, field);
        manual_call_module(
            callee.f,
            caller.f,
            entry,
            call_index,
            vec![s],
            Some(call_result),
            vec![convention],
            Convention::ReferenceCounted,
        )
    };

    let build_string_module = |convention: Convention| -> MaterializedModule {
        let mut callee = B::new("string_copy_callee", Type::String);
        let s = callee.param("s", string_facts());
        let centry = callee.f.entry;
        let suffix_facts = base_facts(Type::String, Repr::Ref);
        let suffix = callee.alloc("suffix", suffix_facts);
        callee.emit(
            centry,
            Some(suffix),
            InstOp::Const(Const::String(SmolStr::from("!"))),
        );
        let append_op = InstOp::StringAppend {
            lhs: s,
            rhs: suffix,
        };
        let append_facts = result_facts(
            &append_op,
            Type::String,
            Repr::Ref,
            Some(Ownership::Unique),
            None,
            Vec::new(),
        );
        let appended = callee.alloc("appended", append_facts);
        callee.emit(centry, Some(appended), append_op);
        callee.ret(centry, appended);

        let pair_ty = Type::Record(vec![Type::String, Type::String]);
        let mut caller = B::new("string_copy_caller", pair_ty.clone());
        let orig = caller.param("orig", string_facts());
        let entry = caller.f.entry;
        let mut result_facts = string_facts();
        result_facts.ownership = Some(Ownership::Unique);
        let result = caller.alloc("result", result_facts);
        let call_index = caller.f.blocks[entry].insts.len();
        caller.emit(
            entry,
            Some(result),
            InstOp::DirectCall {
                callee: SmolStr::from("string_copy_callee"),
                args: vec![orig],
            },
        );
        let pair_facts = base_facts(pair_ty, Repr::InlineAggregate);
        let pair = caller.alloc("pair", pair_facts);
        caller.emit(
            entry,
            Some(pair),
            InstOp::RecordNew {
                fields: vec![result, orig],
            },
        );
        caller.ret(entry, pair);
        manual_call_module(
            callee.f,
            caller.f,
            entry,
            call_index,
            vec![orig],
            Some(result),
            vec![convention],
            Convention::Unique,
        )
    };

    for (convention, label) in [
        (Convention::ReferenceCounted, "rc"),
        (Convention::Deopt, "deopt"),
    ] {
        let module = build_record_module(convention);
        verify_materialized_module(&module).expect("record boundary copy module verifies");
        let c_module = emit_low_module(&module).expect("record boundary copy module emits C");
        assert_eq!(c_module.stats.functions[0].call_boundary_copies, 1);
        assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
        let output = assert_low_module_matches_eval(
            &module,
            0,
            &[nested_record_with_array(&[1, 2, 3], 7)],
            10_000,
            &format!("record_copy_{label}"),
        );
        assert_eq!(
            parse_returned_value(&output),
            int_array([1, 2, 3]),
            "record boundary copy ({label}) must isolate the callee owning extraction"
        );

        let module = build_sum_module(convention);
        verify_materialized_module(&module).expect("sum boundary copy module verifies");
        let c_module = emit_low_module(&module).expect("sum boundary copy module emits C");
        assert_eq!(c_module.stats.functions[0].call_boundary_copies, 1);
        assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
        let output = assert_low_module_matches_eval(
            &module,
            0,
            &[EvalValue::Sum {
                variant: 0,
                fields: vec![int_array([1, 2, 3])],
            }],
            10_000,
            &format!("sum_copy_{label}"),
        );
        assert_eq!(
            parse_returned_value(&output),
            int_array([1, 2, 3]),
            "sum boundary copy ({label}) must isolate the callee owning extraction"
        );

        let module = build_string_module(convention);
        verify_materialized_module(&module).expect("string boundary copy module verifies");
        let c_module = emit_low_module(&module).expect("string boundary copy module emits C");
        assert_eq!(c_module.stats.functions[0].call_boundary_copies, 1);
        assert_eq!(c_module.stats.functions[0].loop_call_boundary_copies, 0);
        let output = assert_low_module_matches_eval(
            &module,
            0,
            &[EvalValue::String("abc".to_owned())],
            10_000,
            &format!("string_copy_{label}"),
        );
        assert_eq!(
            parse_returned_value(&output),
            EvalValue::Record(vec![
                EvalValue::String("abc!".to_owned()),
                EvalValue::String("abc".to_owned()),
            ]),
            "string boundary copy ({label}) must return the appended copy and keep the original"
        );
    }
}

#[test]
fn direct_call_loop_boundary_copy_stats_low_ssa_c() {
    let layout = ArrayElementLayout::Word;
    let mut callee = B::new("loop_copy_callee", Type::Int);
    let a = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let len = callee.array_len(centry, a);
    callee.ret(centry, len);

    let mut caller = B::new("loop_copy_caller", Type::Int);
    let arr = caller.param(
        "arr",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    let one = caller.c_int(entry, 1);
    let header = caller.block("header");
    let header_n = caller.block_param(header, "n", int_facts());
    caller.br(entry, header, vec![one]);
    let cond = caller.bin(header, BinaryOp::Gt, header_n, zero);
    let body = caller.block("body");
    let exit = caller.block("exit");
    caller.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, Vec::new()),
        },
    );
    let next = caller.bin(body, BinaryOp::Sub, header_n, one);
    let call_index = caller.f.blocks[body].insts.len();
    caller.emit(
        body,
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("loop_copy_callee"),
            args: vec![arr],
        },
    );
    caller.br(body, header, vec![next]);
    caller.ret(exit, zero);
    let module = manual_call_module(
        callee.f,
        caller.f,
        body,
        call_index,
        vec![arr],
        None,
        vec![Convention::ReferenceCounted],
        Convention::Value,
    );
    verify_materialized_module(&module).expect("loop boundary copy module verifies");
    let c_module = emit_low_module(&module).expect("loop boundary copy module emits C");
    let stats = c_module.stats.functions[0];
    assert_eq!(stats.direct_calls, 1);
    assert_eq!(stats.loop_direct_calls, 1);
    assert_eq!(stats.call_boundary_copies, 1);
    assert_eq!(stats.loop_call_boundary_copies, 1);
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[int_array([1, 2, 3])],
        10_000,
        "loop_boundary_copy",
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(0));
}

#[test]
fn recursive_region_frame_reset_low_ssa_c_matches_evaluator() {
    let layout = ArrayElementLayout::Word;
    let mut rec = B::new("recursive_region", Type::Int);
    let region = rec
        .f
        .add_region(SmolStr::from("recursive_frame"), RegionKind::Function);
    let n = rec.param("n", int_facts());
    let entry = rec.f.entry;
    let zero = rec.c_int(entry, 0);
    let one = rec.c_int(entry, 1);
    let two = rec.c_int(entry, 2);
    let arr = rec.array_repeat(entry, zero, two, Type::Int, layout.clone());
    rec.f.values[arr].facts.repr = Repr::Region;
    rec.f.values[arr].facts.region = Some(region);
    let cond = rec.bin(entry, BinaryOp::Gt, n, zero);
    let recurse_block = rec.block("recurse");
    let base_block = rec.block("base");
    rec.term(
        entry,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(recurse_block, Vec::new()),
            else_branch: Branch::new(base_block, Vec::new()),
        },
    );
    let n1 = rec.bin(recurse_block, BinaryOp::Sub, n, one);
    let result = rec.alloc("call_result", int_facts());
    let call_index = rec.f.blocks[recurse_block].insts.len();
    rec.emit(
        recurse_block,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("recursive_region"),
            args: vec![n1],
        },
    );
    let len = rec.array_len(recurse_block, arr);
    let total = rec.bin(recurse_block, BinaryOp::Add, len, result);
    rec.emit(recurse_block, None, InstOp::RegionReset { region });
    rec.ret(recurse_block, total);
    let base_len = rec.array_len(base_block, arr);
    rec.emit(base_block, None, InstOp::RegionReset { region });
    rec.ret(base_block, base_len);
    let rec_m = manual_materialized(rec.f);
    let module = MaterializedModule {
        functions: vec![rec_m],
        calls: vec![MaterializedCall {
            site: 0,
            caller: 0,
            callee: 0,
            block: recurse_block,
            instruction: call_index,
            args: vec![n1],
            result: Some(result),
            plan_result_slot: None,
            arg_conventions: vec![Convention::Value],
            result_convention: Some(Convention::Value),
            may_fail: ConstraintState::Known(false),
            may_suspend: ConstraintState::Known(false),
            host_interaction: false,
            specialization: CallSpecialization::None,
            fallback: Some(FallbackPlan::rc(
                FallbackReason::simple(FallbackCode::CallConvention),
                Vec::new(),
            )),
        }],
        stats: Default::default(),
    };
    verify_materialized_module(&module).expect("recursive region module verifies");
    let c_module = emit_low_module(&module).expect("recursive region module emits");
    assert!(c_module.stats.functions[0].region_resets >= 2);
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[EvalValue::Int(2)],
        100_000,
        "recursive_region_frame",
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(6));

    // Mutual recursion re-enters f while an outer f frame still holds its region array.
    let mut f = B::new("mutual_region_f", Type::Int);
    let f_region =
        f.f.add_region(SmolStr::from("mutual_frame_f"), RegionKind::Function);
    let fn_param = f.param("n", int_facts());
    let f_entry = f.f.entry;
    let f_zero = f.c_int(f_entry, 0);
    let f_one = f.c_int(f_entry, 1);
    let f_two = f.c_int(f_entry, 2);
    let f_arr = f.array_repeat(f_entry, f_zero, f_two, Type::Int, layout.clone());
    f.f.values[f_arr].facts.repr = Repr::Region;
    f.f.values[f_arr].facts.region = Some(f_region);
    let f_cond = f.bin(f_entry, BinaryOp::Gt, fn_param, f_zero);
    let f_recurse = f.block("recurse");
    let f_base = f.block("base");
    f.term(
        f_entry,
        Terminator::CondBr {
            cond: f_cond,
            then_branch: Branch::new(f_recurse, Vec::new()),
            else_branch: Branch::new(f_base, Vec::new()),
        },
    );
    let fn1 = f.bin(f_recurse, BinaryOp::Sub, fn_param, f_one);
    let f_result = f.alloc("call_result", int_facts());
    let f_call_index = f.f.blocks[f_recurse].insts.len();
    f.emit(
        f_recurse,
        Some(f_result),
        InstOp::DirectCall {
            callee: SmolStr::from("mutual_region_g"),
            args: vec![fn1],
        },
    );
    let f_len_after = f.array_len(f_recurse, f_arr);
    let f_total = f.bin(f_recurse, BinaryOp::Add, f_len_after, f_result);
    f.emit(f_recurse, None, InstOp::RegionReset { region: f_region });
    f.ret(f_recurse, f_total);
    let f_base_len = f.array_len(f_base, f_arr);
    f.emit(f_base, None, InstOp::RegionReset { region: f_region });
    f.ret(f_base, f_base_len);

    let mut g = B::new("mutual_region_g", Type::Int);
    let gn_param = g.param("n", int_facts());
    let g_entry = g.f.entry;
    let g_zero = g.c_int(g_entry, 0);
    let g_one = g.c_int(g_entry, 1);
    let g_cond = g.bin(g_entry, BinaryOp::Gt, gn_param, g_zero);
    let g_recurse = g.block("recurse");
    let g_base = g.block("base");
    g.term(
        g_entry,
        Terminator::CondBr {
            cond: g_cond,
            then_branch: Branch::new(g_recurse, Vec::new()),
            else_branch: Branch::new(g_base, Vec::new()),
        },
    );
    let gn1 = g.bin(g_recurse, BinaryOp::Sub, gn_param, g_one);
    let g_result = g.alloc("call_result", int_facts());
    let g_call_index = g.f.blocks[g_recurse].insts.len();
    g.emit(
        g_recurse,
        Some(g_result),
        InstOp::DirectCall {
            callee: SmolStr::from("mutual_region_f"),
            args: vec![gn1],
        },
    );
    g.ret(g_recurse, g_result);
    g.ret(g_base, g_zero);

    let f_m = manual_materialized(f.f);
    let g_m = manual_materialized(g.f);
    let fallback = || {
        FallbackPlan::rc(
            FallbackReason::simple(FallbackCode::CallConvention),
            Vec::new(),
        )
    };
    let mutual_module = MaterializedModule {
        functions: vec![f_m, g_m],
        calls: vec![
            MaterializedCall {
                site: 0,
                caller: 0,
                callee: 1,
                block: f_recurse,
                instruction: f_call_index,
                args: vec![fn1],
                result: Some(f_result),
                plan_result_slot: None,
                arg_conventions: vec![Convention::Value],
                result_convention: Some(Convention::Value),
                may_fail: ConstraintState::Known(false),
                may_suspend: ConstraintState::Known(false),
                host_interaction: false,
                specialization: CallSpecialization::None,
                fallback: Some(fallback()),
            },
            MaterializedCall {
                site: 1,
                caller: 1,
                callee: 0,
                block: g_recurse,
                instruction: g_call_index,
                args: vec![gn1],
                result: Some(g_result),
                plan_result_slot: None,
                arg_conventions: vec![Convention::Value],
                result_convention: Some(Convention::Value),
                may_fail: ConstraintState::Known(false),
                may_suspend: ConstraintState::Known(false),
                host_interaction: false,
                specialization: CallSpecialization::None,
                fallback: Some(fallback()),
            },
        ],
        stats: Default::default(),
    };
    verify_materialized_module(&mutual_module).expect("mutual region module verifies");
    let c_module = emit_low_module(&mutual_module).expect("mutual region module emits");
    assert_eq!(c_module.stats.functions[0].region_resets, 2);
    let output = assert_low_module_matches_eval(
        &mutual_module,
        0,
        &[EvalValue::Int(2)],
        100_000,
        "mutual_region_frame",
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(4));
}

#[test]
fn direct_call_contract_refuses_region_stored_unique_low_ssa_c() {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));
    let unique_array = || {
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        )
    };
    let mut callee = B::new("region_unique_identity", array_ty.clone());
    let ca = callee.param("a", unique_array());
    let centry = callee.f.entry;
    callee.ret(centry, ca);

    // A function-region array passed as a Unique transfer is refused.
    let mut caller = B::new("region_unique_arg_caller", array_ty.clone());
    let region = caller
        .f
        .add_region(SmolStr::from("caller_frame"), RegionKind::Function);
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    let one = caller.c_int(entry, 1);
    let arr = caller.array_repeat(entry, zero, one, Type::Int, layout.clone());
    caller.f.values[arr].facts.repr = Repr::Region;
    caller.f.values[arr].facts.region = Some(region);
    let result = caller.alloc("result", unique_array());
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("region_unique_identity"),
            args: vec![arr],
        },
    );
    caller.emit(entry, None, InstOp::RegionReset { region });
    caller.ret(entry, result);
    let module = manual_call_module(
        callee.f.clone(),
        caller.f,
        entry,
        call_index,
        vec![arr],
        Some(result),
        vec![Convention::Unique],
        Convention::Unique,
    );
    assert_module_rejected(&module, &["region-stored argument"]);

    // A Repr::Region argument without a region fact is also refused.
    let mut caller = B::new("repr_region_unique_arg_caller", array_ty.clone());
    let mut arg_facts = unique_array();
    arg_facts.repr = Repr::Region;
    let a = caller.param("a", arg_facts);
    let entry = caller.f.entry;
    let result = caller.alloc("result", unique_array());
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("region_unique_identity"),
            args: vec![a],
        },
    );
    caller.ret(entry, result);
    let module = manual_call_module(
        callee.f.clone(),
        caller.f,
        entry,
        call_index,
        vec![a],
        Some(result),
        vec![Convention::Unique],
        Convention::Unique,
    );
    assert_module_rejected(&module, &["region-stored argument"]);

    // A Unique result slot carrying a region fact or Repr::Region is refused.
    let mut caller = B::new("region_unique_result_caller", Type::Int);
    let region = caller
        .f
        .add_region(SmolStr::from("result_frame"), RegionKind::Function);
    let a = caller.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let mut result_facts = unique_array();
    result_facts.repr = Repr::Region;
    result_facts.region = Some(region);
    let result = caller.alloc("result", result_facts);
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("region_unique_identity"),
            args: vec![a],
        },
    );
    let zero = caller.c_int(entry, 0);
    caller.emit(entry, None, InstOp::RegionReset { region });
    caller.ret(entry, zero);
    let module = manual_call_module(
        callee.f.clone(),
        caller.f,
        entry,
        call_index,
        vec![a],
        Some(result),
        vec![Convention::Unique],
        Convention::Unique,
    );
    assert_module_rejected(&module, &["region-stored result"]);

    // A non-region Unique transfer still verifies and executes differentially.
    let mut caller = B::new("plain_unique_caller", array_ty.clone());
    let a = caller.param("a", unique_array());
    let entry = caller.f.entry;
    let result = caller.alloc("result", unique_array());
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("region_unique_identity"),
            args: vec![a],
        },
    );
    caller.ret(entry, result);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![a],
        Some(result),
        vec![Convention::Unique],
        Convention::Unique,
    );
    verify_materialized_module(&module).expect("plain unique module verifies");
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[int_array([1, 2, 3])],
        10_000,
        "plain_unique_transfer",
    );
    assert_eq!(parse_returned_value(&output), int_array([1, 2, 3]));
}

#[test]
fn direct_call_contract_mixed_conventions_same_token_low_ssa_c() {
    let layout = ArrayElementLayout::Word;
    let unique_array = || {
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        )
    };
    let mut callee = B::new("mixed_unique_borrow_callee", Type::Int);
    let ca = callee.param("a", unique_array());
    let cb = callee.param(
        "b",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    callee.emit(centry, None, InstOp::Drop { value: ca });
    let b_len = callee.array_len(centry, cb);
    callee.ret(centry, b_len);

    // Same token as both Unique and Borrowed arguments is refused.
    let mut caller = B::new("mixed_same_token_caller", Type::Int);
    let a = caller.param("a", unique_array());
    let entry = caller.f.entry;
    let result = caller.alloc("result", int_facts());
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("mixed_unique_borrow_callee"),
            args: vec![a, a],
        },
    );
    caller.ret(entry, result);
    let module = manual_call_module(
        callee.f.clone(),
        caller.f,
        entry,
        call_index,
        vec![a, a],
        Some(result),
        vec![Convention::Unique, Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(
        &module,
        &["also passed with", "Borrowed convention", "argument 1"],
    );

    // The same token reaching two arguments through a branch parameter is refused too.
    let mut caller = B::new("mixed_alias_token_caller", Type::Int);
    let a = caller.param("a", unique_array());
    let entry = caller.f.entry;
    let after = caller.block("after");
    let p = caller.block_param(after, "p", unique_array());
    caller.br(entry, after, vec![a]);
    let result = caller.alloc("result", int_facts());
    let call_index = caller.f.blocks[after].insts.len();
    caller.emit(
        after,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("mixed_unique_borrow_callee"),
            args: vec![p, a],
        },
    );
    caller.ret(after, result);
    let module = manual_call_module(
        callee.f.clone(),
        caller.f,
        after,
        call_index,
        vec![p, a],
        Some(result),
        vec![Convention::Unique, Convention::Borrowed],
        Convention::Value,
    );
    assert_module_rejected(
        &module,
        &["also passed with", "Borrowed convention", "argument 1"],
    );

    // Different tokens under Unique and Borrowed remain valid and execute differentially.
    let mut caller = B::new("mixed_distinct_tokens_caller", Type::Int);
    let a = caller.param("a", unique_array());
    let b = caller.param(
        "b",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let result = caller.alloc("result", int_facts());
    let call_index = caller.f.blocks[entry].insts.len();
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("mixed_unique_borrow_callee"),
            args: vec![a, b],
        },
    );
    caller.ret(entry, result);
    let module = manual_call_module(
        callee.f,
        caller.f,
        entry,
        call_index,
        vec![a, b],
        Some(result),
        vec![Convention::Unique, Convention::Borrowed],
        Convention::Value,
    );
    verify_materialized_module(&module).expect("distinct-token mixed call verifies");
    let output = assert_low_module_matches_eval(
        &module,
        0,
        &[int_array([1, 2, 3]), int_array([7, 8])],
        10_000,
        "mixed_distinct_tokens",
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(2));
}

#[test]
fn direct_call_contract_loop_carried_unique_transfers_low_ssa_c() {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));
    let unique_array = || {
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        )
    };
    let header_array = || {
        let mut facts = unique_array();
        facts.effects = None;
        facts.defects = None;
        facts
    };
    let mut consume = B::new("unique_consume_len", Type::Int);
    let consume_param = consume.param("a", unique_array());
    let consume_entry = consume.f.entry;
    let consume_len = consume.array_len(consume_entry, consume_param);
    consume.emit(
        consume_entry,
        None,
        InstOp::Drop {
            value: consume_param,
        },
    );
    consume.ret(consume_entry, consume_len);

    let loop_caller = |name: &str, fresh_via_call: bool| -> MaterializedModule {
        let mut caller = B::new(name, Type::Int);
        let a = caller.param("a", unique_array());
        let n = caller.param("n", int_facts());
        let entry = caller.f.entry;
        let zero = caller.c_int(entry, 0);
        let one = caller.c_int(entry, 1);
        let header = caller.block("header");
        let body = caller.block("body");
        let exit = caller.block("exit");
        let hp = caller.block_param(header, "hp", header_array());
        let i = caller.block_param(header, "i", int_facts());
        let total = caller.block_param(header, "total", int_facts());
        caller.br(entry, header, vec![a, zero, zero]);
        let cond = caller.bin(header, BinaryOp::Lt, i, n);
        caller.term(
            header,
            Terminator::CondBr {
                cond,
                then_branch: Branch::new(body, Vec::new()),
                else_branch: Branch::new(exit, vec![total]),
            },
        );
        let out = caller.block_param(exit, "out", int_facts());
        let len = caller.alloc("len", int_facts());
        let call_index = caller.f.blocks[body].insts.len();
        caller.emit(
            body,
            Some(len),
            InstOp::DirectCall {
                callee: SmolStr::from("unique_consume_len"),
                args: vec![hp],
            },
        );
        let next_array = if fresh_via_call {
            let fresh = caller.alloc("fresh", unique_array());
            caller.emit(
                body,
                Some(fresh),
                InstOp::DirectCall {
                    callee: SmolStr::from("unique_fresh_array"),
                    args: Vec::new(),
                },
            );
            fresh
        } else {
            caller.array_repeat(body, zero, one, Type::Int, layout.clone())
        };
        let i2 = caller.bin(body, BinaryOp::Add, i, one);
        let total2 = caller.bin(body, BinaryOp::Add, total, len);
        caller.br(body, header, vec![next_array, i2, total2]);
        caller.ret(exit, out);
        let caller_m = manual_materialized(caller.f);
        let consume_m = manual_materialized(consume.f.clone());
        if fresh_via_call {
            let mut fresh = B::new("unique_fresh_array", array_ty.clone());
            let fe = fresh.f.entry;
            let fzero = fresh.c_int(fe, 0);
            let fone = fresh.c_int(fe, 1);
            let fa = fresh.array_repeat(fe, fzero, fone, Type::Int, layout.clone());
            fresh.ret(fe, fa);
            let fresh_m = manual_materialized(fresh.f);
            let fresh_call_index = call_index + 1;
            MaterializedModule {
                functions: vec![caller_m, consume_m, fresh_m],
                calls: vec![
                    MaterializedCall {
                        site: 0,
                        caller: 0,
                        callee: 1,
                        block: body,
                        instruction: call_index,
                        args: vec![hp],
                        result: Some(len),
                        plan_result_slot: None,
                        arg_conventions: vec![Convention::Unique],
                        result_convention: Some(Convention::Value),
                        may_fail: ConstraintState::Known(false),
                        may_suspend: ConstraintState::Known(false),
                        host_interaction: false,
                        specialization: CallSpecialization::Unique {
                            params: vec![0],
                            result_unique: false,
                            proof: SmolStr::from("loop transfer fixture"),
                        },
                        fallback: Some(FallbackPlan::rc(
                            FallbackReason::simple(FallbackCode::CallConvention),
                            Vec::new(),
                        )),
                    },
                    MaterializedCall {
                        site: 1,
                        caller: 0,
                        callee: 2,
                        block: body,
                        instruction: fresh_call_index,
                        args: Vec::new(),
                        result: Some(next_array),
                        plan_result_slot: None,
                        arg_conventions: Vec::new(),
                        result_convention: Some(Convention::Unique),
                        may_fail: ConstraintState::Known(false),
                        may_suspend: ConstraintState::Known(false),
                        host_interaction: false,
                        specialization: CallSpecialization::Unique {
                            params: Vec::new(),
                            result_unique: true,
                            proof: SmolStr::from("fresh call result fixture"),
                        },
                        fallback: Some(FallbackPlan::rc(
                            FallbackReason::simple(FallbackCode::CallConvention),
                            Vec::new(),
                        )),
                    },
                ],
                stats: Default::default(),
            }
        } else {
            MaterializedModule {
                functions: vec![caller_m, consume_m],
                calls: vec![MaterializedCall {
                    site: 0,
                    caller: 0,
                    callee: 1,
                    block: body,
                    instruction: call_index,
                    args: vec![hp],
                    result: Some(len),
                    plan_result_slot: None,
                    arg_conventions: vec![Convention::Unique],
                    result_convention: Some(Convention::Value),
                    may_fail: ConstraintState::Known(false),
                    may_suspend: ConstraintState::Known(false),
                    host_interaction: false,
                    specialization: CallSpecialization::Unique {
                        params: vec![0],
                        result_unique: false,
                        proof: SmolStr::from("loop transfer fixture"),
                    },
                    fallback: Some(FallbackPlan::rc(
                        FallbackReason::simple(FallbackCode::CallConvention),
                        Vec::new(),
                    )),
                }],
                stats: Default::default(),
            }
        }
    };

    let repeat_module = loop_caller("loop_unique_repeat", false);
    verify_materialized_module(&repeat_module).expect("fresh allocation loop transfer verifies");
    emit_low_module(&repeat_module).expect("fresh allocation loop transfer emits");
    let output = assert_low_module_matches_eval(
        &repeat_module,
        0,
        &[int_array([1, 2, 3]), EvalValue::Int(3)],
        100_000,
        "loop_unique_repeat",
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(5));

    let call_result_module = loop_caller("loop_unique_call_result", true);
    verify_materialized_module(&call_result_module)
        .expect("fresh call-result loop transfer verifies");
    emit_low_module(&call_result_module).expect("fresh call-result loop transfer emits");
    let output = assert_low_module_matches_eval(
        &call_result_module,
        0,
        &[int_array([1, 2, 3]), EvalValue::Int(3)],
        100_000,
        "loop_unique_call_result",
    );
    assert_eq!(parse_returned_value(&output), EvalValue::Int(5));

    // Branching the consumed token back around the loop is still rejected.
    let mut bad_caller = B::new("loop_unique_bad_back_edge", Type::Int);
    let a = bad_caller.param("a", unique_array());
    let n = bad_caller.param("n", int_facts());
    let entry = bad_caller.f.entry;
    let zero = bad_caller.c_int(entry, 0);
    let one = bad_caller.c_int(entry, 1);
    let header = bad_caller.block("header");
    let body = bad_caller.block("body");
    let exit = bad_caller.block("exit");
    let hp = bad_caller.block_param(header, "hp", header_array());
    let i = bad_caller.block_param(header, "i", int_facts());
    let total = bad_caller.block_param(header, "total", int_facts());
    bad_caller.br(entry, header, vec![a, zero, zero]);
    let cond = bad_caller.bin(header, BinaryOp::Lt, i, n);
    bad_caller.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, vec![total]),
        },
    );
    let out = bad_caller.block_param(exit, "out", int_facts());
    let len = bad_caller.alloc("len", int_facts());
    let call_index = bad_caller.f.blocks[body].insts.len();
    bad_caller.emit(
        body,
        Some(len),
        InstOp::DirectCall {
            callee: SmolStr::from("unique_consume_len"),
            args: vec![hp],
        },
    );
    let i2 = bad_caller.bin(body, BinaryOp::Add, i, one);
    let total2 = bad_caller.bin(body, BinaryOp::Add, total, len);
    bad_caller.br(body, header, vec![hp, i2, total2]);
    bad_caller.ret(exit, out);
    let bad_module = manual_call_module(
        consume.f,
        bad_caller.f,
        body,
        call_index,
        vec![hp],
        Some(len),
        vec![Convention::Unique],
        Convention::Value,
    );
    assert_module_rejected(&bad_module, &["unique call transfer is followed by a use"]);
}

#[test]
fn direct_call_contract_borrowed_read_only_gaps_low_ssa_c() {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));
    let shared_array = || {
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        )
    };
    let unique_array = || {
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        )
    };
    let borrowed_call_module = |callee: Function, param_facts: Facts, name: &str| {
        let mut caller = B::new(name, Type::Int);
        let entry = caller.f.entry;
        let ca = caller.param("x", param_facts);
        let call_index = caller.f.blocks[entry].insts.len();
        caller.emit(
            entry,
            None,
            InstOp::DirectCall {
                callee: SmolStr::from(callee.name.as_str()),
                args: vec![ca],
            },
        );
        let zero = caller.c_int(entry, 0);
        caller.ret(entry, zero);
        manual_call_module(
            callee,
            caller.f,
            entry,
            call_index,
            vec![ca],
            None,
            vec![Convention::Borrowed],
            Convention::Value,
        )
    };

    // Share on a borrowed parameter is refused.
    let mut callee = B::new("borrow_share_gap", Type::Int);
    let a = callee.param("a", shared_array());
    let entry = callee.f.entry;
    let _shared = callee.share(entry, a, layout.clone());
    let zero = callee.c_int(entry, 0);
    callee.ret(entry, zero);
    let module = borrowed_call_module(callee.f, shared_array(), "borrow_share_caller");
    assert_module_rejected(&module, &["Share"]);

    // OwnershipUnique on a borrowed parameter is refused.
    let mut callee = B::new("borrow_unique_gap", Type::Int);
    let a = callee.param("a", shared_array());
    let entry = callee.f.entry;
    let probe_op = InstOp::OwnershipUnique { value: a };
    let probe = callee.alloc(
        "probe",
        result_facts(
            &probe_op,
            Type::Bool,
            Repr::Scalar(Scalar::I32),
            None,
            None,
            Vec::new(),
        ),
    );
    callee.emit(entry, Some(probe), probe_op);
    let zero = callee.c_int(entry, 0);
    callee.ret(entry, zero);
    let module = borrowed_call_module(callee.f, shared_array(), "borrow_unique_caller");
    assert_module_rejected(&module, &["OwnershipUnique"]);

    // ArraySetUnique array operand reached through a branch parameter is refused.
    let mut callee = B::new("borrow_set_unique_array_gap", Type::Int);
    let a = callee.param("a", unique_array());
    let entry = callee.f.entry;
    let body = callee.block("body");
    let p = callee.block_param(body, "p", unique_array());
    callee.br(entry, body, vec![a]);
    let zero = callee.c_int(body, 0);
    let len = callee.array_len(body, p);
    let bounds = callee.bin(body, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let fail = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        body,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(fail, Vec::new()),
    );
    let nine = callee.c_int(pass, 9);
    let set_op = InstOp::ArraySetUnique {
        array: p,
        index: zero,
        value: nine,
        bounds_guard: bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        array_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    let set = callee.alloc("set", set_facts);
    callee.emit(pass, Some(set), set_op);
    let pass_zero = callee.c_int(pass, 0);
    callee.ret(pass, pass_zero);
    let module = borrowed_call_module(callee.f, unique_array(), "borrow_set_unique_caller");
    assert_module_rejected(&module, &["ArraySetUnique"]);

    // ReprConvert to Region on a borrowed parameter is refused.
    let mut callee = B::new("borrow_to_region_gap", Type::Int);
    let a = callee.param("a", shared_array());
    let entry = callee.f.entry;
    let mut converted_facts = callee.f.values[a].facts.clone();
    converted_facts.repr = Repr::Region;
    converted_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("test-to-region"),
        sources: vec![a],
    };
    let converted = callee.alloc("converted", converted_facts);
    callee.emit(
        entry,
        Some(converted),
        InstOp::ReprConvert {
            value: a,
            to: Repr::Region,
            kind: ConversionKind::ToRegion,
        },
    );
    let zero = callee.c_int(entry, 0);
    callee.ret(entry, zero);
    let module = borrowed_call_module(callee.f, shared_array(), "borrow_to_region_caller");
    assert_module_rejected(&module, &["ReprConvert to Region"]);

    // Escaping a borrowed parameter through a defect message is refused.
    let mut callee = B::new("borrow_defect_escape_gap", Type::Int);
    let mut string_param = string_facts();
    string_param.ownership = Some(Ownership::Shared);
    let e = callee.param("e", string_param.clone());
    let entry = callee.f.entry;
    let order = callee.token();
    callee.term(
        entry,
        Terminator::Defect(Defect {
            kind: DefectKind::Panic,
            order,
            message: DefectMessage::Value(e),
        }),
    );
    let module = borrowed_call_module(callee.f, string_param, "borrow_defect_escape_caller");
    assert_module_rejected(&module, &["defect message"]);
}

fn emit_driver_cow_set(
    b: &mut B,
    body: BlockId,
    array: ValueId,
    index: ValueId,
    new_value: ValueId,
    layout: ArrayElementLayout,
) -> (BlockId, ValueId) {
    let array_ty = Type::Array(Box::new(Type::Int));
    let zero = b.c_int(body, 0);
    let len = b.array_len(body, array);
    let ge = b.bin(body, BinaryOp::Ge, index, zero);
    let lt = b.bin(body, BinaryOp::Lt, index, len);
    let bounds = b.bin(body, BinaryOp::And, ge, lt);
    let set_bounds = b.block("set_bounds");
    let defect = b.defect_block("bounds_defect", DefectKind::IndexOutOfBounds);
    b.guard_br(
        body,
        bounds,
        Branch::new(set_bounds, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let probe_op = InstOp::OwnershipUnique { value: array };
    let probe_facts = result_facts(
        &probe_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let probe = b.alloc("probe", probe_facts);
    b.emit(set_bounds, Some(probe), probe_op);
    let unique_arm = b.block("unique_arm");
    let copy_arm = b.block("copy_arm");
    b.guard_br(
        set_bounds,
        probe,
        Branch::new(unique_arm, Vec::new()),
        Branch::new(copy_arm, Vec::new()),
    );
    let join = b.block("join");
    let mut join_facts = array_facts(
        Type::Int,
        Some(Ownership::Owned),
        layout.clone(),
        Vec::new(),
    );
    join_facts.effects = None;
    join_facts.defects = None;
    let join_param = b.block_param(join, "set_result", join_facts);
    let unique_op = InstOp::ArraySetUnique {
        array,
        index,
        value: new_value,
        bounds_guard: bounds,
        unique_guard: Some(probe),
    };
    let mut unique_facts = result_facts(
        &unique_op,
        array_ty.clone(),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    unique_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    unique_facts.defects = Some(Row::pure());
    let unique_result = b.alloc("unique_result", unique_facts);
    b.emit(unique_arm, Some(unique_result), unique_op);
    b.br(unique_arm, join, vec![unique_result]);
    let copy_op = InstOp::ArraySetCopy {
        array,
        index,
        value: new_value,
        bounds_guard: bounds,
    };
    let mut copy_facts = result_facts(
        &copy_op,
        array_ty,
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        Vec::new(),
    );
    copy_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
        EffectAtom::Allocate,
    ]));
    copy_facts.defects = Some(Row::pure());
    let copy_result = b.alloc("copy_result", copy_facts);
    b.emit(copy_arm, Some(copy_result), copy_op);
    b.br(copy_arm, join, vec![copy_result]);
    (join, join_param)
}

fn static_shared_input_fixture() -> Function {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));
    let ret_ty = Type::Record(vec![array_ty.clone(), array_ty]);
    let rec_ty = ret_ty.clone();
    let mut b = B::new("static_shared_input", ret_ty);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    b.br(entry, header, vec![zero, a]);
    let mut int_param = int_facts();
    int_param.effects = None;
    int_param.defects = None;
    let mut array_param = array_facts(
        Type::Int,
        Some(Ownership::Owned),
        layout.clone(),
        Vec::new(),
    );
    array_param.effects = None;
    array_param.defects = None;
    let i = b.block_param(header, "i", int_param);
    let cur = b.block_param(header, "cur", array_param.clone());
    let cond = b.bin(header, BinaryOp::Lt, i, n);
    b.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, vec![cur]),
        },
    );
    let seven = b.c_int(body, 7);
    let (join, res) = emit_driver_cow_set(&mut b, body, cur, i, seven, layout);
    let one = b.c_int(join, 1);
    let i2 = b.bin(join, BinaryOp::Add, i, one);
    b.br(join, header, vec![i2, res]);
    let cur_exit = b.block_param(exit, "cur_exit", array_param);
    let op = InstOp::RecordNew {
        fields: vec![a, cur_exit],
    };
    let rec_facts = result_facts(&op, rec_ty, Repr::InlineAggregate, None, None, Vec::new());
    let rec = b.alloc("rec", rec_facts);
    b.emit(exit, Some(rec), op);
    b.ret(exit, rec);
    b.f
}

fn static_nested_array_loop_fixture() -> Function {
    let layout = ArrayElementLayout::Word;
    let inner_ty = Type::Array(Box::new(Type::Int));
    let outer_ty = Type::Array(Box::new(inner_ty.clone()));
    let ret_ty = Type::Record(vec![outer_ty.clone(), Type::Int]);
    let mut b = B::new("static_nested_loop_c", ret_ty);
    let outer = b.param(
        "outer",
        array_facts(
            inner_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let header = b.block("header");
    let body = b.block("body");
    let load = b.block("load");
    let exit = b.block("exit");
    b.br(entry, header, vec![zero, zero]);
    let mut int_param = int_facts();
    int_param.effects = None;
    int_param.defects = None;
    let i = b.block_param(header, "i", int_param.clone());
    let total = b.block_param(header, "total", int_param.clone());
    let cond = b.bin(header, BinaryOp::Lt, i, n);
    b.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, vec![total]),
        },
    );
    let zero_b = b.c_int(body, 0);
    let len_outer = b.array_len(body, outer);
    let ge = b.bin(body, BinaryOp::Ge, i, zero_b);
    let lt = b.bin(body, BinaryOp::Lt, i, len_outer);
    let bounds = b.bin(body, BinaryOp::And, ge, lt);
    let defect = b.defect_block("outer_defect", DefectKind::IndexOutOfBounds);
    b.guard_br(
        body,
        bounds,
        Branch::new(load, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let get_op = InstOp::ArrayGet {
        array: outer,
        index: i,
        guard: bounds,
    };
    let mut get_facts = result_facts(
        &get_op,
        inner_ty,
        Repr::Ref,
        Some(Ownership::Shared),
        Some(layout.clone()),
        Vec::new(),
    );
    get_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    get_facts.defects = Some(Row::pure());
    let inner = b.alloc("inner", get_facts);
    b.emit(load, Some(inner), get_op);
    let zero_inner = b.c_int(load, 0);
    let (join, res) = emit_driver_cow_set(&mut b, load, inner, zero_inner, i, layout);
    let len_res = b.array_len(join, res);
    let total2 = b.bin(join, BinaryOp::Add, total, len_res);
    let one = b.c_int(join, 1);
    let i2 = b.bin(join, BinaryOp::Add, i, one);
    b.br(join, header, vec![i2, total2]);
    let out = b.block_param(exit, "out", int_param);
    let rec_op = InstOp::RecordNew {
        fields: vec![outer, out],
    };
    let rec_facts = result_facts(
        &rec_op,
        Type::Record(vec![outer_ty, Type::Int]),
        Repr::InlineAggregate,
        None,
        None,
        Vec::new(),
    );
    let rec = b.alloc("rec", rec_facts);
    b.emit(exit, Some(rec), rec_op);
    b.ret(exit, rec);
    b.f
}

fn static_array_set_copy_skip_fixture() -> Function {
    let layout = ArrayElementLayout::Word;
    let inner_ty = Type::Array(Box::new(Type::Int));
    let outer_ty = Type::Array(Box::new(inner_ty.clone()));
    let mut b = B::new("static_array_set_copy_skip", outer_ty.clone());
    b.f.static_pure_data = true;
    let outer = b.param(
        "outer",
        array_facts(
            inner_ty.clone(),
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let seven = b.c_int(entry, 7);
    let replacement = b.array_from_list(entry, vec![seven], Type::Int, layout.clone());
    let zero = b.c_int(entry, 0);
    let cond = b.c_bool(entry, true);
    let set_block = b.block("set_block");
    let defect = b.defect_block("bounds_defect", DefectKind::IndexOutOfBounds);
    b.guard_br(
        entry,
        cond,
        Branch::new(set_block, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let set_op = InstOp::ArraySetCopy {
        array: outer,
        index: zero,
        value: replacement,
        bounds_guard: cond,
    };
    let set_facts = result_facts(
        &set_op,
        outer_ty,
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        Vec::new(),
    );
    let copied = b.alloc("copied", set_facts);
    b.emit(set_block, Some(copied), set_op);
    b.ret(set_block, copied);
    b.f
}

#[test]
fn static_array_set_copy_skips_overwritten_nested_array_copy_low_ssa_c() {
    let materialized = manual_materialized(static_array_set_copy_skip_fixture());
    let args = [EvalValue::Array(vec![
        EvalValue::Array(vec![EvalValue::Int(1), EvalValue::Int(2)]),
        EvalValue::Array(vec![EvalValue::Int(3), EvalValue::Int(4)]),
    ])];
    let expected = eval_traced_with_limit(&materialized.function, &args, 10_000);
    assert_eq!(
        expected.result.outcome,
        Outcome::Returned(EvalValue::Array(vec![
            EvalValue::Array(vec![EvalValue::Int(7)]),
            EvalValue::Array(vec![EvalValue::Int(3), EvalValue::Int(4)]),
        ]))
    );
    assert_eq!(
        expected.result.counts.array_heap_allocations, 6,
        "two imported source elements, the source array, the replacement list, the copied surviving element and the result array"
    );
    let emitted = emit_low_function(&materialized).expect("static ArraySetCopy emits C");
    assert!(
        emitted.source.contains("emela_low_copy_skip_t"),
        "static ArraySetCopy emits and calls the skip-copy helper:\n{}",
        emitted.source
    );
    assert!(
        emitted
            .source
            .contains("if (i == skip_index) { continue; }"),
        "skip-copy helper skips the overwritten slot:\n{}",
        emitted.source
    );
    let body_start = emitted
        .source
        .find("void emela_low_fn_0_static_array_set_copy_skip")
        .expect("emitted static ArraySetCopy body");
    let body = &emitted.source[body_start..];
    assert!(
        body.contains("emela_low_copy_skip_t"),
        "function body calls the skip-copy helper:\n{body}"
    );
    let output = run_low_function(&materialized, &args, "static_array_set_copy_skip");
    assert_eq!(output, expected_output(&expected));
    assert!(
        output.contains("outcome returned a[a[i:7],a[i:3,i:4]]"),
        "{output}"
    );
}

#[test]
fn static_array_set_copy_oob_checks_bounds_before_copy_low_ssa_c() {
    let materialized = manual_materialized(static_array_set_copy_skip_fixture());
    let args = [EvalValue::Array(Vec::new())];
    let expected = eval_traced_with_limit(&materialized.function, &args, 10_000);
    assert!(
        matches!(
            expected.result.outcome,
            Outcome::Defect {
                kind: DefectKind::IndexOutOfBounds,
                ..
            }
        ),
        "{:?}",
        expected.result.outcome
    );
    assert_eq!(
        expected.result.counts.array_heap_allocations, 2,
        "the empty imported outer array and the replacement list are the only array allocations"
    );
    let emitted = emit_low_function(&materialized).expect("static ArraySetCopy emits C");
    let helper_start = emitted
        .source
        .match_indices("static inline em_low_array *emela_low_copy_skip_t")
        .map(|(index, _)| index)
        .find(|&index| {
            let rest = &emitted.source[index..];
            let line_end = rest.find('\n').unwrap_or(rest.len());
            rest[..line_end].trim_end().ends_with('{')
        })
        .expect("static ArraySetCopy emits the skip-copy helper definition");
    let helper = &emitted.source[helper_start..];
    let bounds_check = helper
        .find("EM_LOW_DEFECT_INDEX_OUT_OF_BOUNDS")
        .expect("skip-copy helper checks the destination index");
    let allocation = helper
        .find("emela_low_array_new")
        .expect("skip-copy helper allocates the result array");
    assert!(
        bounds_check < allocation,
        "bounds defect is checked before allocating or copying surviving elements:\n{helper}"
    );
    let output = run_low_function(&materialized, &args, "static_array_set_copy_oob");
    assert_eq!(output, expected_output(&expected));
    assert!(
        output.contains("outcome defect index_out_of_bounds"),
        "{output}"
    );
}

#[test]
fn static_pure_data_shared_input_and_nested_arrays_low_ssa_c_match_evaluator() {
    // Shared input observed after mutation: the static plan must take the copying arm without a
    // runtime ownership probe and preserve the original input value in C and in the evaluator.
    let shared = static_shared_input_fixture();
    let shared_plan = plan_with_derived(&shared);
    let static_plan = shared_plan
        .static_ownership
        .as_ref()
        .expect("shared loop uses static ownership");
    assert!(static_plan.entry_copies.is_empty());
    assert_eq!(
        static_plan.probe_decisions[0].resolution,
        emela_ir::plan::StaticProbeResolution::AlwaysFail
    );
    let shared_mat = materialize_function(&shared_plan).expect("shared fixture materialises");
    verify_materialized_function(&shared_mat).expect("shared fixture materialised verifies");
    let shared_c = emit_low_function(&shared_mat).expect("shared fixture emits C");
    let stats = shared_c.stats.functions[0];
    assert_eq!(stats.rc_or_drop_ops(), 0);
    assert_eq!(stats.loop_rc_or_drop_ops(), 0);
    assert_eq!(stats.ownership_probes, 0);
    assert_eq!(stats.array_shares, 0);
    assert!(
        stats.array_copies > 0,
        "copying COW arm is emitted and reachable"
    );
    let args = [
        EvalValue::Array(vec![EvalValue::Int(0); 3]),
        EvalValue::Int(3),
    ];
    let source_eval = eval_traced_with_limit(&shared, &args, 100_000);
    let mat_eval = eval_traced_with_limit(&shared_mat.function, &args, 100_000);
    assert_eq!(mat_eval.result.outcome, source_eval.result.outcome);
    assert_eq!(mat_eval.trace, source_eval.trace);
    let c_output = run_low_function(&shared_mat, &args, "static_shared_input");
    assert_eq!(c_output, expected_output(&source_eval));
    assert!(c_output.contains("outcome returned r(a[i:0,i:0,i:0],a[i:7,i:7,i:7])"));

    // Nested arrays extracted and copied inside a loop, then constructed into a record: no
    // runtime RC or ownership probe, explicit extraction copy, matching C/evaluator outcome.
    let nested = static_nested_array_loop_fixture();
    let nested_plan = plan_with_derived(&nested);
    let nested_static = nested_plan
        .static_ownership
        .as_ref()
        .expect("nested loop uses static ownership");
    assert_eq!(nested_static.extraction_copies.len(), 1);
    assert_eq!(nested_static.probe_decisions.len(), 1);
    assert_eq!(
        nested_static.probe_decisions[0].resolution,
        emela_ir::plan::StaticProbeResolution::AlwaysPass
    );
    let nested_mat = materialize_function(&nested_plan).expect("nested fixture materialises");
    verify_materialized_function(&nested_mat).expect("nested fixture materialised verifies");
    let nested_c = emit_low_function(&nested_mat).expect("nested fixture emits C");
    let nested_body_start = nested_c
        .source
        .find("void emela_low_fn_0_static_nested_loop")
        .expect("nested function body");
    let nested_body = &nested_c.source[nested_body_start..];
    assert!(
        nested_body.contains("emela_low_array_set_static_slot"),
        "static in-place stores use the owner-count-free slot helper: {nested_body}"
    );
    assert!(
        !nested_body.contains("emela_low_array_set_unique_slot"),
        "static in-place stores must not check the runtime owner count: {nested_body}"
    );
    let stats = nested_c.stats.functions[0];
    assert_eq!(stats.rc_or_drop_ops(), 0);
    assert_eq!(stats.loop_rc_or_drop_ops(), 0);
    assert_eq!(stats.ownership_probes, 0);
    assert_eq!(stats.array_shares, 0);
    assert_eq!(stats.array_drops, 0);
    assert_eq!(stats.array_retains, 0);
    assert_eq!(stats.array_releases, 0);
    assert!(stats.value_copies > 0);
    let outer = EvalValue::Array(vec![
        EvalValue::Array(vec![EvalValue::Int(0); 2]),
        EvalValue::Array(vec![EvalValue::Int(0); 2]),
    ]);
    let args = [outer.clone(), EvalValue::Int(2)];
    let source_eval = eval_traced_with_limit(&nested, &args, 1_000_000);
    let mat_eval = eval_traced_with_limit(&nested_mat.function, &args, 1_000_000);
    assert_eq!(mat_eval.result.outcome, source_eval.result.outcome);
    assert_eq!(mat_eval.trace, source_eval.trace);
    let c_output = run_low_function(&nested_mat, &args, "static_nested_loop");
    assert_eq!(c_output, expected_output(&source_eval));
    assert!(c_output.contains("outcome returned r(a[a[i:0,i:0],a[i:0,i:0]],i:4)"));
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
        assert_eq!(
            stats.rc_or_drop_ops(),
            0,
            "{name}: static pure-data C path has no RC/drop call sites"
        );
        assert_eq!(
            stats.loop_rc_or_drop_ops(),
            0,
            "{name}: static pure-data C path has no loop RC/drop call sites"
        );
        assert_eq!(
            stats.ownership_probes, 0,
            "{name}: no runtime ownership probes"
        );
        assert_eq!(
            stats.loop_ownership_probes, 0,
            "{name}: no runtime loop ownership probes"
        );
        assert_eq!(stats.array_copies, 0, "{name}: no ArraySetCopy arm reached");
        match name {
            "run" => {
                assert_eq!(stats.array_allocs, 0);
                assert_eq!(stats.value_copies, 3);
                assert_eq!(stats.loop_value_copies, 1);
            }
            "next" => {
                assert_eq!(stats.array_allocs, 0);
                assert_eq!(stats.value_copies, 2);
                assert_eq!(stats.loop_value_copies, 0);
            }
            "count_flips" | "flip" | "shift" | "refill" => {
                assert_eq!(stats.array_allocs, 0);
                assert_eq!(stats.value_copies, 1);
                assert_eq!(stats.loop_value_copies, 0);
            }
            "planets" => {
                assert_eq!(stats.array_allocs, 1);
                assert_eq!(stats.value_copies, 0);
                assert_eq!(stats.loop_value_copies, 0);
            }
            "energy$outer" => {
                assert_eq!(stats.array_allocs, 0);
                assert_eq!(stats.value_copies, 0);
                assert_eq!(stats.loop_value_copies, 0);
            }
            "offset_momentum" | "attract" | "positions" | "velocities" | "simulate" => {
                assert_eq!(stats.array_allocs, 0);
                assert_eq!(stats.value_copies, 1);
                assert_eq!(stats.loop_value_copies, 0);
            }
            other => panic!("unexpected function {other}"),
        }
        eprintln!(
            "low-c stats {bench} {name}: ir_share={ir_shares} ir_drop={ir_drops} ir_loop_share={ir_loop_shares} ir_loop_drop={ir_loop_drops} | emitted alloc={} copy={} value_copy={} share={} drop={} retain={} release={} probe={} reset={} call={} | loop alloc={} copy={} value_copy={} share={} drop={} retain={} release={} probe={} reset={} call={}",
            stats.array_allocs,
            stats.array_copies,
            stats.value_copies,
            stats.array_shares,
            stats.array_drops,
            stats.array_retains,
            stats.array_releases,
            stats.ownership_probes,
            stats.region_resets,
            stats.direct_calls,
            stats.loop_array_allocs,
            stats.loop_array_copies,
            stats.loop_value_copies,
            stats.loop_array_shares,
            stats.loop_array_drops,
            stats.loop_array_retains,
            stats.loop_array_releases,
            stats.loop_ownership_probes,
            stats.loop_region_resets,
            stats.loop_direct_calls
        );
    }
}
