//! Unit tests for deterministic Low SSA C emission and structured refusals (no C compiler
//! invocation here; the driver integration tests compile and execute the emitted C).

use emela_codegen_c::low::{
    LOW_RUNTIME_C_FILE, LOW_RUNTIME_FILES, LOW_RUNTIME_H_FILE, LowCErrorKind, emit_low_function,
    emit_low_function_program, emit_low_module, emit_low_program,
};
use emela_ir::eval::EvalValue;
use emela_ir::facts::{
    ArrayElementLayout, DefectKind, EffectAtom, Facts, Provenance, Repr, Row, Scalar, Type,
};
use emela_ir::ir::{
    BinaryOp, Branch, Const, Defect, DefectMessage, Function, InstOp, Instruction, OrderToken,
    Terminator,
};
use emela_ir::plan::{MaterializedFunction, MaterializedModule};
use emela_ir::verify;
use smol_str::SmolStr;

fn int_facts() -> Facts {
    let mut facts = Facts::new(Type::Int, Repr::Scalar(Scalar::I32));
    facts.effects = Some(Row::pure());
    facts.defects = Some(Row::pure());
    facts
}

fn add_one() -> MaterializedFunction {
    let mut function = Function::new("add_one", Type::Int);
    let x = function.alloc_value("x", {
        let mut facts = int_facts();
        facts.provenance = Provenance::Parameter;
        facts
    });
    function.params.push(x);
    let entry = function.entry;
    let one = function.alloc_value("one", int_facts());
    function.blocks[entry]
        .insts
        .push(Instruction::new(Some(one), InstOp::Const(Const::Int(1))));
    let op = InstOp::Binary {
        op: BinaryOp::Add,
        lhs: x,
        rhs: one,
    };
    let mut sum_facts = int_facts();
    sum_facts.provenance = Provenance::Instruction;
    let sum = function.alloc_value("sum", sum_facts);
    function.blocks[entry]
        .insts
        .push(Instruction::new(Some(sum), op));
    function.blocks[entry].term = Some(Terminator::Return { value: sum });
    verify(&function).expect("fixture verifies");
    MaterializedFunction {
        function,
        conversions: Vec::new(),
        value_map: Default::default(),
        plan_counts: Default::default(),
    }
}

fn module_of(function: MaterializedFunction) -> MaterializedModule {
    MaterializedModule {
        functions: vec![function],
        calls: Vec::new(),
        stats: Default::default(),
    }
}

#[test]
fn emission_is_deterministic_and_runtime_files_are_exposed() {
    let module = module_of(add_one());
    let first = emit_low_module(&module).expect("module emits");
    let second = emit_low_module(&module).expect("module emits deterministically");
    assert_eq!(first, second);
    assert_eq!(first.symbols, vec!["emela_low_fn_0_add_one".to_owned()]);
    assert!(first.source.contains(LOW_RUNTIME_H_FILE));
    assert!(first.source.contains("emela_low_fn_0_add_one"));
    assert_eq!(LOW_RUNTIME_FILES[0].0, LOW_RUNTIME_H_FILE);
    assert_eq!(LOW_RUNTIME_FILES[1].0, LOW_RUNTIME_C_FILE);
    assert!(LOW_RUNTIME_FILES[0].1.contains("em_low_array"));
    assert!(LOW_RUNTIME_FILES[1].1.contains("emela_low_array_share"));

    let function = add_one();
    let emitted = emit_low_function(&function).expect("function emits");
    assert_eq!(emitted, first);
}

#[test]
fn structured_refusals_cover_invalid_modules_harness_and_calls() {
    // Missing terminator.
    let mut invalid = Function::new("broken", Type::Int);
    let entry = invalid.entry;
    let zero = invalid.alloc_value("zero", int_facts());
    invalid.blocks[entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    let broken = MaterializedFunction {
        function: invalid,
        conversions: Vec::new(),
        value_map: Default::default(),
        plan_counts: Default::default(),
    };
    let err = emit_low_function(&broken).unwrap_err();
    assert_eq!(err.kind, LowCErrorKind::InvalidModule, "{err}");

    // Harness argument mismatch and wrong arity.
    let valid = add_one();
    let err = emit_low_function_program(&valid, &[EvalValue::Bool(true)]).unwrap_err();
    assert_eq!(err.kind, LowCErrorKind::HarnessMismatch, "{err}");
    let err = emit_low_function_program(&valid, &[]).unwrap_err();
    assert_eq!(err.kind, LowCErrorKind::HarnessMismatch, "{err}");

    // Invalid entry index.
    let module = module_of(valid.clone());
    let err = emit_low_program(&module, 3, &[EvalValue::Int(1)]).unwrap_err();
    assert_eq!(err.kind, LowCErrorKind::InvalidEntry, "{err}");

    // A DirectCall without module call records is refused by the single-function path.
    let mut caller = Function::new("caller", Type::Int);
    let entry = caller.entry;
    let zero = caller.alloc_value("zero", int_facts());
    caller.blocks[entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    caller.blocks[entry].insts.push(Instruction::new(
        None,
        InstOp::DirectCall {
            callee: SmolStr::from("missing"),
            args: Vec::new(),
        },
    ));
    caller.blocks[entry].term = Some(Terminator::Return { value: zero });
    verify(&caller).expect("direct-call fixture verifies");
    let caller = MaterializedFunction {
        function: caller,
        conversions: Vec::new(),
        value_map: Default::default(),
        plan_counts: Default::default(),
    };
    let err = emit_low_function(&caller).unwrap_err();
    assert_eq!(err.kind, LowCErrorKind::UnsupportedCall, "{err}");
    // The module-program path first checks the materialised module contract, which reports the
    // missing call record as a structured InvalidModule refusal.
    let err = emit_low_function_program(&caller, &[]).unwrap_err();
    assert_eq!(err.kind, LowCErrorKind::InvalidModule, "{err}");

    // Array element access without an element layout fact verifies at the Low SSA level (the
    // postfix layout fact is not required by the verifier for ArrayGet) and is refused by the
    // C emitter with an UnsupportedLayout error instead of guessing a storage layout.
    let mut missing_layout = Function::new("missing_layout", Type::Int);
    let mut array_facts = int_facts();
    array_facts.ty = Type::Array(Box::new(Type::Int));
    array_facts.repr = Repr::Ref;
    array_facts.provenance = Provenance::Parameter;
    let array = missing_layout.alloc_value("array", array_facts);
    missing_layout.params.push(array);
    let index = missing_layout.alloc_value("index", {
        let mut facts = int_facts();
        facts.provenance = Provenance::Parameter;
        facts
    });
    missing_layout.params.push(index);
    let entry = missing_layout.entry;
    let cond = missing_layout.alloc_value("cond", target_bool_facts());
    missing_layout.blocks[entry].insts.push(Instruction::new(
        Some(cond),
        InstOp::Const(Const::Bool(true)),
    ));
    let pass = missing_layout
        .blocks
        .alloc(emela_ir::ir::Block::new("pass"));
    let fail = missing_layout
        .blocks
        .alloc(emela_ir::ir::Block::new("fail"));
    let mut get_facts = int_facts();
    get_facts.provenance = Provenance::Instruction;
    get_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    let get = missing_layout.alloc_value("get", get_facts);
    missing_layout.blocks[pass].insts.push(Instruction::new(
        Some(get),
        InstOp::ArrayGet {
            array,
            index,
            guard: cond,
        },
    ));
    missing_layout.blocks[pass].term = Some(Terminator::Return { value: get });
    missing_layout.blocks[fail].term = Some(Terminator::Defect(Defect {
        kind: DefectKind::IndexOutOfBounds,
        order: OrderToken(0),
        message: DefectMessage::Static(SmolStr::from("oob")),
    }));
    missing_layout.blocks[entry].term = Some(Terminator::Guard {
        cond,
        pass: Some(Branch::new(pass, Vec::new())),
        fail: Some(Branch::new(fail, Vec::new())),
    });
    verify(&missing_layout).expect("missing-layout fixture verifies");
    let missing = MaterializedFunction {
        function: missing_layout,
        conversions: Vec::new(),
        value_map: Default::default(),
        plan_counts: Default::default(),
    };
    let args = [EvalValue::Array(vec![EvalValue::Int(1)]), EvalValue::Int(0)];
    let err = emit_low_function_program(&missing, &args).unwrap_err();
    assert_eq!(err.kind, LowCErrorKind::UnsupportedLayout, "{err}");
}

fn target_bool_facts() -> Facts {
    let mut facts = Facts::new(Type::Bool, Repr::Scalar(Scalar::I32));
    facts.effects = Some(Row::pure());
    facts.defects = Some(Row::pure());
    facts
}

#[test]
fn conflicting_extraction_layouts_are_refused_structurally() {
    // Two values of the same array type carry different element layouts. The Low SSA verifier
    // accepts each value in isolation; the emitter must refuse the module instead of choosing
    // one layout for both accesses.
    let record_ty = Type::Record(vec![Type::Int]);
    let array_ty = Type::Array(Box::new(record_ty));
    let mut function = Function::new("conflicting_layouts", array_ty.clone());
    let entry = function.entry;
    let mut word_facts = base_array_facts(&array_ty, ArrayElementLayout::Word);
    word_facts.provenance = Provenance::Parameter;
    let word = function.alloc_value("word", word_facts);
    function.params.push(word);
    let mut inline_facts = base_array_facts(
        &array_ty,
        ArrayElementLayout::InlineAggregate {
            fields: vec![Repr::Scalar(Scalar::I32)],
        },
    );
    inline_facts.provenance = Provenance::Parameter;
    let inline = function.alloc_value("inline", inline_facts);
    function.params.push(inline);
    function.blocks[entry].term = Some(Terminator::Return { value: word });
    verify(&function).expect("both individual element layouts verify");
    let materialized = MaterializedFunction {
        function,
        conversions: Vec::new(),
        value_map: Default::default(),
        plan_counts: Default::default(),
    };
    let err = emit_low_function(&materialized).unwrap_err();
    assert_eq!(err.kind, LowCErrorKind::UnsupportedLayout, "{err}");
    assert!(err.message.contains("conflicting element layouts"), "{err}");
}

fn base_array_facts(ty: &Type, layout: ArrayElementLayout) -> Facts {
    let mut facts = Facts::new(ty.clone(), Repr::Ref);
    facts.effects = Some(Row::pure());
    facts.defects = Some(Row::pure());
    facts.element_layout = Some(layout);
    facts
}

#[test]
fn static_pure_data_functions_emit_explicit_copies_without_retains_shares_or_drops() {
    let layout = ArrayElementLayout::Word;
    let array_ty = Type::Array(Box::new(Type::Int));
    let record_ty = Type::Record(vec![array_ty.clone(), array_ty.clone()]);
    let mut function = Function::new("static_pure_data_copy", record_ty.clone());
    function.static_pure_data = true;
    let mut array_parameter = base_array_facts(&array_ty, layout);
    array_parameter.ownership = Some(emela_ir::facts::Ownership::Shared);
    array_parameter.provenance = Provenance::Parameter;
    let array = function.alloc_value("array", array_parameter);
    function.params.push(array);
    let entry = function.entry;
    let mut copied_facts = base_array_facts(&array_ty, ArrayElementLayout::Word);
    copied_facts.ownership = Some(emela_ir::facts::Ownership::Unique);
    copied_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("explicit static copy"),
        sources: vec![array],
    };
    let copied = function.alloc_value("copied", copied_facts);
    function.blocks[entry].insts.push(Instruction::new(
        Some(copied),
        InstOp::CopyValue { value: array },
    ));
    let mut record_facts = Facts::new(record_ty.clone(), Repr::InlineAggregate);
    record_facts.effects = Some(Row::pure());
    record_facts.defects = Some(Row::pure());
    let record = function.alloc_value("record", record_facts);
    function.blocks[entry].insts.push(Instruction::new(
        Some(record),
        InstOp::RecordNew {
            fields: vec![copied, copied],
        },
    ));
    function.blocks[entry].term = Some(Terminator::Return { value: record });
    verify(&function).expect("static copy fixture verifies");
    let materialized = MaterializedFunction {
        function,
        conversions: Vec::new(),
        value_map: Default::default(),
        plan_counts: Default::default(),
    };
    let module = module_of(materialized);
    let emitted = emit_low_module(&module).expect("static copy module emits");
    let stats = emitted.stats.functions[0];
    assert_eq!(stats.value_copies, 1);
    assert_eq!(stats.rc_or_drop_ops(), 0);
    let body_start = emitted
        .source
        .find("void emela_low_fn_0_static_pure_data_copy")
        .expect("emitted function body");
    let body = &emitted.source[body_start..];
    for forbidden in [
        "emela_low_retain_t",
        "emela_low_release_t",
        "emela_low_array_retain_ref",
        "emela_low_array_release_ref",
        "emela_low_array_share",
        "emela_low_array_drop",
    ] {
        assert!(
            !body.contains(forbidden),
            "static pure-data function body must not call {forbidden}:\n{body}"
        );
    }
    assert!(body.contains("emela_low_copy_t"), "{body}");
}
