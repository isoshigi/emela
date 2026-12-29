//! Plan IR, memory-strategy planner, verifier and semantic-comparison tests.

use emela_ir::plan::*;
use emela_ir::*;
use smol_str::SmolStr;

fn base_facts(ty: Type, repr: Repr) -> Facts {
    let mut f = Facts::new(ty, repr);
    f.effects = Some(Row::pure());
    f.defects = Some(Row::pure());
    f
}

fn natural_repr(ty: &Type) -> Repr {
    match ty {
        Type::Int | Type::Bool => Repr::Scalar(Scalar::I32),
        Type::Float => Repr::Scalar(Scalar::F64),
        Type::String | Type::Array(_) | Type::Sum(_) | Type::Error => Repr::Ref,
        Type::Record(_) => Repr::InlineAggregate,
    }
}

fn int_facts() -> Facts {
    base_facts(Type::Int, Repr::Scalar(Scalar::I32))
}

fn float_facts() -> Facts {
    base_facts(Type::Float, Repr::Scalar(Scalar::F64))
}

fn array_facts(
    elem: Type,
    ownership: Option<Ownership>,
    layout: Option<ArrayElementLayout>,
    sizes: Vec<SizeFact>,
) -> Facts {
    let mut f = base_facts(Type::Array(Box::new(elem)), Repr::Ref);
    f.ownership = ownership;
    f.element_layout = layout;
    f.sizes = sizes;
    f
}

fn result_facts(
    op: &InstOp,
    ty: Type,
    repr: Repr,
    ownership: Option<Ownership>,
    layout: Option<ArrayElementLayout>,
    sizes: Vec<SizeFact>,
) -> Facts {
    let mut f = base_facts(ty, repr);
    f.ownership = ownership;
    f.element_layout = layout;
    f.sizes = sizes;
    if let Some(cid) = contract_for_op(op) {
        let spec = contract(cid);
        f.effects = Some(Row::effects(spec.effects.iter().copied()));
        f.defects = Some(Row::pure());
    }
    f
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
        let v = self.f.alloc_value(name, facts);
        self.f.params.push(v);
        v
    }

    fn block_param(&mut self, block: BlockId, base: &str, mut facts: Facts) -> ValueId {
        facts.provenance = Provenance::Parameter;
        let name = self.fresh(base);
        let v = self.f.alloc_value(name, facts);
        self.f.blocks[block].params.push(v);
        v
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
        let t = OrderToken(self.next_token);
        self.next_token += 1;
        t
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

    fn cond_br(&mut self, block: BlockId, cond: ValueId, then_branch: Branch, else_branch: Branch) {
        self.term(
            block,
            Terminator::CondBr {
                cond,
                then_branch,
                else_branch,
            },
        );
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
        let token = self.token();
        self.term(
            block,
            Terminator::Defect(Defect {
                kind,
                order: token,
                message: DefectMessage::Static(SmolStr::from(base)),
            }),
        );
        block
    }

    fn c_int(&mut self, block: BlockId, value: i32) -> ValueId {
        let v = self.alloc("int", int_facts());
        self.emit(block, Some(v), InstOp::Const(Const::Int(value as i64)));
        v
    }

    fn c_float(&mut self, block: BlockId, value: f64) -> ValueId {
        let v = self.alloc("float", float_facts());
        self.emit(block, Some(v), InstOp::Const(Const::float(value)));
        v
    }

    fn bin(&mut self, block: BlockId, op: BinaryOp, lhs: ValueId, rhs: ValueId) -> ValueId {
        let result_ty = match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Rem => Type::Int,
            _ => Type::Bool,
        };
        let op_value = InstOp::Binary { op, lhs, rhs };
        let facts = result_facts(
            &op_value,
            result_ty.clone(),
            natural_repr(&result_ty),
            None,
            None,
            Vec::new(),
        );
        let v = self.alloc("bin", facts);
        self.emit(block, Some(v), op_value);
        v
    }

    fn float_bin(&mut self, block: BlockId, op: FloatOp, lhs: ValueId, rhs: ValueId) -> ValueId {
        let result_ty = if op.is_comparison() {
            Type::Bool
        } else {
            Type::Float
        };
        let op_value = InstOp::FloatBinary { op, lhs, rhs };
        let facts = result_facts(
            &op_value,
            result_ty.clone(),
            natural_repr(&result_ty),
            None,
            None,
            Vec::new(),
        );
        let v = self.alloc("fbin", facts);
        self.emit(block, Some(v), op_value);
        v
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
        let v = self.alloc("len", facts);
        self.emit(block, Some(v), op);
        v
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

    fn record_new(
        &mut self,
        block: BlockId,
        fields: Vec<ValueId>,
        field_tys: Vec<Type>,
        repr: Repr,
    ) -> ValueId {
        let op = InstOp::RecordNew {
            fields: fields.clone(),
        };
        let facts = result_facts(&op, Type::Record(field_tys), repr, None, None, Vec::new());
        let result = self.alloc("record_new", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn record_get(
        &mut self,
        block: BlockId,
        base: ValueId,
        index: usize,
        field_ty: Type,
    ) -> ValueId {
        let op = InstOp::RecordGet { base, index };
        let facts = result_facts(
            &op,
            field_ty.clone(),
            natural_repr(&field_ty),
            None,
            None,
            Vec::new(),
        );
        let result = self.alloc("record_get", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn share(&mut self, block: BlockId, value: ValueId, array_facts: &Facts) -> ValueId {
        let op = InstOp::Share { value };
        let mut facts = array_facts.clone();
        facts.ownership = Some(Ownership::Shared);
        facts.provenance = Provenance::Instruction;
        if let Some(cid) = contract_for_op(&op) {
            let spec = contract(cid);
            facts.effects = Some(Row::effects(spec.effects.iter().copied()));
            facts.defects = Some(Row::pure());
        }
        let result = self.alloc("share", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn observe(&mut self, block: BlockId, kind: EventKind, detail: Option<&str>) {
        let order = self.token();
        self.emit(
            block,
            None,
            InstOp::Observe(Event {
                kind,
                order,
                detail: detail.map(SmolStr::from),
            }),
        );
    }

    fn drop_value(&mut self, block: BlockId, value: ValueId) {
        self.emit(block, None, InstOp::Drop { value });
    }

    fn ret(&mut self, block: BlockId, value: ValueId) {
        self.term(block, Terminator::Return { value });
    }
}

fn plans_for(function: &Function, metadata: &FunctionMetadata) -> PlanFunction {
    verify(function).expect("source function verifies");
    let plan = plan_function(function, metadata, &CostModel::default()).expect("plan succeeds");
    verify_plan_function(&plan).unwrap_or_else(|errors| {
        panic!(
            "plan verifies: {:#?}",
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    plan
}

#[test]
fn pure_scalars_and_inline_records_use_no_rc_and_transition_every_fact() {
    // fn add_pair(a: Int, b: Int) -> Int { let pair = (a, b); pair.0 + pair.1 }
    let mut b = B::new("add_pair", Type::Int);
    let a = b.param("a", int_facts());
    let c = b.param("b", int_facts());
    let entry = b.f.entry;
    let pair = b.record_new(
        entry,
        vec![a, c],
        vec![Type::Int, Type::Int],
        Repr::InlineAggregate,
    );
    let left = b.record_get(entry, pair, 0, Type::Int);
    let right = b.record_get(entry, pair, 1, Type::Int);
    let sum = b.bin(entry, BinaryOp::Add, left, right);
    b.ret(entry, sum);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    assert_eq!(plan.stats.reference_counted_values, 0);
    assert_eq!(plan.stats.rc_fallbacks, 0);
    assert_eq!(plan.stats.rc_dup_ops, 0);
    assert_eq!(plan.stats.rc_drop_ops, 0);
    assert!(plan.stats.stack_values >= 2);
    assert!(plan.stats.inline_values >= 1);
    assert!(plan.values.iter().all(|value| {
        matches!(
            value.strategy,
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Stack | MemoryStrategy::Inline,
                ..
            }
        )
    }));
    let pair_plan = plan.value(pair).expect("pair plan");
    assert_eq!(pair_plan.shape.release(), ShapeRelease::NoDrop);
    assert!(matches!(
        pair_plan.aggregate.usage,
        AggregateUsage::Destructure { .. }
    ));
    // Every input fact has a keep/kill/derive transition and every decision has a fallback.
    for value in &plan.values {
        let record = plan.decision(value.decision).expect("decision exists");
        assert!(record.fallback.is_some());
        assert!(!record.rule.is_empty());
        let mut kinds: Vec<FactKind> = value
            .fact_transitions
            .iter()
            .map(|transition| transition.kind)
            .collect();
        kinds.sort_by_key(|kind| FactKind::ALL.iter().position(|k| k == kind).unwrap());
        for kind in FactKind::ALL {
            if value.input_facts.fact(kind).is_some() {
                assert!(
                    value
                        .fact_transitions
                        .iter()
                        .any(|transition| transition.kind == kind),
                    "missing transition for {kind:?}"
                );
            }
        }
        assert_eq!(record.fact_transitions, value.fact_transitions);
    }
    let source_result = eval_with_limit(&b.f, &[EvalValue::Int(4), EvalValue::Int(9)], 1000);
    let plan_result = interpret_plan(&plan, &[EvalValue::Int(4), EvalValue::Int(9)]);
    assert_eq!(source_result.outcome, plan_result.result.result.outcome);
    assert_eq!(
        plan_result.result.result.outcome,
        Outcome::Returned(EvalValue::Int(13))
    );
    assert_eq!(plan_result.plan_counts.rc_or_drop_ops(), 0);
}

#[test]
fn pure_data_read_only_loop_plans_borrowed_array_with_zero_rc_or_drop_ops() {
    // fn sum_loop(a: Array[Int], n: Int) -> Int
    // { let i = 0; let sum = 0; while i < n { sum = sum + a[i]; i = i + 1 } sum }
    let fixture = build_sum_loop();
    let plan = plans_for(&fixture.f, &FunctionMetadata::new());
    let a_plan = plan.value(fixture.a).expect("array plan");
    assert!(matches!(
        a_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
    assert_eq!(a_plan.planned_facts.ownership, Some(Ownership::Borrowed));
    assert_eq!(a_plan.shape.release(), ShapeRelease::NoDrop);
    assert_eq!(plan.stats.reference_counted_values, 0);
    assert_eq!(plan.stats.rc_fallbacks, 0);
    assert_eq!(plan.stats.rc_dup_ops, 0);
    assert_eq!(plan.stats.rc_drop_ops, 0);
    let loop_blocks = loop_body_blocks(&plan.source, fixture.header).expect("loop header");
    let loop_counts = plan_op_counts_in_blocks(&plan, &loop_blocks);
    assert_eq!(loop_counts.rc_or_drop_ops(), 0, "{loop_counts:?}");
    assert_eq!(loop_counts.rc_dups, 0);
    assert_eq!(loop_counts.release_ops, 0);
    let args = [
        EvalValue::Array((1..=8).map(EvalValue::Int).collect()),
        EvalValue::Int(8),
    ];
    let source = eval_with_limit(&fixture.f, &args, 10_000);
    let planned = interpret_plan(&plan, &args);
    assert_eq!(source.outcome, planned.result.result.outcome);
    assert_eq!(
        planned.result.result.outcome,
        Outcome::Returned(EvalValue::Int(36))
    );
    assert_eq!(planned.plan_counts.rc_or_drop_ops(), 0);
}

struct SumLoopFixture {
    f: Function,
    a: ValueId,
    header: BlockId,
}

fn build_sum_loop() -> SumLoopFixture {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("sum_loop", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let header = b.block("header");
    let guard = b.block("guard");
    let body = b.block("body");
    let exit = b.block("exit");
    let defect = b.defect_block("oob", DefectKind::IndexOutOfBounds);
    b.br(entry, header, vec![a, zero, zero]);
    let mut arr_facts = array_facts(Type::Int, Some(Ownership::Shared), Some(layout), Vec::new());
    arr_facts.effects = None;
    arr_facts.defects = None;
    let arr = b.block_param(header, "arr", arr_facts);
    let mut int_param_facts = int_facts();
    int_param_facts.effects = None;
    int_param_facts.defects = None;
    let i = b.block_param(header, "i", int_param_facts.clone());
    let sum = b.block_param(header, "sum", int_param_facts.clone());
    let exit_sum = b.block_param(exit, "sum", int_param_facts);
    let cond_loop = b.bin(header, BinaryOp::Lt, i, n);
    b.cond_br(
        header,
        cond_loop,
        Branch::new(guard, Vec::new()),
        Branch::new(exit, vec![sum]),
    );
    let len = b.array_len(guard, arr);
    let cond_bounds = b.bin(guard, BinaryOp::Lt, i, len);
    b.guard_br(
        guard,
        cond_bounds,
        Branch::new(body, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let op = InstOp::ArrayGet {
        array: arr,
        index: i,
        guard: cond_bounds,
    };
    let mut get_facts = base_facts(Type::Int, Repr::Scalar(Scalar::I32));
    get_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    get_facts.defects = Some(Row::pure());
    let elem = b.alloc("get", get_facts);
    b.emit(body, Some(elem), op);
    let sum2 = b.bin(body, BinaryOp::Add, sum, elem);
    let one = b.c_int(body, 1);
    let i2 = b.bin(body, BinaryOp::Add, i, one);
    b.br(body, header, vec![arr, i2, sum2]);
    b.ret(exit, exit_sum);
    SumLoopFixture { f: b.f, a, header }
}

#[test]
fn nbody_record_array_plans_inline_layout_without_rc() {
    // Body = Record[Float; 7]; fn energy_first(bodies: Array[Body], n: Int) -> Float sums
    // field 0 of each body over the loop.
    let body_ty = Type::Record(vec![Type::Float; 7]);
    let layout = ArrayElementLayout::InlineAggregate {
        fields: vec![Repr::Scalar(Scalar::F64); 7],
    };
    let mut b = B::new("energy_first", Type::Float);
    let bodies = b.param(
        "bodies",
        array_facts(
            body_ty.clone(),
            Some(Ownership::Shared),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let zero_f = b.c_float(entry, 0.0);
    let header = b.block("header");
    let guard_block = b.block("guard");
    let body_block = b.block("body");
    let exit = b.block("exit");
    let defect = b.defect_block("oob", DefectKind::IndexOutOfBounds);
    b.br(entry, header, vec![bodies, zero, zero_f]);
    let mut arr_facts = array_facts(
        body_ty.clone(),
        Some(Ownership::Shared),
        Some(layout.clone()),
        Vec::new(),
    );
    arr_facts.effects = None;
    arr_facts.defects = None;
    let arr = b.block_param(header, "arr", arr_facts);
    let mut int_param_facts = int_facts();
    int_param_facts.effects = None;
    int_param_facts.defects = None;
    let i = b.block_param(header, "i", int_param_facts.clone());
    let mut float_param_facts = float_facts();
    float_param_facts.effects = None;
    float_param_facts.defects = None;
    let acc = b.block_param(header, "acc", float_param_facts.clone());
    let exit_acc = b.block_param(exit, "out", float_param_facts);
    let loop_cond = b.bin(header, BinaryOp::Lt, i, n);
    b.cond_br(
        header,
        loop_cond,
        Branch::new(guard_block, Vec::new()),
        Branch::new(exit, vec![acc]),
    );
    let len = b.array_len(guard_block, arr);
    let bounds = b.bin(guard_block, BinaryOp::Lt, i, len);
    b.guard_br(
        guard_block,
        bounds,
        Branch::new(body_block, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let get_op = InstOp::ArrayGet {
        array: arr,
        index: i,
        guard: bounds,
    };
    let mut get_facts = result_facts(
        &get_op,
        body_ty.clone(),
        Repr::InlineAggregate,
        None,
        None,
        Vec::new(),
    );
    get_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    get_facts.defects = Some(Row::pure());
    let body_val = b.alloc("body_val", get_facts);
    b.emit(body_block, Some(body_val), get_op);
    let x = b.record_get(body_block, body_val, 0, Type::Float);
    let acc2 = b.float_bin(body_block, FloatOp::Add, acc, x);
    let one = b.c_int(body_block, 1);
    let i2 = b.bin(body_block, BinaryOp::Add, i, one);
    b.br(body_block, header, vec![arr, i2, acc2]);
    b.ret(exit, exit_acc);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    let bodies_plan = plan.value(bodies).expect("bodies plan");
    assert!(matches!(
        bodies_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
    match &bodies_plan.shape {
        ShapePlan::Array {
            layout, element, ..
        } => {
            assert_eq!(
                layout,
                &ArrayElementLayout::InlineAggregate {
                    fields: vec![Repr::Scalar(Scalar::F64); 7]
                }
            );
            match &**element {
                ShapePlan::Record {
                    fields, release, ..
                } => {
                    assert_eq!(fields.len(), 7);
                    assert!(fields.iter().all(|field| matches!(
                        field,
                        ShapePlan::Scalar {
                            repr: Repr::Scalar(Scalar::F64),
                            release: ShapeRelease::NoDrop
                        }
                    )));
                    assert_eq!(*release, ShapeRelease::NoDrop);
                }
                other => panic!("element shape is not a record: {other:?}"),
            }
        }
        other => panic!("bodies shape is not an array: {other:?}"),
    }
    assert_eq!(plan.stats.reference_counted_values, 0);
    assert_eq!(plan.stats.rc_dup_ops, 0);
    assert_eq!(plan.stats.rc_drop_ops, 0);
    let loop_blocks = loop_body_blocks(&plan.source, header).expect("loop header");
    assert_eq!(
        plan_op_counts_in_blocks(&plan, &loop_blocks).rc_or_drop_ops(),
        0
    );
    let bodies_value = EvalValue::Array(vec![
        EvalValue::Record(vec![EvalValue::Float(1.0); 7]),
        EvalValue::Record(vec![EvalValue::Float(2.5); 7]),
    ]);
    let args = [bodies_value, EvalValue::Int(2)];
    let source = eval_with_limit(&b.f, &args, 10_000);
    let planned = interpret_plan(&plan, &args);
    assert_eq!(source.outcome, planned.result.result.outcome);
    match planned.result.result.outcome {
        Outcome::Returned(EvalValue::Float(value)) => assert_eq!(value.to_bits(), 3.5f64.to_bits()),
        other => panic!("unexpected outcome {other:?}"),
    }
    assert_eq!(planned.plan_counts.rc_or_drop_ops(), 0);
}

#[test]
fn nested_array_shapes_are_explicit_and_read_only_plan_borrows_without_rc() {
    // fn first_inner(a: Array[Array[Int]]) -> Int { return a[0][0] }
    let mut b = B::new("first_inner", Type::Int);
    let inner_layout = ArrayElementLayout::Word;
    let outer_layout = ArrayElementLayout::Word;
    let a = b.param(
        "a",
        array_facts(
            Type::Array(Box::new(Type::Int)),
            Some(Ownership::Shared),
            Some(outer_layout.clone()),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let len_outer = b.array_len(entry, a);
    let outer_cond = b.bin(entry, BinaryOp::Lt, zero, len_outer);
    let outer_pass = b.block("outer_pass");
    let outer_defect = b.defect_block("oob_outer", DefectKind::IndexOutOfBounds);
    b.guard_br(
        entry,
        outer_cond,
        Branch::new(outer_pass, Vec::new()),
        Branch::new(outer_defect, Vec::new()),
    );
    let outer_get_op = InstOp::ArrayGet {
        array: a,
        index: zero,
        guard: outer_cond,
    };
    let mut inner_facts = result_facts(
        &outer_get_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Shared),
        Some(inner_layout.clone()),
        Vec::new(),
    );
    inner_facts.ownership = Some(Ownership::Shared);
    inner_facts.element_layout = Some(inner_layout);
    let inner = b.alloc("inner", inner_facts);
    b.emit(outer_pass, Some(inner), outer_get_op);
    let len_inner = b.array_len(outer_pass, inner);
    let inner_cond = b.bin(outer_pass, BinaryOp::Lt, zero, len_inner);
    let inner_pass = b.block("inner_pass");
    let inner_defect = b.defect_block("oob_inner", DefectKind::IndexOutOfBounds);
    b.guard_br(
        outer_pass,
        inner_cond,
        Branch::new(inner_pass, Vec::new()),
        Branch::new(inner_defect, Vec::new()),
    );
    let inner_get_op = InstOp::ArrayGet {
        array: inner,
        index: zero,
        guard: inner_cond,
    };
    let mut val_facts = result_facts(
        &inner_get_op,
        Type::Int,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    val_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    val_facts.defects = Some(Row::pure());
    let val = b.alloc("val", val_facts);
    b.emit(inner_pass, Some(val), inner_get_op);
    b.ret(inner_pass, val);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    let a_plan = plan.value(a).expect("outer plan");
    match &a_plan.shape {
        ShapePlan::Array {
            layout, element, ..
        } => {
            assert_eq!(layout, &ArrayElementLayout::Word);
            match &**element {
                ShapePlan::Array {
                    layout: inner_l,
                    element: inner_e,
                    ..
                } => {
                    assert_eq!(inner_l, &ArrayElementLayout::Word);
                    assert!(matches!(
                        &**inner_e,
                        ShapePlan::Scalar {
                            repr: Repr::Scalar(Scalar::I32),
                            release: ShapeRelease::NoDrop
                        }
                    ));
                }
                other => panic!("nested element is not an array: {other:?}"),
            }
        }
        other => panic!("outer shape is not an array: {other:?}"),
    }
    assert!(matches!(
        a_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
    let inner_plan = plan.value(inner).expect("inner plan");
    assert!(matches!(
        inner_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
    assert_eq!(
        inner_plan.planned_facts.ownership,
        Some(Ownership::Borrowed)
    );
    assert_eq!(plan.stats.reference_counted_values, 0);
    assert_eq!(plan.stats.rc_dup_ops, 0);
    assert_eq!(plan.stats.rc_drop_ops, 0);
    let args = [EvalValue::Array(vec![EvalValue::Array(vec![
        EvalValue::Int(5),
        EvalValue::Int(6),
    ])])];
    let source = eval_with_limit(&b.f, &args, 1000);
    let planned = interpret_plan(&plan, &args);
    assert_eq!(source.outcome, planned.result.result.outcome);
    assert_eq!(
        planned.result.result.outcome,
        Outcome::Returned(EvalValue::Int(5))
    );
}

#[test]
fn shared_read_only_value_aliases_share_without_rc_dup_and_preserves_semantics() {
    // fn read_shared(a: Array[Int]) -> Int { let al = Array.size(a); ... }
    // Use a guarded read on a and on Share(a); both only read.
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("read_shared", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let len = b.array_len(entry, a);
    let bounds = b.bin(entry, BinaryOp::Lt, zero, len);
    let pass = b.block("pass");
    let defect = b.defect_block("oob", DefectKind::IndexOutOfBounds);
    b.guard_br(
        entry,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let get1_op = InstOp::ArrayGet {
        array: a,
        index: zero,
        guard: bounds,
    };
    let mut get_facts = base_facts(Type::Int, Repr::Scalar(Scalar::I32));
    get_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    get_facts.defects = Some(Row::pure());
    let first = b.alloc("first", get_facts.clone());
    b.emit(pass, Some(first), get1_op);
    let shared_facts = array_facts(Type::Int, Some(Ownership::Owned), Some(layout), Vec::new());
    let shared = b.share(pass, a, &shared_facts);
    let get2_op = InstOp::ArrayGet {
        array: shared,
        index: zero,
        guard: bounds,
    };
    let second = b.alloc("second", get_facts);
    b.emit(pass, Some(second), get2_op);
    let sum = b.bin(pass, BinaryOp::Add, first, second);
    b.ret(pass, sum);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    assert!(matches!(
        plan.value(a).unwrap().strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
    assert!(matches!(
        plan.value(shared).unwrap().strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
    assert_eq!(plan.stats.rc_dup_ops, 0);
    assert_eq!(plan.stats.rc_drop_ops, 0);
    assert!(plan.blocks.iter().flat_map(|block| &block.ops).any(|op| {
        matches!(
            op,
            PlanOp::Alias {
                source_index,
                value,
                ..
            } if *source_index == 1 && *value == a
        )
    }));
    let args = [EvalValue::Array(vec![EvalValue::Int(21)])];
    let source = eval_with_limit(&b.f, &args, 1000);
    let planned = interpret_plan(&plan, &args);
    assert_eq!(source.outcome, planned.result.result.outcome);
    assert_eq!(
        planned.result.result.outcome,
        Outcome::Returned(EvalValue::Int(42))
    );
}

#[test]
fn finalizer_and_with_release_fallbacks_preserve_exact_release_and_observation_order() {
    // fn resource(a: Array[Int], s: String) -> Int
    // { observe WithRelease "open"; Drop a; observe WithRelease "close"; Drop s; 0 }
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("resource", Type::Int);
    let a = b.param(
        "a",
        array_facts(Type::Int, Some(Ownership::Owned), Some(layout), Vec::new()),
    );
    let mut string_facts = base_facts(Type::String, Repr::Ref);
    string_facts.ownership = Some(Ownership::Owned);
    let s = b.param("s", string_facts);
    let entry = b.f.entry;
    b.observe(entry, EventKind::WithRelease, Some("open"));
    b.drop_value(entry, a);
    b.observe(entry, EventKind::WithRelease, Some("close"));
    b.drop_value(entry, s);
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let metadata = FunctionMetadata::new()
        .with_type_obligations(
            Type::Array(Box::new(Type::Int)),
            Obligations::pure_data().with_finalizer(),
        )
        .with_type_obligations(Type::String, Obligations::pure_data().with_with_release());
    let plan = plans_for(&b.f, &metadata);
    let a_plan = plan.value(a).unwrap();
    assert!(matches!(
        a_plan.strategy,
        StrategyPlan::RcFallback { ref reason, .. }
            if reason.code == FallbackCode::FinalizerObligation
    ));
    assert_eq!(a_plan.shape.release(), ShapeRelease::ReferenceCounted);
    let s_plan = plan.value(s).unwrap();
    assert!(matches!(
        s_plan.strategy,
        StrategyPlan::RcFallback { ref reason, .. }
            if reason.code == FallbackCode::WithReleaseObligation
    ));
    assert_eq!(plan.release_points.len(), 4);
    assert_eq!(
        plan.release_points
            .iter()
            .map(|point| (point.obligation, point.preserved))
            .collect::<Vec<_>>(),
        vec![
            (ReleaseObligation::WithRelease, true),
            (ReleaseObligation::Finalizer, true),
            (ReleaseObligation::WithRelease, true),
            (ReleaseObligation::WithRelease, true),
        ]
    );
    let op_kinds: Vec<&str> = plan.blocks[0]
        .ops
        .iter()
        .map(|op| match op {
            PlanOp::Observe { .. } => "observe",
            PlanOp::Release { .. } => "release",
            PlanOp::ElideDrop { .. } => "elide",
            PlanOp::Source { .. } => "source",
            PlanOp::Alias { .. } => "alias",
            PlanOp::RcShare { .. } => "rc-share",
            PlanOp::RegionReset { .. } => "reset",
        })
        .collect();
    assert_eq!(
        op_kinds,
        vec!["observe", "release", "observe", "release", "source"]
    );
    assert_eq!(
        a_plan.release,
        ReleasePlan::Explicit {
            sites: vec![1],
            reason: SmolStr::from("reference-counted fallback preserves explicit releases"),
        }
    );
    let args = [
        EvalValue::Array(vec![EvalValue::Int(1)]),
        EvalValue::String("x".to_owned()),
    ];
    let source_trace = eval_traced_with_limit(&b.f, &args, 1000);
    let planned = interpret_plan(&plan, &args);
    assert_eq!(source_trace.result.outcome, planned.result.result.outcome);
    assert_eq!(source_trace.trace, planned.result.trace);
    let expected = vec![
        TraceEvent::Observation {
            kind: EventKind::WithRelease,
            order: OrderToken(0),
            detail: Some(SmolStr::from("open")),
        },
        TraceEvent::Drop { value: a },
        TraceEvent::Observation {
            kind: EventKind::WithRelease,
            order: OrderToken(1),
            detail: Some(SmolStr::from("close")),
        },
        TraceEvent::Drop { value: s },
    ];
    assert_eq!(planned.result.trace, expected);
    assert_eq!(plan.stats.rc_fallbacks, 2);
}

#[test]
fn unknown_escape_and_boundary_obligations_deopt_with_explicit_reasons() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("unknown_escape", Type::Int);
    let a = b.param(
        "a",
        array_facts(Type::Int, Some(Ownership::Shared), Some(layout), Vec::new()),
    );
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let _ = a;
    let out = b.bin(entry, BinaryOp::Add, n, zero);
    b.ret(entry, out);
    verify(&b.f).unwrap();
    let metadata = FunctionMetadata::new().with_escape(a, EscapeState::Unknown);
    let plan = plan_function(&b.f, &metadata, &CostModel::default()).unwrap();
    verify_plan_function(&plan).unwrap_or_else(|errors| {
        panic!(
            "{:?}",
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    let a_plan = plan.value(a).unwrap();
    assert!(matches!(
        a_plan.strategy,
        StrategyPlan::Deopt { ref reason } if reason.code == FallbackCode::EscapeUnknown
    ));
    assert!(a_plan.fact_transitions.iter().all(|transition| matches!(
        transition.action,
        PlanFactAction::Keep | PlanFactAction::Kill { .. } | PlanFactAction::Derive { .. }
    )));
    let record = plan.decision(a_plan.decision).unwrap();
    assert!(matches!(
        &record.fallback,
        Some(FallbackPlan::Deopt { reason }) if reason.code == FallbackCode::EscapeUnknown
    ));
    assert!(plan.stats.deopts >= 1);

    let mut b2 = B::new("boundary", Type::Int);
    let s = b2.param("s", base_facts(Type::String, Repr::Ref));
    let entry2 = b2.f.entry;
    let _ = s;
    let zero2 = b2.c_int(entry2, 0);
    b2.ret(entry2, zero2);
    verify(&b2.f).unwrap();
    let metadata2 = FunctionMetadata::new()
        .with_value_obligations(s, Obligations::pure_data().with_host_boundary());
    let plan2 = plans_for(&b2.f, &metadata2);
    assert!(matches!(
        plan2.value(s).unwrap().strategy,
        StrategyPlan::Deopt { ref reason } if reason.code == FallbackCode::HostBoundary
    ));
}

fn plan_module_checked(input: PlanInput, model: &CostModel) -> PlanModule {
    for function in &input.functions {
        verify(&function.function).expect("source function verifies");
    }
    let module = plan_module(&input, model).expect("module plans");
    verify_plan(&module).unwrap_or_else(|errors| {
        panic!(
            "module plan verifies: {:#?}",
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    module
}

fn fresh_function(name: &str) -> (Function, ValueId, ValueId) {
    // fn f() -> Int { let a = Array.repeat(0, 4); let len = Array.size(a); Drop a; len }
    let mut b = B::new(name, Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, ArrayElementLayout::Word);
    let len = b.array_len(entry, arr);
    b.drop_value(entry, arr);
    b.ret(entry, len);
    (b.f, arr, zero)
}

fn build_region_loop() -> (Function, BlockId, ValueId) {
    // fn region_loop(n: Int) -> Int
    // { let i = 0; let total = 0; while i < n { a = Array.repeat(i, 4); total += Array.size(a); i += 1 } total }
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_loop", Type::Int);
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    b.br(entry, header, vec![zero, zero]);
    let mut int_block_facts = int_facts();
    int_block_facts.effects = None;
    int_block_facts.defects = None;
    let i = b.block_param(header, "i", int_block_facts.clone());
    let total = b.block_param(header, "total", int_block_facts.clone());
    let out = b.block_param(exit, "out", int_block_facts);
    let cond = b.bin(header, BinaryOp::Lt, i, n);
    b.cond_br(
        header,
        cond,
        Branch::new(body, Vec::new()),
        Branch::new(exit, vec![total]),
    );
    let four = b.c_int(body, 4);
    let arr = b.array_repeat(body, i, four, Type::Int, layout);
    let len = b.array_len(body, arr);
    let total2 = b.bin(body, BinaryOp::Add, total, len);
    let one = b.c_int(body, 1);
    let i2 = b.bin(body, BinaryOp::Add, i, one);
    b.br(body, header, vec![i2, total2]);
    b.ret(exit, out);
    (b.f, header, arr)
}

#[test]
fn fresh_nonescaping_allocation_plans_loop_region_and_elides_pure_drop() {
    let (function, header, _) = build_region_loop();
    let plan = plans_for(&function, &FunctionMetadata::new());
    let arr_value = plan
        .values
        .iter()
        .find(|value| {
            matches!(
                value.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(_),
                    ..
                }
            )
        })
        .expect("a region-strategy value");
    let StrategyPlan::Selected {
        strategy: MemoryStrategy::Region(region),
        cost,
        ..
    } = arr_value.strategy
    else {
        unreachable!();
    };
    let plan_region = plan
        .regions
        .iter()
        .find(|entry| entry.id == region)
        .expect("plan region exists");
    assert_eq!(plan_region.kind, RegionKind::LoopIteration);
    assert_eq!(plan_region.scope_block, Some(header));
    assert!(plan_region.created_by_plan);
    assert_eq!(arr_value.shape.release(), ShapeRelease::RegionBulk);
    assert_eq!(arr_value.planned_facts.repr, Repr::Region);
    assert_eq!(
        arr_value.release,
        ReleasePlan::RegionReclaimed {
            region,
            reason: SmolStr::from("pure-data storage is reclaimed at region reset")
        }
    );
    assert!(cost > 0);
    let header_block = plan
        .blocks
        .iter()
        .find(|block| block.block == header)
        .expect("header plan block");
    assert!(header_block.ops.iter().any(|op| matches!(
        op,
        PlanOp::RegionReset { region: r, .. } if *r == region
    )));
    assert_eq!(plan.stats.reference_counted_values, 0);
    assert_eq!(plan.stats.rc_dup_ops, 0);
    assert_eq!(plan.stats.rc_drop_ops, 0);
    let args = [EvalValue::Int(5)];
    let source = eval_with_limit(&function, &args, 10_000);
    let planned = interpret_plan(&plan, &args);
    assert_eq!(source.outcome, planned.result.result.outcome);
    assert_eq!(
        planned.result.result.outcome,
        Outcome::Returned(EvalValue::Int(20))
    );

    // A pure-data Drop in a non-escaping allocation is discharged by the region reset.
    let (fresh, _, _) = fresh_function("fresh_drop");
    let fresh_plan = plans_for(&fresh, &FunctionMetadata::new());
    let arr_plan = fresh_plan
        .values
        .iter()
        .find(|value| matches!(value.ty, Type::Array(_)))
        .expect("array plan");
    assert!(matches!(
        arr_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    ));
    assert_eq!(
        arr_plan.release,
        ReleasePlan::RegionReclaimed {
            region: match arr_plan.strategy {
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(region),
                    ..
                } => region,
                _ => unreachable!(),
            },
            reason: SmolStr::from("pure-data storage is reclaimed at region reset"),
        }
    );
    assert_eq!(fresh_plan.stats.elided_drops, 1);
    assert_eq!(fresh_plan.stats.rc_drop_ops, 0);
    assert!(fresh_plan.release_points.iter().any(|point| {
        matches!(point.kind, ReleaseKind::Drop { .. })
            && point.obligation == ReleaseObligation::RegionBulk
            && !point.preserved
    }));
    let source = eval_with_limit(&fresh, &[], 1000);
    let planned = interpret_plan(&fresh_plan, &[]);
    assert_eq!(source.outcome, planned.result.result.outcome);
    assert_eq!(
        planned.result.result.outcome,
        Outcome::Returned(EvalValue::Int(4))
    );
}

fn build_unique_store(name: &str) -> (Function, ValueId) {
    // fn f(a: Unique Array[Int]) -> Array[Int] { a[0] = 7; return a }
    let layout = ArrayElementLayout::Word;
    let mut b = B::new(name, Type::Array(Box::new(Type::Int)));
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let len = b.array_len(entry, a);
    let bounds = b.bin(entry, BinaryOp::Lt, zero, len);
    let pass = b.block("pass");
    let defect = b.defect_block("oob", DefectKind::IndexOutOfBounds);
    b.guard_br(
        entry,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let seven = b.c_int(pass, 7);
    let set_op = InstOp::ArraySetUnique {
        array: a,
        index: zero,
        value: seven,
        bounds_guard: bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        Vec::new(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    set_facts.defects = Some(Row::pure());
    let result = b.alloc("set", set_facts);
    b.emit(pass, Some(result), set_op);
    b.ret(pass, result);
    (b.f, a)
}

#[test]
fn unique_aggregate_mutation_plans_in_place_unique_and_reuses_aggregate() {
    let (function, a) = build_unique_store("unique_store");
    let plan = plans_for(&function, &FunctionMetadata::new());
    let a_plan = plan.value(a).expect("a plan");
    assert!(matches!(
        a_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Unique,
            ..
        }
    ));
    assert!(
        a_plan
            .fact_transitions
            .iter()
            .any(|transition| transition.kind == FactKind::Ownership
                && transition.action == PlanFactAction::Keep)
    );
    assert_eq!(a_plan.shape.release(), ShapeRelease::UniqueRelease);
    let result_value = plan
        .values
        .iter()
        .find(|value| {
            value.value != a
                && matches!(value.ty, Type::Array(_))
                && matches!(
                    value.strategy,
                    StrategyPlan::Selected {
                        strategy: MemoryStrategy::Unique,
                        ..
                    }
                )
        })
        .expect("unique set result plan");
    assert_eq!(result_value.shape.release(), ShapeRelease::UniqueRelease);
    assert_eq!(plan.stats.reference_counted_values, 0);
    assert_eq!(plan.stats.rc_dup_ops, 0);
    assert_eq!(plan.stats.rc_drop_ops, 0);
    let args = [EvalValue::Array(vec![
        EvalValue::Int(1),
        EvalValue::Int(2),
        EvalValue::Int(3),
    ])];
    let source = eval_with_limit(&function, &args, 1000);
    let planned = interpret_plan(&plan, &args);
    assert_eq!(source.outcome, planned.result.result.outcome);
    assert_eq!(
        planned.result.result.outcome,
        Outcome::Returned(EvalValue::Array(vec![
            EvalValue::Int(7),
            EvalValue::Int(2),
            EvalValue::Int(3)
        ]))
    );

    // Fresh unique aggregate mutated in place: aggregate reuse is selected and mutually
    // exclusive with destructuring.
    let mut b = B::new("reuse_array", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, ArrayElementLayout::Word);
    let len = b.array_len(entry, arr);
    let bounds = b.bin(entry, BinaryOp::Lt, zero, len);
    let pass = b.block("pass");
    let defect = b.defect_block("oob", DefectKind::IndexOutOfBounds);
    b.guard_br(
        entry,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let seven = b.c_int(pass, 7);
    let set_op = InstOp::ArraySetUnique {
        array: arr,
        index: zero,
        value: seven,
        bounds_guard: bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(ArrayElementLayout::Word),
        b.f.values[arr].facts.sizes.clone(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    set_facts.defects = Some(Row::pure());
    let set_result = b.alloc("set", set_facts);
    b.emit(pass, Some(set_result), set_op);
    b.ret(pass, len);
    let reuse_plan = plans_for(&b.f, &FunctionMetadata::new());
    let arr_plan = reuse_plan.value(arr).expect("array plan");
    assert!(matches!(
        arr_plan.aggregate.usage,
        AggregateUsage::ReuseInPlace { .. }
    ));
    assert!(!matches!(
        arr_plan.aggregate.usage,
        AggregateUsage::Destructure { .. }
    ));
    assert_eq!(reuse_plan.stats.aggregate_reuses, 1);
    let source = eval_with_limit(&b.f, &[], 1000);
    let planned = interpret_plan(&reuse_plan, &[]);
    assert_eq!(source.outcome, planned.result.result.outcome);
    assert_eq!(
        planned.result.result.outcome,
        Outcome::Returned(EvalValue::Int(4))
    );
}

#[test]
fn plan_is_deterministic_and_cost_model_selects_between_region_and_unique() {
    let (function, _, _) = fresh_function("cost_model");
    let metadata = FunctionMetadata::new();
    let first = plan_function(&function, &metadata, &CostModel::default()).unwrap();
    let second = plan_function(&function, &metadata, &CostModel::default()).unwrap();
    assert_eq!(first, second);
    verify_plan_function(&first).unwrap();
    let arr_plan = first
        .values
        .iter()
        .find(|value| matches!(value.ty, Type::Array(_)))
        .expect("array plan");
    assert!(matches!(
        arr_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    ));
    let region_cost = arr_plan.strategy.cost().unwrap();

    let expensive_region = CostModel {
        region_alloc: 100,
        region_function_reset: 100,
        region_loop_reset: 100,
        unique_value: 1,
        release_point: 0,
        ..CostModel::default()
    };
    let mut input = PlanInput::new();
    input.add_function(function);
    let module = plan_module_checked(input.clone(), &expensive_region);
    let module_again = plan_module_checked(input, &expensive_region);
    assert_eq!(module, module_again);
    assert_eq!(module.report(), module_again.report());
    let arr_plan = module.functions[0]
        .values
        .iter()
        .find(|value| matches!(value.ty, Type::Array(_)))
        .expect("array plan");
    assert!(matches!(
        arr_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Unique,
            ..
        }
    ));
    let unique_cost = arr_plan.strategy.cost().unwrap();
    assert!(unique_cost < region_cost);
    assert!(module.report().contains("stats:"));
}

#[test]
fn type_obligations_propagate_through_records_and_force_rc_fallback() {
    let mut b = B::new("record_finalizer", Type::Int);
    let ty = Type::Record(vec![Type::String]);
    let mut facts = base_facts(ty.clone(), Repr::InlineAggregate);
    facts.ownership = Some(Ownership::Owned);
    let r = b.param("r", facts);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let _ = r;
    b.ret(entry, zero);
    verify(&b.f).unwrap();
    let metadata = FunctionMetadata::new()
        .with_type_obligations(Type::String, Obligations::pure_data().with_finalizer());
    let plan = plan_function(&b.f, &metadata, &CostModel::default()).unwrap();
    verify_plan_function(&plan).unwrap_or_else(|errors| {
        panic!(
            "{:?}",
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    let r_plan = plan.value(r).unwrap();
    assert!(matches!(
        r_plan.strategy,
        StrategyPlan::RcFallback { ref reason, .. }
            if reason.code == FallbackCode::FinalizerObligation
    ));
    assert_eq!(r_plan.shape.release(), ShapeRelease::ReferenceCounted);
    assert_eq!(r_plan.planned_facts.repr, Repr::Ref);
    assert_eq!(plan.stats.reference_counted_values, 1);
}

#[test]
fn direct_call_borrows_read_only_argument_and_transfers_unique_when_total() {
    // Module [callee_read, caller_read, callee_write, caller_write].
    let mut input = PlanInput::new();
    let layout = ArrayElementLayout::Word;

    let mut callee_read = B::new("read_len", Type::Int);
    let ca = callee_read.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let c_entry = callee_read.f.entry;
    let len = callee_read.array_len(c_entry, ca);
    callee_read.ret(c_entry, len);
    let read_callee = input.add_function(callee_read.f);

    let mut caller_read = B::new("caller_read", Type::Int);
    let ra = caller_read.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let r_entry = caller_read.f.entry;
    let zero = caller_read.c_int(r_entry, 0);
    caller_read.ret(r_entry, zero);
    let read_caller = input.add_function(caller_read.f);
    input.add_call(CallSiteInput::direct(read_caller, read_callee, vec![ra]).with_block(r_entry));

    let mut callee_write = B::new("write_first", Type::Int);
    let wa = callee_write.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let w_entry = callee_write.f.entry;
    let w_zero = callee_write.c_int(w_entry, 0);
    let w_len = callee_write.array_len(w_entry, wa);
    let w_bounds = callee_write.bin(w_entry, BinaryOp::Lt, w_zero, w_len);
    let w_pass = callee_write.block("pass");
    let w_defect = callee_write.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee_write.guard_br(
        w_entry,
        w_bounds,
        Branch::new(w_pass, Vec::new()),
        Branch::new(w_defect, Vec::new()),
    );
    let seven = callee_write.c_int(w_pass, 7);
    let set_op = InstOp::ArraySetUnique {
        array: wa,
        index: w_zero,
        value: seven,
        bounds_guard: w_bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    set_facts.defects = Some(Row::pure());
    let w_result = callee_write.alloc("set", set_facts);
    callee_write.emit(w_pass, Some(w_result), set_op);
    let ret_zero = callee_write.c_int(w_pass, 0);
    callee_write.ret(w_pass, ret_zero);
    let write_callee = input.add_function(callee_write.f);

    let mut caller_write = B::new("caller_write", Type::Int);
    let xw = caller_write.param(
        "a",
        array_facts(Type::Int, Some(Ownership::Unique), Some(layout), Vec::new()),
    );
    let cw_entry = caller_write.f.entry;
    let cw_zero = caller_write.c_int(cw_entry, 0);
    caller_write.ret(cw_entry, cw_zero);
    let write_caller = input.add_function(caller_write.f);
    input
        .add_call(CallSiteInput::direct(write_caller, write_callee, vec![xw]).with_block(cw_entry));

    let module = plan_module_checked(input.clone(), &CostModel::default());
    assert_eq!(
        module.functions[read_callee].params[0].convention,
        Convention::Borrowed
    );
    assert_eq!(
        module.functions[read_caller].params[0].convention,
        Convention::Borrowed
    );
    assert_eq!(
        module.calls[0].arg_conventions[0].convention,
        Convention::Borrowed
    );
    assert!(matches!(
        module.calls[0].specialization,
        CallSpecialization::Borrowed { .. }
    ));
    assert_eq!(
        module.functions[write_callee].params[0].convention,
        Convention::Unique
    );
    assert_eq!(
        module.functions[write_caller].params[0].convention,
        Convention::Unique
    );
    assert_eq!(
        module.calls[1].arg_conventions[0].convention,
        Convention::Unique
    );
    assert!(matches!(
        module.calls[1].specialization,
        CallSpecialization::Unique { .. }
    ));
    assert_eq!(module.stats.call_sites, 2);
    assert_eq!(module.stats.specialized_calls, 2);
    assert_eq!(module.stats.call_fallbacks, 0);
    assert_eq!(
        module.functions[read_callee].stats.reference_counted_values,
        0
    );
    assert_eq!(
        module.functions[write_callee]
            .stats
            .reference_counted_values,
        0
    );
}

fn unique_call_input(call: impl FnOnce(CallSiteInput) -> CallSiteInput) -> PlanInput {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("write_first", Type::Int);
    let a = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let entry = callee.f.entry;
    let zero = callee.c_int(entry, 0);
    let len = callee.array_len(entry, a);
    let bounds = callee.bin(entry, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let defect = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        entry,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let seven = callee.c_int(pass, 7);
    let set_op = InstOp::ArraySetUnique {
        array: a,
        index: zero,
        value: seven,
        bounds_guard: bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        Vec::new(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    set_facts.defects = Some(Row::pure());
    let result = callee.alloc("set", set_facts);
    callee.emit(pass, Some(result), set_op);
    let ret_zero = callee.c_int(pass, 0);
    callee.ret(pass, ret_zero);
    let callee_index = input.add_function(callee.f);

    let mut caller = B::new("caller_write", Type::Int);
    let x = caller.param(
        "a",
        array_facts(Type::Int, Some(Ownership::Unique), Some(layout), Vec::new()),
    );
    let caller_entry = caller.f.entry;
    let zero = caller.c_int(caller_entry, 0);
    caller.ret(caller_entry, zero);
    let caller_index = input.add_function(caller.f);
    let site =
        call(CallSiteInput::direct(caller_index, callee_index, vec![x]).with_block(caller_entry));
    input.add_call(site);
    input
}

#[test]
fn direct_call_fallbacks_cover_fail_suspend_escape_and_finalizer() {
    let fail_input = unique_call_input(|call| call.with_may_fail(ConstraintState::Known(true)));
    let fail_module = plan_module_checked(fail_input, &CostModel::default());
    assert_eq!(
        fail_module.functions[1].params[0].convention,
        Convention::ReferenceCounted
    );
    assert_eq!(
        fail_module.functions[0].params[0].convention,
        Convention::ReferenceCounted
    );
    assert!(matches!(
        fail_module.calls[0].specialization,
        CallSpecialization::RcFallback { ref reason }
            if reason.code == FallbackCode::MayFail
    ));
    assert!(matches!(
        fail_module.functions[1].value(fail_module.functions[1].source.params[0]).unwrap().strategy,
        StrategyPlan::RcFallback { ref reason, .. } if reason.code == FallbackCode::MayFail
    ));

    let suspend_input = unique_call_input(|call| call.with_may_suspend(ConstraintState::Unknown));
    let suspend_module = plan_module_checked(suspend_input, &CostModel::default());
    assert_eq!(
        suspend_module.functions[1].params[0].convention,
        Convention::Deopt
    );
    assert_eq!(
        suspend_module.functions[0].params[0].convention,
        Convention::Deopt
    );
    assert!(matches!(
        suspend_module.calls[0].specialization,
        CallSpecialization::Deopt { ref reason } if reason.code == FallbackCode::UnknownConstraint
    ));

    let escape_input = unique_call_input(|call| call.with_arg_escape(0, EscapeState::Escaping));
    let escape_module = plan_module_checked(escape_input, &CostModel::default());
    assert_eq!(
        escape_module.functions[1].params[0].convention,
        Convention::ReferenceCounted
    );
    assert!(matches!(
        escape_module.calls[0].specialization,
        CallSpecialization::RcFallback { ref reason } if reason.code == FallbackCode::Escaping
    ));

    // Finalizer obligation on the argument type reaches both caller value plan and convention.
    let mut finalizer_input = unique_call_input(|call| call);
    for function in &mut finalizer_input.functions {
        function.metadata.type_obligations.push((
            Type::Array(Box::new(Type::Int)),
            Obligations::pure_data().with_finalizer(),
        ));
    }
    let finalizer_module = plan_module_checked(finalizer_input, &CostModel::default());
    assert_eq!(
        finalizer_module.functions[1].params[0].convention,
        Convention::ReferenceCounted
    );
    assert!(matches!(
        finalizer_module.calls[0].specialization,
        CallSpecialization::RcFallback { ref reason }
            if reason.code == FallbackCode::FinalizerObligation
    ));
}

#[test]
fn direct_call_region_transfer_matches_caller_and_callee_and_verifies() {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("read_len", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let clen = callee.array_len(centry, ca);
    callee.ret(centry, clen);
    let callee_index = input.add_function(callee.f);

    let mut caller = B::new("make_and_call", Type::Int);
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    let four = caller.c_int(entry, 4);
    let arr = caller.array_repeat(entry, zero, four, Type::Int, layout);
    let out = caller.c_int(entry, 0);
    caller.ret(entry, out);
    let caller_index = input.add_function(caller.f);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, vec![arr]).with_block(entry));

    let module = plan_module_checked(input, &CostModel::default());
    let caller_arr = module.functions[caller_index]
        .value(arr)
        .expect("array plan");
    assert!(matches!(
        caller_arr.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    ));
    assert!(matches!(
        module.functions[callee_index].params[0].convention,
        Convention::Region(_)
    ));
    assert!(matches!(
        module.calls[0].arg_conventions[0].convention,
        Convention::Region(_)
    ));
    assert!(matches!(
        module.calls[0].specialization,
        CallSpecialization::Region { .. }
    ));
    assert_eq!(module.stats.region_values, 1);
    assert_eq!(module.functions[caller_index].stats.rc_fallbacks, 0);
    assert_eq!(module.functions[caller_index].stats.deopts, 0);
}

fn simple_identity_plan() -> (PlanFunction, ValueId) {
    // fn id(x: Int) -> Int { x }
    let mut b = B::new("id", Type::Int);
    let x = b.param("x", int_facts());
    let entry = b.f.entry;
    b.ret(entry, x);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    (plan, x)
}

fn finalizer_plan() -> (PlanFunction, ValueId) {
    // fn release(a: Array[Int]) -> Int { Drop a; 0 }
    let mut b = B::new("release", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    b.drop_value(entry, a);
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let metadata = FunctionMetadata::new()
        .with_value_obligations(a, Obligations::pure_data().with_finalizer());
    let plan = plans_for(&b.f, &metadata);
    (plan, a)
}

fn with_release_plan() -> PlanFunction {
    // fn with_release(s: String) -> Int
    // { observe WithRelease "open"; Drop s; observe WithRelease "close"; 0 }
    let mut b = B::new("with_release", Type::Int);
    let s = b.param("s", {
        let mut f = base_facts(Type::String, Repr::Ref);
        f.ownership = Some(Ownership::Owned);
        f
    });
    let entry = b.f.entry;
    b.observe(entry, EventKind::WithRelease, Some("open"));
    b.drop_value(entry, s);
    b.observe(entry, EventKind::WithRelease, Some("close"));
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let metadata = FunctionMetadata::new()
        .with_value_obligations(s, Obligations::pure_data().with_with_release());
    plans_for(&b.f, &metadata)
}

fn update_value_transitions(
    plan: &mut PlanFunction,
    value: ValueId,
    transition: PlanFactTransition,
) {
    let value_plan = plan.value_mut(value).expect("value plan exists");
    if let Some(existing) = value_plan
        .fact_transitions
        .iter_mut()
        .find(|existing| existing.kind == transition.kind)
    {
        *existing = transition.clone();
    } else {
        value_plan.fact_transitions.push(transition.clone());
    }
    let decision_id = value_plan.decision;
    let record = plan
        .decision_log
        .iter_mut()
        .find(|record| record.id == decision_id)
        .expect("decision record exists");
    if let Some(existing) = record
        .fact_transitions
        .iter_mut()
        .find(|existing| existing.kind == transition.kind)
    {
        *existing = transition;
    } else {
        record.fact_transitions.push(transition);
    }
}

#[test]
fn verifier_rejects_incomplete_transitions_and_fact_strengthening() {
    let (plan, x) = simple_identity_plan();
    verify_plan_function(&plan).unwrap();

    // Missing transition for a present fact.
    let mut missing = plan.clone();
    {
        let value_plan = missing.value_mut(x).unwrap();
        value_plan
            .fact_transitions
            .retain(|transition| transition.kind != FactKind::Type);
        let decision_id = value_plan.decision;
        let record = missing
            .decision_log
            .iter_mut()
            .find(|record| record.id == decision_id)
            .unwrap();
        record
            .fact_transitions
            .retain(|transition| transition.kind != FactKind::Type);
    }
    let errors = verify_plan_function(&missing).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::FactTransitionIncomplete),
        "{errors:?}"
    );

    // Deriving a new ownership fact without a proof is rejected.
    let mut unproved = plan.clone();
    unproved.value_mut(x).unwrap().planned_facts.ownership = Some(Ownership::Unique);
    update_value_transitions(
        &mut unproved,
        x,
        PlanFactTransition {
            kind: FactKind::Ownership,
            action: PlanFactAction::Derive {
                fact: Fact::Ownership(Ownership::Unique),
                proof: SmolStr::from(""),
                sources: vec![x],
            },
        },
    );
    let errors = verify_plan_function(&unproved).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            matches!(
                error.kind,
                PlanErrorKind::FactTransitionInvalid | PlanErrorKind::FactStrengthening
            )
        }),
        "{errors:?}"
    );

    // Removing a possible effect from a present effects row is strengthening.
    let (fresh, _, _) = fresh_function("effects_strength");
    let fresh_plan = plans_for(&fresh, &FunctionMetadata::new());
    let array_value = fresh_plan
        .values
        .iter()
        .find(|value| matches!(value.ty, Type::Array(_)))
        .expect("array value")
        .value;
    let mut strengthened = fresh_plan.clone();
    strengthened
        .value_mut(array_value)
        .unwrap()
        .planned_facts
        .effects = Some(Row::pure());
    update_value_transitions(
        &mut strengthened,
        array_value,
        PlanFactTransition {
            kind: FactKind::Effects,
            action: PlanFactAction::Derive {
                fact: Fact::Effects(Row::pure()),
                proof: SmolStr::from("trust me"),
                sources: vec![array_value],
            },
        },
    );
    let errors = verify_plan_function(&strengthened).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::FactStrengthening),
        "{errors:?}"
    );

    // Narrowing a range without a derivation proof is strengthening.
    let mut b = B::new("range_fn", Type::Int);
    let mut range_facts = int_facts();
    range_facts.range = Some(IntRange::new(0, 10).unwrap());
    let r = b.param("r", range_facts);
    let entry = b.f.entry;
    let out = b.bin(entry, BinaryOp::Add, r, r);
    b.ret(entry, out);
    verify(&b.f).unwrap();
    let range_plan = plans_for(&b.f, &FunctionMetadata::new());
    let mut narrow = range_plan.clone();
    narrow.value_mut(r).unwrap().planned_facts.range = Some(IntRange::new(0, 5).unwrap());
    update_value_transitions(
        &mut narrow,
        r,
        PlanFactTransition {
            kind: FactKind::Range,
            action: PlanFactAction::Derive {
                fact: Fact::Range(IntRange::new(0, 5).unwrap()),
                proof: SmolStr::from(""),
                sources: vec![r],
            },
        },
    );
    let errors = verify_plan_function(&narrow).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            matches!(
                error.kind,
                PlanErrorKind::FactTransitionInvalid | PlanErrorKind::FactStrengthening
            )
        }),
        "{errors:?}"
    );
}

#[test]
fn verifier_rejects_unjustified_decisions_missing_fallbacks_and_missing_logs() {
    let (plan, x) = simple_identity_plan();
    verify_plan_function(&plan).unwrap();

    let mut missing_fallback = plan.clone();
    missing_fallback.decision_log[0].fallback = None;
    let errors = verify_plan_function(&missing_fallback).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingFallback)
    );

    let mut empty_rule = plan.clone();
    empty_rule.decision_log[0].rule = SmolStr::from("");
    let errors = verify_plan_function(&empty_rule).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::UnjustifiedDecision)
    );

    let mut missing_decision = plan.clone();
    missing_decision.value_mut(x).unwrap().decision = 999;
    let errors = verify_plan_function(&missing_decision).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingDecision)
    );

    let mut unjustified_unique = plan.clone();
    unjustified_unique.value_mut(x).unwrap().strategy = StrategyPlan::Selected {
        strategy: MemoryStrategy::Unique,
        cost: 0,
        rule: SmolStr::from("unproved uniqueness"),
    };
    let errors = verify_plan_function(&unjustified_unique).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::OwnershipAgreement),
        "{errors:?}"
    );

    // Convention fallback is required as well.
    let mut missing_convention_fallback = plan.clone();
    missing_convention_fallback.result.fallback = None;
    let errors = verify_plan_function(&missing_convention_fallback).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingFallback)
    );
}

#[test]
fn verifier_rejects_missing_or_invalid_guard_fallbacks() {
    let fixture = build_sum_loop();
    let plan = plans_for(&fixture.f, &FunctionMetadata::new());
    assert!(!plan.guards.is_empty());
    verify_plan_function(&plan).unwrap();

    let mut missing = plan.clone();
    missing.guards[0].fallback = None;
    let errors = verify_plan_function(&missing).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingFallback)
    );

    let mut wrong_fail = plan.clone();
    let cond = wrong_fail.guards[0].cond;
    wrong_fail.guards[0].fallback = Some(FallbackPlan::Guarded {
        guard: cond,
        fail_block: wrong_fail.source.entry,
        fallback: Box::new(FallbackPlan::deopt(FallbackReason::new(
            FallbackCode::GuardNotProven,
            "wrong fallback path",
        ))),
        detail: SmolStr::from("wrong fail block"),
    });
    let errors = verify_plan_function(&wrong_fail).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::InvalidGuardFallback)
    );

    // A guarded value fallback must also reference a recorded guard and its fail block.
    let guarded_value = plan
        .values
        .iter()
        .find(|value| value.guard.is_some())
        .expect("a guarded value");
    let mut wrong_value_fallback = plan.clone();
    let decision_id = guarded_value.decision;
    let guard_id = guarded_value.guard.unwrap();
    let cond = plan.guards[guard_id as usize].cond;
    let record = wrong_value_fallback
        .decision_log
        .iter_mut()
        .find(|record| record.id == decision_id)
        .unwrap();
    record.fallback = Some(FallbackPlan::Guarded {
        guard: cond,
        fail_block: wrong_value_fallback.source.entry,
        fallback: Box::new(FallbackPlan::deopt(FallbackReason::new(
            FallbackCode::GuardNotProven,
            "wrong guarded value fallback",
        ))),
        detail: SmolStr::from("wrong fail block"),
    });
    let errors = verify_plan_function(&wrong_value_fallback).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::InvalidGuardFallback)
    );
}

#[test]
fn verifier_rejects_region_lifetime_violations_and_unknown_regions() {
    let (function, header, _) = build_region_loop();
    let plan = plans_for(&function, &FunctionMetadata::new());
    verify_plan_function(&plan).unwrap();

    // A loop region without a scope header.
    let mut no_scope = plan.clone();
    let region_index = no_scope
        .regions
        .iter()
        .position(|region| region.kind == RegionKind::LoopIteration)
        .expect("loop region");
    no_scope.regions[region_index].scope_block = None;
    let errors = verify_plan_function(&no_scope).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime)
    );

    // A loop-region value returned from the exit block.
    let mut escaping = plan.clone();
    let region_value = escaping
        .values
        .iter()
        .find(|value| {
            matches!(
                value.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(_),
                    ..
                }
            )
        })
        .expect("region value")
        .value;
    let exit_block = escaping
        .blocks
        .iter()
        .find(|block| matches!(block.terminator, Some(Terminator::Return { .. })))
        .expect("return block")
        .block;
    let return_term = Terminator::Return {
        value: region_value,
    };
    escaping.source.blocks[exit_block].term = Some(return_term.clone());
    if let Some(block) = escaping
        .blocks
        .iter_mut()
        .find(|block| block.block == exit_block)
    {
        block.terminator = Some(return_term);
    }
    let errors = verify_plan_function(&escaping).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime),
        "{errors:?}"
    );

    // Missing region reset at the header scope.
    let mut no_reset = plan.clone();
    for block in &mut no_reset.blocks {
        if block.block == header {
            block
                .ops
                .retain(|op| !matches!(op, PlanOp::RegionReset { .. }));
        }
    }
    let errors = verify_plan_function(&no_reset).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime)
    );

    // Unknown region id referenced by a planned region fact.
    let mut unknown = plan.clone();
    let bogus = unknown
        .source
        .add_region("bogus_region", RegionKind::Function);
    let region_value = unknown
        .values
        .iter()
        .find(|value| {
            matches!(
                value.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Region(_),
                    ..
                }
            )
        })
        .expect("region value")
        .value;
    unknown
        .value_mut(region_value)
        .unwrap()
        .planned_facts
        .region = Some(bogus);
    let errors = verify_plan_function(&unknown).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::UnknownRegion),
        "{errors:?}"
    );
}

#[test]
fn verifier_rejects_release_omission_wrong_order_and_finalizer_drop_decisions() {
    let (plan, a) = finalizer_plan();
    verify_plan_function(&plan).unwrap();

    // Replace the preserved Release with an ElideDrop for a finalizer value.
    let mut omitted = plan.clone();
    for block in &mut omitted.blocks {
        for op in &mut block.ops {
            if let PlanOp::Release {
                source_index,
                value,
                ..
            } = *op
            {
                *op = PlanOp::ElideDrop {
                    source_index,
                    value,
                    reason: SmolStr::from("wrongly elided finalizer drop"),
                };
            }
        }
    }
    let errors = verify_plan_function(&omitted).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            matches!(
                error.kind,
                PlanErrorKind::MissingReleasePoint | PlanErrorKind::UnsoundDropDecision
            )
        }),
        "{errors:?}"
    );

    // Mark the finalizer release point as not preserved.
    let mut unpreserved = plan.clone();
    unpreserved.release_points[0].preserved = false;
    let errors = verify_plan_function(&unpreserved).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            matches!(
                error.kind,
                PlanErrorKind::MissingReleasePoint | PlanErrorKind::UnsoundDropDecision
            )
        }),
        "{errors:?}"
    );

    // Claim a no-drop shape for a finalizer-bearing value.
    let mut no_drop_shape = plan.clone();
    if let Some(ShapePlan::Array { release, .. }) =
        match &mut no_drop_shape.value_mut(a).unwrap().shape {
            shape @ ShapePlan::Array { .. } => Some(shape),
            _ => None,
        }
    {
        *release = ShapeRelease::NoDrop;
    }
    let errors = verify_plan_function(&no_drop_shape).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::UnsoundDropDecision)
    );

    // Dropping the WithRelease observation from the plan.
    let with_plan = with_release_plan();
    verify_plan_function(&with_plan).unwrap();
    let mut omitted_observe = with_plan.clone();
    omitted_observe.blocks[0].ops.retain(|op| {
        !matches!(
            op,
            PlanOp::Observe {
                source_index: 0,
                ..
            }
        )
    });
    let errors = verify_plan_function(&omitted_observe).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingReleasePoint),
        "{errors:?}"
    );

    // Reversing operations changes release/observation order.
    let mut reordered = with_plan.clone();
    reordered.blocks[0].ops.reverse();
    let errors = verify_plan_function(&reordered).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::ReleaseOrder),
        "{errors:?}"
    );
}

#[test]
fn verifier_rejects_call_convention_mismatch_and_unsound_unique_calls() {
    let input = unique_call_input(|call| call);
    let module = plan_module_checked(input, &CostModel::default());
    verify_plan(&module).unwrap();

    let mut mismatch = module.clone();
    mismatch.calls[0].arg_conventions[0].convention = Convention::Borrowed;
    let errors = verify_plan(&mismatch).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::CallConventionMismatch),
        "{errors:?}"
    );

    let mut unsound_unique = module.clone();
    unsound_unique.calls[0].may_suspend = ConstraintState::Known(true);
    let errors = verify_plan(&unsound_unique).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::UnsoundCallConvention),
        "{errors:?}"
    );

    let mut missing_call_fallback = module.clone();
    missing_call_fallback.calls[0].fallback = None;
    let errors = verify_plan(&missing_call_fallback).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingFallback)
    );

    let mut missing_convention_fallback = module.clone();
    missing_convention_fallback.functions[0].params[0].fallback = None;
    let errors = verify_plan(&missing_convention_fallback).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingFallback)
    );

    let mut wrong_result = module.clone();
    wrong_result.calls[0].result_convention = Some(ConventionDecision {
        convention: Convention::Unique,
        reason: SmolStr::from("wrong result convention"),
        rule: SmolStr::from("wrong"),
        cost: 1,
        fallback: Some(FallbackPlan::deopt(FallbackReason::new(
            FallbackCode::PreserveOriginal,
            "wrong result convention",
        ))),
    });
    let errors = verify_plan(&wrong_result).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::CallConventionMismatch),
        "{errors:?}"
    );

    // A finalizer-obligated argument may not be passed with a borrowed convention.
    let mut finalizer_input = unique_call_input(|call| call);
    for function in &mut finalizer_input.functions {
        function.metadata.type_obligations.push((
            Type::Array(Box::new(Type::Int)),
            Obligations::pure_data().with_finalizer(),
        ));
    }
    let mut finalizer_module = plan_module_checked(finalizer_input, &CostModel::default());
    finalizer_module.calls[0].arg_conventions[0].convention = Convention::Borrowed;
    if let Some(callee_param) = finalizer_module.functions[0].params.get_mut(0) {
        callee_param.convention = Convention::Borrowed;
    }
    let errors = verify_plan(&finalizer_module).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::UnsoundCallConvention),
        "{errors:?}"
    );

    // A finalizer-bearing function parameter cannot use a non-RC function convention.
    let (finalizer_plan, _) = finalizer_plan();
    let mut bad_param = finalizer_plan.clone();
    if let Some(param) = bad_param.params.first_mut() {
        param.convention = Convention::Borrowed;
    }
    let errors = verify_plan_function(&bad_param).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::UnsoundCallConvention),
        "{errors:?}"
    );
}

fn clone_param_facts(f: &Function, value: ValueId) -> Facts {
    let mut facts = f.values[value].facts.clone();
    facts.effects = None;
    facts.defects = None;
    facts.provenance = Provenance::Parameter;
    facts
}

#[test]
fn branch_parameter_use_propagation_covers_drop_mutation_store_return_and_transitive_chains() {
    // Drop through one branch parameter and through a two-branch chain.
    let mut b = B::new("branch_drop", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let mid = b.block("mid");
    let next = b.block("next");
    b.br(entry, mid, vec![a]);
    let p = b.block_param(mid, "p", clone_param_facts(&b.f, a));
    b.br(mid, next, vec![p]);
    let q = b.block_param(next, "q", clone_param_facts(&b.f, a));
    b.drop_value(next, q);
    let zero = b.c_int(next, 0);
    b.ret(next, zero);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    let a_plan = plan.value(a).unwrap();
    assert!(a_plan.constraints.drops >= 1);
    assert!(!a_plan.constraints.read_only);
    assert!(!matches!(
        a_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
    assert_eq!(
        a_plan.constraints.drops,
        plan.value(p).unwrap().constraints.drops
    );
    assert_eq!(
        a_plan.constraints.drops,
        plan.value(q).unwrap().constraints.drops
    );

    // Mutation through a branch parameter.
    let mut b = B::new("branch_mutate", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let body = b.block("body");
    let store_block = b.block("store");
    let defect = b.defect_block("oob", DefectKind::IndexOutOfBounds);
    b.br(entry, body, vec![a]);
    let p = b.block_param(body, "p", clone_param_facts(&b.f, a));
    let zero = b.c_int(body, 0);
    let len = b.array_len(body, p);
    let bounds = b.bin(body, BinaryOp::Lt, zero, len);
    b.guard_br(
        body,
        bounds,
        Branch::new(store_block, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let seven = b.c_int(store_block, 7);
    let set_op = InstOp::ArraySetUnique {
        array: p,
        index: zero,
        value: seven,
        bounds_guard: bounds,
        unique_guard: None,
    };
    let set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(ArrayElementLayout::Word),
        Vec::new(),
    );
    let set_result = b.alloc("set", set_facts);
    b.emit(store_block, Some(set_result), set_op);
    let ret_zero = b.c_int(store_block, 0);
    b.ret(store_block, ret_zero);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    let a_plan = plan.value(a).unwrap();
    let p_plan = plan.value(p).unwrap();
    assert!(a_plan.constraints.mutations >= 1);
    assert_eq!(a_plan.constraints.mutations, p_plan.constraints.mutations);
    assert!(!a_plan.constraints.read_only);
    assert!(!matches!(
        a_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));

    // Store into a container through a branch parameter.
    let mut b = B::new("branch_store", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let next = b.block("next");
    b.br(entry, next, vec![a]);
    let p = b.block_param(next, "p", clone_param_facts(&b.f, a));
    let record_op = InstOp::RecordNew { fields: vec![p] };
    let record_facts = result_facts(
        &record_op,
        Type::Record(vec![Type::Array(Box::new(Type::Int))]),
        Repr::InlineAggregate,
        None,
        None,
        Vec::new(),
    );
    let record = b.alloc("record", record_facts);
    b.emit(next, Some(record), record_op);
    let zero = b.c_int(next, 0);
    b.ret(next, zero);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    let a_plan = plan.value(a).unwrap();
    assert!(a_plan.constraints.stores >= 1);
    assert!(a_plan.constraints.stored_into_container);
    assert!(!a_plan.constraints.read_only);
    assert!(!matches!(
        a_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));

    // Return through a branch parameter: the argument inherits the return/escape and can use
    // the static unique ownership path instead of an unsafe borrow/fallback.
    let mut b = B::new("branch_return", Type::Array(Box::new(Type::Int)));
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let next = b.block("next");
    b.br(entry, next, vec![a]);
    let p = b.block_param(next, "p", clone_param_facts(&b.f, a));
    b.ret(next, p);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    let a_plan = plan.value(a).unwrap();
    assert!(a_plan.constraints.returns >= 1);
    assert!(a_plan.constraints.returned);
    assert_eq!(a_plan.constraints.escape, EscapeState::Escaping);
    assert!(matches!(
        a_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Unique,
            ..
        }
    ));
}

fn shared_array_param(b: &mut B, name: &str) -> ValueId {
    b.param(
        name,
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    )
}

#[test]
fn interprocedural_suspend_and_fresh_region_fallback_are_transitive_and_order_independent() {
    // C suspends; B calls C; A allocates a fresh array and calls B.
    let mut c = B::new("suspend_c", Type::Int);
    let cx = shared_array_param(&mut c, "x");
    let centry = c.f.entry;
    c.observe(centry, EventKind::Suspend, None);
    let czero = c.c_int(centry, 0);
    c.ret(centry, czero);
    let _ = cx;

    let mut b = B::new("mid_b", Type::Int);
    let bx = shared_array_param(&mut b, "x");
    let bentry = b.f.entry;
    let bzero = b.c_int(bentry, 0);
    b.ret(bentry, bzero);

    let mut a = B::new("top_a", Type::Int);
    let aentry = a.f.entry;
    let azero = a.c_int(aentry, 0);
    let four = a.c_int(aentry, 4);
    let fresh = a.array_repeat(aentry, azero, four, Type::Int, ArrayElementLayout::Word);
    a.ret(aentry, azero);

    let functions = vec![c.f, b.f, a.f];
    let make_input = |calls: Vec<CallSiteInput>| {
        let mut input = PlanInput::new();
        for function in &functions {
            input.functions.push(FunctionInput::new(function.clone()));
        }
        for call in calls {
            input.calls.push(call);
        }
        input
    };
    let call_ab = CallSiteInput::direct(2, 1, vec![fresh]);
    let call_bc = CallSiteInput::direct(1, 0, vec![bx]);
    let order_one = plan_module_checked(
        make_input(vec![call_ab.clone(), call_bc.clone()]),
        &CostModel::default(),
    );
    let order_two = plan_module_checked(make_input(vec![call_bc, call_ab]), &CostModel::default());
    assert_eq!(order_one.functions, order_two.functions);
    for (name, index) in [("c", 0usize), ("b", 1), ("a", 2)] {
        assert!(
            order_one.functions[index]
                .function_constraints
                .may_suspend
                .is_true(),
            "{name} must inherit suspension through the call chain"
        );
        assert!(
            order_one.functions[index]
                .function_constraints
                .call_may_suspend
                .is_true()
                || index == 0
        );
    }
    assert!(matches!(
        order_one.functions[2].value(fresh).unwrap().strategy,
        StrategyPlan::RcFallback { ref reason, .. } if reason.code == FallbackCode::MaySuspend
    ));
    for call in &order_one.calls {
        assert!(call.may_suspend.is_true());
        assert!(call.callee_may_suspend.is_true());
    }
}

fn unique_contending_params(b: &mut B, name: &str, ownership: Ownership) -> ValueId {
    b.param(
        name,
        array_facts(
            Type::Int,
            Some(ownership),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    )
}

#[test]
fn interprocedural_mutation_chain_is_order_independent_and_not_borrowed() {
    // C mutates its unique parameter; B and A pass shared parameters through a two-hop chain.
    let mut c = B::new("mutate_c", Type::Int);
    let cx = unique_contending_params(&mut c, "x", Ownership::Unique);
    let centry = c.f.entry;
    let czero = c.c_int(centry, 0);
    let clen = c.array_len(centry, cx);
    let cbounds = c.bin(centry, BinaryOp::Lt, czero, clen);
    let cpass = c.block("pass");
    let cdefect = c.defect_block("oob", DefectKind::IndexOutOfBounds);
    c.guard_br(
        centry,
        cbounds,
        Branch::new(cpass, Vec::new()),
        Branch::new(cdefect, Vec::new()),
    );
    let cseven = c.c_int(cpass, 7);
    let cset_op = InstOp::ArraySetUnique {
        array: cx,
        index: czero,
        value: cseven,
        bounds_guard: cbounds,
        unique_guard: None,
    };
    let mut cset_facts = result_facts(
        &cset_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(ArrayElementLayout::Word),
        Vec::new(),
    );
    cset_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    cset_facts.defects = Some(Row::pure());
    let cset = c.alloc("set", cset_facts);
    c.emit(cpass, Some(cset), cset_op);
    let cret = c.c_int(cpass, 0);
    c.ret(cpass, cret);

    let mut b = B::new("mid_b", Type::Int);
    let bx = shared_array_param(&mut b, "x");
    let bentry = b.f.entry;
    let bzero = b.c_int(bentry, 0);
    b.ret(bentry, bzero);

    let mut a = B::new("top_a", Type::Int);
    let ax = shared_array_param(&mut a, "x");
    let aentry = a.f.entry;
    let azero = a.c_int(aentry, 0);
    a.ret(aentry, azero);

    let functions = vec![c.f, b.f, a.f];
    let make_input = |calls: Vec<CallSiteInput>| {
        let mut input = PlanInput::new();
        for function in &functions {
            input.functions.push(FunctionInput::new(function.clone()));
        }
        for call in calls {
            input.calls.push(call);
        }
        input
    };
    let call_ab = CallSiteInput::direct(2, 1, vec![ax]);
    let call_bc = CallSiteInput::direct(1, 0, vec![bx]);
    let order_one = plan_module_checked(
        make_input(vec![call_ab.clone(), call_bc.clone()]),
        &CostModel::default(),
    );
    let order_two = plan_module_checked(make_input(vec![call_bc, call_ab]), &CostModel::default());
    assert_eq!(order_one.functions, order_two.functions);
    for (label, function_index, value) in [
        ("a.x", 2usize, ax),
        ("b.x", 1usize, bx),
        ("c.x", 0usize, cx),
    ] {
        let plan_value = order_one.functions[function_index].value(value).unwrap();
        assert!(
            !matches!(
                plan_value.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Borrowed,
                    ..
                }
            ),
            "{label} must not be planned Borrowed through a mutating call chain"
        );
        assert!(
            !plan_value.constraints.read_only,
            "{label} must not be read_only after mutation propagation"
        );
    }
    assert!(matches!(
        order_one.functions[1].value(bx).unwrap().strategy,
        StrategyPlan::RcFallback { .. }
    ));
    assert!(matches!(
        order_one.functions[2].value(ax).unwrap().strategy,
        StrategyPlan::RcFallback { .. }
    ));
    assert!(matches!(
        order_one.functions[0].value(cx).unwrap().strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Unique,
            ..
        }
    ));
    let call_summary = |module: &PlanModule, caller: usize, callee: usize| {
        module
            .calls
            .iter()
            .find(|call| call.caller == caller && call.callee == callee)
            .map(|call| {
                (
                    call.may_fail,
                    call.may_suspend,
                    call.host_interaction,
                    call.escapes.clone(),
                    call.arg_conventions[0].convention,
                )
            })
            .unwrap()
    };
    assert_eq!(
        call_summary(&order_one, 2, 1),
        call_summary(&order_two, 2, 1)
    );
    assert_eq!(
        call_summary(&order_one, 1, 0),
        call_summary(&order_two, 1, 0)
    );
}

#[test]
fn mutual_recursion_propagates_fail_host_and_suspension_constraints() {
    let mut f = B::new("f", Type::Int);
    let fx = shared_array_param(&mut f, "x");
    let mut error_facts = base_facts(Type::Error, Repr::Ref);
    error_facts.ownership = Some(Ownership::Borrowed);
    let ferr = f.param("err", error_facts);
    let fentry = f.f.entry;
    let ftoken = f.token();
    f.term(
        fentry,
        Terminator::Fail {
            error: ferr,
            order: ftoken,
        },
    );

    let mut g = B::new("g", Type::Int);
    let gx = shared_array_param(&mut g, "x");
    let mut error_facts_g = base_facts(Type::Error, Repr::Ref);
    error_facts_g.ownership = Some(Ownership::Borrowed);
    let gerr = g.param("err", error_facts_g);
    let gentry = g.f.entry;
    g.observe(gentry, EventKind::HostCall, None);
    g.observe(gentry, EventKind::Suspend, None);
    let gzero = g.c_int(gentry, 0);
    g.ret(gentry, gzero);

    let functions = vec![f.f, g.f];
    let make_input = |calls: Vec<CallSiteInput>| {
        let mut input = PlanInput::new();
        for function in &functions {
            input.functions.push(FunctionInput::new(function.clone()));
        }
        for call in calls {
            input.calls.push(call);
        }
        input
    };
    let call_fg = CallSiteInput::direct(0, 1, vec![fx, ferr]);
    let call_gf = CallSiteInput::direct(1, 0, vec![gx, gerr]);
    let order_one = plan_module_checked(
        make_input(vec![call_fg.clone(), call_gf.clone()]),
        &CostModel::default(),
    );
    let order_two = plan_module_checked(make_input(vec![call_gf, call_fg]), &CostModel::default());
    assert_eq!(order_one.functions, order_two.functions);
    for function in &order_one.functions {
        assert!(function.function_constraints.may_fail.is_true());
        assert!(function.function_constraints.may_suspend.is_true());
        assert!(function.function_constraints.host_interaction);
        assert!(
            function.function_constraints.local_may_fail.is_true()
                || function.function_constraints.call_may_fail.is_true()
        );
    }
    assert!(
        order_one
            .functions
            .iter()
            .any(|function| function.function_constraints.local_host_interaction)
    );
    for call in &order_one.calls {
        assert!(call.may_fail.is_true());
        assert!(call.may_suspend.is_true());
        assert!(call.host_interaction);
    }
}

fn function_region_branch_function() -> (Function, ValueId) {
    // fn f(flag: Bool) -> Int { let a = Array.repeat(0, 4); let len = Array.size(a);
    //   if flag { 1 } else { len } }
    let mut b = B::new("function_region_branch", Type::Int);
    let mut bool_facts = base_facts(Type::Bool, Repr::Scalar(Scalar::I32));
    bool_facts.effects = None;
    bool_facts.defects = None;
    let flag = b.param("flag", bool_facts);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, ArrayElementLayout::Word);
    let len = b.array_len(entry, arr);
    let ret_one = b.block("ret_one");
    let ret_len = b.block("ret_len");
    b.cond_br(
        entry,
        flag,
        Branch::new(ret_one, Vec::new()),
        Branch::new(ret_len, Vec::new()),
    );
    let one = b.c_int(ret_one, 1);
    b.ret(ret_one, one);
    let _unused = b.c_int(ret_len, 0);
    b.ret(ret_len, len);
    (b.f, arr)
}

fn function_region_loop_function() -> (Function, ValueId) {
    // fn f(n: Int) -> Int { let a = Array.repeat(0, 4); let start = Array.size(a);
    //   while i < n { let b = Array.repeat(i, 4); total += Array.size(b); i += 1 } total }
    let mut b = B::new("function_region_loop", Type::Int);
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, ArrayElementLayout::Word);
    let start = b.array_len(entry, arr);
    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    b.br(entry, header, vec![zero, start]);
    let mut int_block_facts = int_facts();
    int_block_facts.effects = None;
    int_block_facts.defects = None;
    let i = b.block_param(header, "i", int_block_facts.clone());
    let total = b.block_param(header, "total", int_block_facts.clone());
    let out = b.block_param(exit, "out", int_block_facts);
    let cond = b.bin(header, BinaryOp::Lt, i, n);
    b.cond_br(
        header,
        cond,
        Branch::new(body, Vec::new()),
        Branch::new(exit, vec![total]),
    );
    let four_body = b.c_int(body, 4);
    let loop_arr = b.array_repeat(body, i, four_body, Type::Int, ArrayElementLayout::Word);
    let loop_len = b.array_len(body, loop_arr);
    let total2 = b.bin(body, BinaryOp::Add, total, loop_len);
    let one = b.c_int(body, 1);
    let i2 = b.bin(body, BinaryOp::Add, i, one);
    b.br(body, header, vec![i2, total2]);
    b.ret(exit, out);
    (b.f, arr)
}

#[test]
fn function_region_resets_are_emitted_on_every_exit_and_verifier_enforces_placement() {
    let (function, arr) = function_region_branch_function();
    let plan = plans_for(&function, &FunctionMetadata::new());
    let arr_plan = plan.value(arr).expect("array plan");
    let StrategyPlan::Selected {
        strategy: MemoryStrategy::Region(region),
        ..
    } = arr_plan.strategy
    else {
        panic!(
            "expected function region strategy, got {:?}",
            arr_plan.strategy
        );
    };
    let region_entry = plan
        .regions
        .iter()
        .find(|entry| entry.id == region)
        .unwrap();
    assert_eq!(region_entry.kind, RegionKind::Function);
    let reset_blocks: Vec<BlockId> = plan
        .blocks
        .iter()
        .filter(|block| {
            block
                .ops
                .iter()
                .any(|op| matches!(op, PlanOp::RegionReset { region: r, .. } if *r == region))
        })
        .map(|block| block.block)
        .collect();
    let exit_blocks: Vec<BlockId> = plan
        .blocks
        .iter()
        .filter(|block| matches!(block.terminator, Some(Terminator::Return { .. })))
        .map(|block| block.block)
        .collect();
    assert_eq!(reset_blocks.len(), exit_blocks.len());
    assert_eq!(reset_blocks.len(), 2);
    for exit in &exit_blocks {
        let block = plan.blocks.iter().find(|b| b.block == *exit).unwrap();
        let reset_pos = block
            .ops
            .iter()
            .position(|op| matches!(op, PlanOp::RegionReset { region: r, .. } if *r == region))
            .unwrap();
        assert!(
            block
                .ops
                .iter()
                .enumerate()
                .all(|(pos, op)| pos < reset_pos || op.source_index().is_none())
        );
    }
    assert_eq!(plan.stats.region_reset_ops as usize, exit_blocks.len());

    // Missing reset on one exit.
    let mut missing = plan.clone();
    let last_exit = *exit_blocks.last().unwrap();
    if let Some(block) = missing.blocks.iter_mut().find(|b| b.block == last_exit) {
        block
            .ops
            .retain(|op| !matches!(op, PlanOp::RegionReset { .. }));
    }
    let errors = verify_plan_function(&missing).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime)
    );

    // Reset before source operations in an exit block.
    let mut early = plan.clone();
    if let Some(block) = early.blocks.iter_mut().find(|b| b.block == last_exit)
        && let Some(pos) = block
            .ops
            .iter()
            .position(|op| matches!(op, PlanOp::RegionReset { .. }))
    {
        let reset = block.ops.remove(pos);
        let first_source = block
            .ops
            .iter()
            .position(|op| op.source_index().is_some())
            .unwrap_or(0);
        block.ops.insert(first_source, reset);
    }
    let errors = verify_plan_function(&early).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime)
    );

    // Duplicate reset in an exit block.
    let mut duplicate = plan.clone();
    if let Some(block) = duplicate.blocks.iter_mut().find(|b| b.block == last_exit)
        && let Some(reset) = block
            .ops
            .iter()
            .find(|op| matches!(op, PlanOp::RegionReset { .. }))
            .cloned()
    {
        block.ops.push(reset);
    }
    let errors = verify_plan_function(&duplicate).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime)
    );

    // Reset in a non-exit block.
    let mut misplaced = plan.clone();
    if let Some(block) = misplaced
        .blocks
        .iter_mut()
        .find(|b| b.block == misplaced.source.entry)
    {
        block.ops.push(PlanOp::RegionReset {
            source_index: None,
            region,
        });
    }
    let errors = verify_plan_function(&misplaced).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime)
    );

    // A function-region reset injected into a loop body is rejected; the loop region still
    // resets at its own header.
    let (loop_function, loop_arr) = function_region_loop_function();
    let loop_plan = plans_for(&loop_function, &FunctionMetadata::new());
    let loop_arr_plan = loop_plan.value(loop_arr).expect("function-region array");
    let StrategyPlan::Selected {
        strategy: MemoryStrategy::Region(function_region),
        ..
    } = loop_arr_plan.strategy
    else {
        panic!("expected function region for entry allocation");
    };
    let body = loop_plan
        .source
        .blocks
        .iter()
        .find_map(|(bid, block)| (block.name.starts_with("body")).then_some(bid))
        .expect("loop body block");
    let mut injected = loop_plan.clone();
    if let Some(block) = injected.blocks.iter_mut().find(|b| b.block == body) {
        block.ops.push(PlanOp::RegionReset {
            source_index: None,
            region: function_region,
        });
    }
    let errors = verify_plan_function(&injected).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime)
    );

    // A loop-region reset moved into its body is rejected.
    let (region_loop, header, _) = build_region_loop();
    let loop_only = plans_for(&region_loop, &FunctionMetadata::new());
    let loop_region = loop_only
        .values
        .iter()
        .find_map(|value| match value.strategy {
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Region(region),
                ..
            } => Some(region),
            _ => None,
        })
        .unwrap();
    let mut misplaced_loop = loop_only.clone();
    let loop_body = misplaced_loop
        .source
        .blocks
        .iter()
        .find_map(|(bid, block)| (bid != header && block.name.starts_with("body")).then_some(bid))
        .expect("loop body");
    for block in &mut misplaced_loop.blocks {
        if block.block == header {
            block
                .ops
                .retain(|op| !matches!(op, PlanOp::RegionReset { .. }));
        }
    }
    if let Some(block) = misplaced_loop
        .blocks
        .iter_mut()
        .find(|b| b.block == loop_body)
    {
        block.ops.insert(
            0,
            PlanOp::RegionReset {
                source_index: None,
                region: loop_region,
            },
        );
    }
    let errors = verify_plan_function(&misplaced_loop).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime)
    );

    // Removing the reset from a function-region drop elision is rejected.
    let (fresh, _, _) = fresh_function("region_reset_needed");
    let fresh_plan = plans_for(&fresh, &FunctionMetadata::new());
    let mut no_reset = fresh_plan.clone();
    for block in &mut no_reset.blocks {
        block
            .ops
            .retain(|op| !matches!(op, PlanOp::RegionReset { .. }));
    }
    let errors = verify_plan_function(&no_reset).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::RegionLifetime)
    );
}

#[test]
fn losing_region_candidates_leave_no_orphan_regions_and_verifier_rejects_them() {
    let (function, _, _) = fresh_function("orphan_cleanup");
    let expensive_region = CostModel {
        region_alloc: 100,
        region_function_reset: 100,
        region_loop_reset: 100,
        unique_value: 1,
        release_point: 0,
        ..CostModel::default()
    };
    let mut input = PlanInput::new();
    input.add_function(function.clone());
    let module = plan_module_checked(input.clone(), &expensive_region);
    let plan = &module.functions[0];
    assert!(plan.regions.iter().all(|region| !region.created_by_plan));
    assert_eq!(plan.regions.len(), 0);
    assert!(
        plan.blocks
            .iter()
            .flat_map(|block| &block.ops)
            .all(|op| !matches!(op, PlanOp::RegionReset { .. }))
    );

    let (loop_function, _, _) = build_region_loop();
    let mut loop_input = PlanInput::new();
    loop_input.add_function(loop_function);
    let loop_module = plan_module_checked(loop_input, &expensive_region);
    let loop_plan = &loop_module.functions[0];
    assert!(
        loop_plan
            .regions
            .iter()
            .all(|region| !region.created_by_plan)
    );
    assert!(
        loop_plan
            .blocks
            .iter()
            .flat_map(|block| &block.ops)
            .all(|op| !matches!(op, PlanOp::RegionReset { .. }))
    );

    let mut orphan = plan.clone();
    let bogus = orphan
        .source
        .add_region("orphan_region", RegionKind::Function);
    orphan.regions.push(PlanRegion {
        id: bogus,
        name: SmolStr::from("orphan_region"),
        kind: RegionKind::Function,
        scope_block: Some(orphan.source.entry),
        parent: None,
        created_by_plan: true,
    });
    let errors = verify_plan_function(&orphan).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::OrphanRegion)
    );
}

#[test]
fn verifier_requires_release_point_and_guard_records_for_every_source_event() {
    let with_plan = with_release_plan();
    verify_plan_function(&with_plan).unwrap();
    assert!(
        with_plan
            .release_points
            .iter()
            .any(|point| matches!(point.kind, ReleaseKind::WithRelease { .. }))
    );

    // Clearing all release points hides the WithRelease observation records.
    let mut cleared = with_plan.clone();
    cleared.release_points.clear();
    let errors = verify_plan_function(&cleared).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingReleasePoint)
    );

    // Removing only the WithRelease point while keeping the Drop record.
    let mut without_with = with_plan.clone();
    without_with
        .release_points
        .retain(|point| matches!(point.kind, ReleaseKind::Drop { .. }));
    let errors = verify_plan_function(&without_with).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingReleasePoint)
    );

    // Mismatched WithRelease order token.
    let mut wrong_order = with_plan.clone();
    for point in &mut wrong_order.release_points {
        if let ReleaseKind::WithRelease { order, .. } = &mut point.kind {
            *order = OrderToken(99);
            break;
        }
    }
    let errors = verify_plan_function(&wrong_order).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingReleasePoint)
    );

    // Clearing the Drop release point record.
    let (finalizer_plan, _) = finalizer_plan();
    let mut no_drop_record = finalizer_plan.clone();
    no_drop_record.release_points.clear();
    let errors = verify_plan_function(&no_drop_record).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::MissingReleasePoint)
    );

    // Clearing guard records hides every source Guard.
    let fixture = build_sum_loop();
    let loop_plan = plans_for(&fixture.f, &FunctionMetadata::new());
    assert!(!loop_plan.guards.is_empty());
    let mut no_guards = loop_plan.clone();
    no_guards.guards.clear();
    let errors = verify_plan_function(&no_guards).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::InvalidGuardFallback)
    );

    // A guard record whose condition or fail branch disagrees with the source terminator.
    let mut wrong_guard = loop_plan.clone();
    wrong_guard.guards[0].fail = wrong_guard.source.entry;
    let errors = verify_plan_function(&wrong_guard).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::InvalidGuardFallback)
    );

    // Deleting one guard record while another source Guard still matches another block.
    let mut removed_one = loop_plan.clone();
    removed_one.guards.remove(0);
    let errors = verify_plan_function(&removed_one).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::InvalidGuardFallback)
    );
}

fn dropped_parameter_plan() -> (PlanFunction, ValueId) {
    let mut b = B::new("drop_param", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    b.drop_value(entry, a);
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    (plan, a)
}

#[test]
fn verifier_rejects_forged_constraints_call_summaries_and_release_elision() {
    // Falsifying a function summary on a source with a suspension event.
    let mut c = B::new("really_suspends", Type::Int);
    let cx = shared_array_param(&mut c, "x");
    let centry = c.f.entry;
    c.observe(centry, EventKind::Suspend, None);
    let czero = c.c_int(centry, 0);
    c.ret(centry, czero);
    verify(&c.f).unwrap();
    let suspend_plan = plans_for(&c.f, &FunctionMetadata::new());
    assert!(suspend_plan.function_constraints.may_suspend.is_true());
    let mut forged_summary = suspend_plan.clone();
    forged_summary.function_constraints.may_suspend = ConstraintState::Known(false);
    let errors = verify_plan_function(&forged_summary).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::ConstraintMismatch),
        "{errors:?}"
    );
    let mut forged_local = suspend_plan.clone();
    forged_local.function_constraints.local_may_suspend = ConstraintState::Known(false);
    let errors = verify_plan_function(&forged_local).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::ConstraintMismatch),
        "{errors:?}"
    );
    let _ = cx;

    // Falsifying the callee summary relative to a call site.
    let mut mid = B::new("mid", Type::Int);
    let mx = shared_array_param(&mut mid, "x");
    let mentry = mid.f.entry;
    let mzero = mid.c_int(mentry, 0);
    mid.ret(mentry, mzero);
    let mut top = B::new("top", Type::Int);
    let tx = shared_array_param(&mut top, "x");
    let tentry = top.f.entry;
    let tzero = top.c_int(tentry, 0);
    top.ret(tentry, tzero);
    let mut input = PlanInput::new();
    input.add_function(c.f.clone());
    input.add_function(mid.f);
    input.add_function(top.f);
    input.add_call(CallSiteInput::direct(2, 1, vec![tx]).with_block(tentry));
    input.add_call(CallSiteInput::direct(1, 0, vec![mx]).with_block(mentry));
    let suspend_module = plan_module_checked(input, &CostModel::default());
    assert!(
        suspend_module
            .calls
            .iter()
            .all(|call| call.may_suspend.is_true())
    );
    let mut forged_call = suspend_module.clone();
    forged_call.calls[0].may_suspend = ConstraintState::Known(false);
    let errors = verify_plan(&forged_call).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::ConstraintMismatch),
        "{errors:?}"
    );
    let mut forged_callee = suspend_module.clone();
    forged_callee.functions[0].function_constraints.may_suspend = ConstraintState::Known(false);
    let errors = verify_plan(&forged_callee).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::ConstraintMismatch),
        "{errors:?}"
    );

    // Editing a dropped-parameter plan to Borrowed, read_only, PureStorage and ElideDrop.
    let (drop_plan, dropped_value) = dropped_parameter_plan();
    verify_plan_function(&drop_plan).unwrap();
    let mut forged_drop = drop_plan.clone();
    {
        let value_plan = forged_drop.value_mut(dropped_value).unwrap();
        value_plan.strategy = StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            cost: 1,
            rule: SmolStr::from("forged borrow"),
        };
        value_plan.planned_facts.ownership = Some(Ownership::Borrowed);
        value_plan.constraints.read_only = true;
        value_plan.constraints.drops = 0;
        value_plan.release = ReleasePlan::NoReleaseNeeded {
            reason: SmolStr::from("forged release elision"),
        };
        if let ShapePlan::Array { release, .. } = &mut value_plan.shape {
            *release = ShapeRelease::NoDrop;
        }
        update_value_transitions(
            &mut forged_drop,
            dropped_value,
            PlanFactTransition {
                kind: FactKind::Ownership,
                action: PlanFactAction::Derive {
                    fact: Fact::Ownership(Ownership::Borrowed),
                    proof: SmolStr::from("forged borrow proof"),
                    sources: vec![dropped_value],
                },
            },
        );
    }
    if let Some(point) = forged_drop.release_points.first_mut() {
        point.obligation = ReleaseObligation::PureStorage;
        point.preserved = false;
    }
    for block in &mut forged_drop.blocks {
        for op in &mut block.ops {
            if let PlanOp::Release {
                source_index,
                value,
                ..
            } = *op
            {
                *op = PlanOp::ElideDrop {
                    source_index,
                    value,
                    reason: SmolStr::from("forged elision"),
                };
            }
        }
    }
    let errors = verify_plan_function(&forged_drop).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::ConstraintMismatch),
        "{errors:?}"
    );
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::UnsoundDropDecision),
        "{errors:?}"
    );

    // Clearing a finalizer obligation in recorded value constraints is rejected.
    let (finalizer, finalizer_value) = finalizer_plan();
    let mut forged_obligation = finalizer.clone();
    forged_obligation
        .value_mut(finalizer_value)
        .unwrap()
        .constraints
        .obligations = Obligations::pure_data();
    let errors = verify_plan_function(&forged_obligation).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::ConstraintMismatch),
        "{errors:?}"
    );
}

fn read_only_call_module() -> PlanModule {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("read_len", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let clen = callee.array_len(centry, ca);
    callee.ret(centry, clen);
    let callee_index = input.add_function(callee.f);
    let mut caller = B::new("caller_read", Type::Int);
    let ra = caller.param(
        "a",
        array_facts(Type::Int, Some(Ownership::Shared), Some(layout), Vec::new()),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, vec![ra]).with_block(entry));
    plan_module_checked(input, &CostModel::default())
}

#[test]
fn read_only_unique_parameter_is_planned_borrowed_with_matching_convention() {
    let mut b = B::new("read_unique", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let len = b.array_len(entry, a);
    b.ret(entry, len);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    let a_plan = plan.value(a).unwrap();
    assert!(matches!(
        a_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
    assert_eq!(a_plan.planned_facts.ownership, Some(Ownership::Borrowed));
    assert_eq!(plan.params[0].convention, Convention::Borrowed);
}

#[test]
fn verifier_enforces_call_convention_value_compatibility_and_specialization_agreement() {
    // Reference-counted convention cannot take a Borrowed caller argument plan.
    let borrow_module = read_only_call_module();
    verify_plan(&borrow_module).unwrap();
    let rc_reason = FallbackReason::new(
        FallbackCode::CallConvention,
        "forged reference-counted convention",
    );
    let rc_decision = ConventionDecision {
        convention: Convention::ReferenceCounted,
        reason: SmolStr::from("forged RC convention"),
        rule: SmolStr::from("forged"),
        cost: 8,
        fallback: Some(FallbackPlan::rc(rc_reason, Vec::new())),
    };
    let mut rc_borrowed = borrow_module.clone();
    rc_borrowed.calls[0].arg_conventions[0] = rc_decision.clone();
    rc_borrowed.functions[0].params[0] = rc_decision;
    let errors = verify_plan(&rc_borrowed).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::UnsoundCallConvention),
        "{errors:?}"
    );

    // None specialization is not accepted on a call with a Borrowed convention.
    let mut none_specialization = borrow_module.clone();
    none_specialization.calls[0].specialization = CallSpecialization::None;
    let errors = verify_plan(&none_specialization).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::CallConventionMismatch),
        "{errors:?}"
    );

    // Borrowed convention cannot take a caller/callee value plan whose strategy is Unique.
    let unique_module = plan_module_checked(unique_call_input(|call| call), &CostModel::default());
    let borrow_decision = ConventionDecision {
        convention: Convention::Borrowed,
        reason: SmolStr::from("forged borrowed convention"),
        rule: SmolStr::from("forged"),
        cost: 1,
        fallback: Some(FallbackPlan::deopt(FallbackReason::new(
            FallbackCode::CallConvention,
            "forged borrowed convention",
        ))),
    };
    let mut borrowed_unique_value = unique_module.clone();
    borrowed_unique_value.calls[0].arg_conventions[0] = borrow_decision.clone();
    borrowed_unique_value.functions[0].params[0] = borrow_decision;
    let errors = verify_plan(&borrowed_unique_value).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::UnsoundCallConvention),
        "{errors:?}"
    );
}

fn resource_result_module() -> PlanModule {
    let layout = ArrayElementLayout::Word;
    let obligations = Obligations::pure_data().with_finalizer();
    let metadata = FunctionMetadata::new()
        .with_type_obligations(Type::Array(Box::new(Type::Int)), obligations);
    let mut input = PlanInput::new();

    let mut callee = B::new("make_resource", Type::Array(Box::new(Type::Int)));
    let centry = callee.f.entry;
    let czero = callee.c_int(centry, 0);
    let cfour = callee.c_int(centry, 4);
    let carr = callee.array_repeat(centry, czero, cfour, Type::Int, layout.clone());
    callee.ret(centry, carr);
    let callee_index = input.add_function_with_metadata(callee.f, metadata.clone());

    let mut caller = B::new("caller_result", Type::Int);
    let slot = caller.param(
        "slot",
        array_facts(Type::Int, Some(Ownership::Owned), Some(layout), Vec::new()),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function_with_metadata(caller.f, metadata);
    input.add_call(
        CallSiteInput::direct(caller_index, callee_index, Vec::new())
            .with_block(entry)
            .with_result(slot),
    );
    plan_module_checked(input, &CostModel::default())
}

#[test]
fn verifier_requires_result_value_for_non_value_call_conventions_and_valid_result_plan() {
    let module = resource_result_module();
    verify_plan(&module).unwrap();
    assert_eq!(
        module.calls[0]
            .result_convention
            .as_ref()
            .unwrap()
            .convention,
        Convention::ReferenceCounted
    );
    assert!(module.calls[0].result.is_some());

    let mut missing_result = module.clone();
    missing_result.calls[0].result = None;
    let errors = verify_plan(&missing_result).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::CallConventionMismatch),
        "{errors:?}"
    );

    let mut unknown_result = module.clone();
    unknown_result.calls[0].result = Some(ValueId::from_raw(la_arena::RawIdx::from_u32(999)));
    let errors = verify_plan(&unknown_result).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            matches!(
                error.kind,
                PlanErrorKind::UnknownValue | PlanErrorKind::CallConventionMismatch
            )
        }),
        "{errors:?}"
    );
}

#[test]
fn branch_parameter_share_and_call_uses_propagate_to_branch_arguments() {
    // Share on a block parameter.
    let mut b = B::new("branch_share", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let next = b.block("next");
    b.br(entry, next, vec![a]);
    let p = b.block_param(next, "p", clone_param_facts(&b.f, a));
    let shared_facts = array_facts(
        Type::Int,
        Some(Ownership::Shared),
        Some(ArrayElementLayout::Word),
        Vec::new(),
    );
    let shared = b.share(next, p, &shared_facts);
    let _ = shared;
    let zero = b.c_int(next, 0);
    b.ret(next, zero);
    let plan = plans_for(&b.f, &FunctionMetadata::new());
    let a_plan = plan.value(a).unwrap();
    let p_plan = plan.value(p).unwrap();
    assert_eq!(a_plan.constraints.shares, 1);
    assert_eq!(p_plan.constraints.shares, 1);

    // Call use of a block parameter: the call mutates through the parameter, so the branch
    // argument inherits the mutating call use.
    let mut callee = B::new("mutate_callee", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let zero = callee.c_int(centry, 0);
    let len = callee.array_len(centry, ca);
    let bounds = callee.bin(centry, BinaryOp::Lt, zero, len);
    let pass = callee.block("pass");
    let defect = callee.defect_block("oob", DefectKind::IndexOutOfBounds);
    callee.guard_br(
        centry,
        bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let seven = callee.c_int(pass, 7);
    let set_op = InstOp::ArraySetUnique {
        array: ca,
        index: zero,
        value: seven,
        bounds_guard: bounds,
        unique_guard: None,
    };
    let set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(ArrayElementLayout::Word),
        Vec::new(),
    );
    let set_value = callee.alloc("set", set_facts);
    callee.emit(pass, Some(set_value), set_op);
    let ret_zero = callee.c_int(pass, 0);
    callee.ret(pass, ret_zero);

    let mut caller = B::new("branch_call", Type::Int);
    let x = caller.param(
        "x",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let next = caller.block("next");
    caller.br(entry, next, vec![x]);
    let p = caller.block_param(next, "p", clone_param_facts(&caller.f, x));
    let caller_zero = caller.c_int(next, 0);
    caller.ret(next, caller_zero);

    let mut input = PlanInput::new();
    let callee_index = input.add_function(callee.f);
    let caller_index = input.add_function(caller.f);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, vec![p]).with_block(next));
    let module = plan_module_checked(input, &CostModel::default());
    let x_plan = module.functions[caller_index].value(x).unwrap();
    let p_plan = module.functions[caller_index].value(p).unwrap();
    assert!(x_plan.constraints.call_mutates);
    assert_eq!(x_plan.constraints.calls, 1);
    assert_eq!(p_plan.constraints.calls, 1);
    assert!(!x_plan.constraints.read_only);
    assert!(!matches!(
        x_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
}

#[test]
fn mixed_region_and_borrowed_callers_leave_no_orphan_callee_region() {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();

    let mut callee = B::new("read_len", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let clen = callee.array_len(centry, ca);
    callee.ret(centry, clen);
    let callee_index = input.add_function(callee.f);

    let mut fresh_caller = B::new("fresh_caller", Type::Int);
    let fentry = fresh_caller.f.entry;
    let fzero = fresh_caller.c_int(fentry, 0);
    let ffour = fresh_caller.c_int(fentry, 4);
    let fresh = fresh_caller.array_repeat(fentry, fzero, ffour, Type::Int, layout.clone());
    let fout = fresh_caller.c_int(fentry, 0);
    fresh_caller.ret(fentry, fout);
    let fresh_caller_index = input.add_function(fresh_caller.f);

    let mut param_caller = B::new("param_caller", Type::Int);
    let px = param_caller.param(
        "x",
        array_facts(Type::Int, Some(Ownership::Shared), Some(layout), Vec::new()),
    );
    let pentry = param_caller.f.entry;
    let pzero = param_caller.c_int(pentry, 0);
    param_caller.ret(pentry, pzero);
    let param_caller_index = input.add_function(param_caller.f);

    input.add_call(
        CallSiteInput::direct(fresh_caller_index, callee_index, vec![fresh]).with_block(fentry),
    );
    input.add_call(
        CallSiteInput::direct(param_caller_index, callee_index, vec![px]).with_block(pentry),
    );
    let module = plan_module(&input, &CostModel::default()).expect("mixed callers plan");
    verify_plan(&module).unwrap_or_else(|errors| {
        panic!(
            "mixed caller plan verifies: {:#?}",
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    let callee_plan = &module.functions[callee_index];
    assert!(
        callee_plan
            .regions
            .iter()
            .all(|region| !region.created_by_plan),
        "mixed callers must not leave an orphan callee function region"
    );
    assert_eq!(callee_plan.params[0].convention, Convention::Deopt);
    assert!(module.calls.iter().all(|call| {
        call.arg_conventions[0].convention == Convention::Deopt
            && matches!(call.specialization, CallSpecialization::Deopt { .. })
    }));
    assert!(matches!(
        module.functions[fresh_caller_index]
            .value(fresh)
            .unwrap()
            .strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    ));
    assert!(
        module.functions[param_caller_index]
            .value(px)
            .unwrap()
            .constraints
            .read_only
    );
}

fn callee_only_param_module(
    ownership: Ownership,
    obligations: Obligations,
) -> Result<PlanModule, PlanError> {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("callee_obligated", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(Type::Int, Some(ownership), Some(layout.clone()), Vec::new()),
    );
    let centry = callee.f.entry;
    let clen = callee.array_len(centry, ca);
    callee.ret(centry, clen);
    let metadata = FunctionMetadata::new()
        .with_type_obligations(Type::Array(Box::new(Type::Int)), obligations);
    let callee_index = input.add_function_with_metadata(callee.f, metadata);

    let mut caller = B::new("caller_pure", Type::Int);
    let cx = caller.param(
        "x",
        array_facts(Type::Int, Some(ownership), Some(layout), Vec::new()),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, vec![cx]).with_block(entry));
    plan_module(&input, &CostModel::default())
}

fn callee_only_result_module(
    ownership: Ownership,
    obligations: Obligations,
) -> Result<PlanModule, PlanError> {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("callee_returns_resource", Type::Array(Box::new(Type::Int)));
    let centry = callee.f.entry;
    let czero = callee.c_int(centry, 0);
    let cfour = callee.c_int(centry, 4);
    let carr = callee.array_repeat(centry, czero, cfour, Type::Int, layout.clone());
    callee.ret(centry, carr);
    let metadata = FunctionMetadata::new()
        .with_type_obligations(Type::Array(Box::new(Type::Int)), obligations);
    let callee_index = input.add_function_with_metadata(callee.f, metadata);

    let mut caller = B::new("caller_pure_result", Type::Int);
    let slot = caller.param(
        "slot",
        array_facts(Type::Int, Some(ownership), Some(layout), Vec::new()),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    input.add_call(
        CallSiteInput::direct(caller_index, callee_index, Vec::new())
            .with_block(entry)
            .with_result(slot),
    );
    plan_module(&input, &CostModel::default())
}

#[test]
fn callee_only_finalizer_and_with_obligations_fall_back_without_invalid_conventions() {
    for obligations in [
        Obligations::pure_data().with_finalizer(),
        Obligations::pure_data().with_with_release(),
    ] {
        for ownership in [Ownership::Shared, Ownership::Unique] {
            let module = callee_only_param_module(ownership, obligations).unwrap_or_else(|error| {
                panic!("callee-only parameter obligation must plan: {error}")
            });
            verify_plan(&module).unwrap_or_else(|errors| {
                panic!(
                    "parameter obligation plan verifies: {:#?}",
                    errors.iter().map(ToString::to_string).collect::<Vec<_>>()
                )
            });
            let callee = &module.functions[0];
            assert_eq!(callee.params[0].convention, Convention::Deopt);
            let caller_arg = module.functions[1].value(module.calls[0].args[0]).unwrap();
            assert!(matches!(
                caller_arg.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Borrowed,
                    ..
                }
            ));
            assert_eq!(
                module.calls[0].arg_conventions[0].convention,
                Convention::Deopt
            );
            assert!(matches!(
                module.calls[0].specialization,
                CallSpecialization::Deopt { .. }
            ));

            let result_module = callee_only_result_module(ownership, obligations)
                .unwrap_or_else(|error| panic!("callee-only result obligation must plan: {error}"));
            verify_plan(&result_module).unwrap_or_else(|errors| {
                panic!(
                    "result obligation plan verifies: {:#?}",
                    errors.iter().map(ToString::to_string).collect::<Vec<_>>()
                )
            });
            let callee = &result_module.functions[0];
            assert_eq!(callee.result.convention, Convention::Deopt);
            let caller_result = result_module.functions[1]
                .value(result_module.calls[0].result.unwrap())
                .unwrap();
            assert!(matches!(
                caller_result.strategy,
                StrategyPlan::Selected {
                    strategy: MemoryStrategy::Borrowed,
                    ..
                }
            ));
            assert_eq!(
                result_module.calls[0]
                    .result_convention
                    .as_ref()
                    .unwrap()
                    .convention,
                Convention::Deopt
            );
        }
    }
}

fn unsafe_readonly_function(kind: &str) -> (Function, ValueId) {
    let mut b = B::new(kind, Type::Int);
    let x = shared_array_param(&mut b, "x");
    let entry = b.f.entry;
    match kind {
        "unsafe_suspend" => {
            b.observe(entry, EventKind::Suspend, None);
            let len = b.array_len(entry, x);
            b.ret(entry, len);
        }
        "unsafe_host" => {
            b.observe(entry, EventKind::HostCall, None);
            let len = b.array_len(entry, x);
            b.ret(entry, len);
        }
        "unsafe_fail" => {
            let mut error_facts = base_facts(Type::Error, Repr::Ref);
            error_facts.ownership = Some(Ownership::Borrowed);
            let err = b.param("err", error_facts);
            let len = b.array_len(entry, x);
            let _ = len;
            let token = b.token();
            b.term(
                entry,
                Terminator::Fail {
                    error: err,
                    order: token,
                },
            );
        }
        _ => panic!("unknown fixture"),
    }
    (b.f, x)
}

fn forge_borrowed_unsafe_plan(plan: &mut PlanFunction, value: ValueId) {
    {
        let value_plan = plan.value_mut(value).unwrap();
        value_plan.strategy = StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            cost: 1,
            rule: SmolStr::from("forged borrow"),
        };
        value_plan.planned_facts.ownership = Some(Ownership::Borrowed);
        value_plan.release = ReleasePlan::NoReleaseNeeded {
            reason: SmolStr::from("forged borrow release"),
        };
        if let ShapePlan::Array { release, .. } = &mut value_plan.shape {
            *release = ShapeRelease::NoDrop;
        }
    }
    update_value_transitions(
        plan,
        value,
        PlanFactTransition {
            kind: FactKind::Ownership,
            action: PlanFactAction::Derive {
                fact: Fact::Ownership(Ownership::Borrowed),
                proof: SmolStr::from("forged borrow proof"),
                sources: vec![value],
            },
        },
    );
    plan.params[0] = ConventionDecision {
        convention: Convention::Borrowed,
        reason: SmolStr::from("forged borrowed parameter convention"),
        rule: SmolStr::from("forged"),
        cost: 1,
        fallback: Some(FallbackPlan::deopt(FallbackReason::new(
            FallbackCode::CallConvention,
            "forged borrowed parameter convention",
        ))),
    };
}

#[test]
fn verifier_rejects_fast_strategies_and_conventions_in_unsafe_functions() {
    for kind in ["unsafe_suspend", "unsafe_fail", "unsafe_host"] {
        let (function, value) = unsafe_readonly_function(kind);
        let plan = plans_for(&function, &FunctionMetadata::new());
        let value_plan = plan.value(value).unwrap();
        assert!(!matches!(
            value_plan.strategy,
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Borrowed | MemoryStrategy::Unique,
                ..
            }
        ));
        let mut forged = plan.clone();
        forge_borrowed_unsafe_plan(&mut forged, value);
        let errors = verify_plan_function(&forged).unwrap_err();
        assert!(
            errors.iter().any(|error| {
                error.kind == PlanErrorKind::UnjustifiedDecision
                    && error.message.contains("function constraints")
            }),
            "{kind}: {errors:?}"
        );
        assert!(
            errors.iter().any(|error| {
                error.kind == PlanErrorKind::UnsoundCallConvention
                    && error.message.contains("function constraints")
            }),
            "{kind}: {errors:?}"
        );
    }
}

fn loop_alias_fixture(escapes_iteration: bool) -> (Function, ValueId, BlockId) {
    let mut b = B::new(
        if escapes_iteration {
            "loop_escaping_alias"
        } else {
            "loop_local_alias"
        },
        Type::Int,
    );
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let four = b.c_int(entry, 4);
    let header = b.block("header");
    let body = b.block("body");
    let inner = b.block("inner");
    b.br(entry, header, vec![zero, zero]);
    let mut int_block_facts = int_facts();
    int_block_facts.effects = None;
    int_block_facts.defects = None;
    let i = b.block_param(header, "i", int_block_facts.clone());
    let total = b.block_param(header, "total", int_block_facts.clone());
    b.br(header, body, Vec::new());
    let arr = b.array_repeat(body, i, four, Type::Int, ArrayElementLayout::Word);
    b.br(body, inner, vec![arr]);
    let p = b.block_param(inner, "p", clone_param_facts(&b.f, arr));
    let len = b.array_len(inner, p);
    let total2 = b.bin(inner, BinaryOp::Add, total, len);
    let i2 = b.bin(inner, BinaryOp::Add, i, one);
    let cond = b.bin(inner, BinaryOp::Lt, i2, n);
    if escapes_iteration {
        let leave = b.block("leave");
        let q = b.block_param(leave, "q", clone_param_facts(&b.f, arr));
        b.cond_br(
            inner,
            cond,
            Branch::new(header, vec![i2, total2]),
            Branch::new(leave, vec![p]),
        );
        let qlen = b.array_len(leave, q);
        b.ret(leave, qlen);
    } else {
        let after = b.block("after");
        let out = b.block_param(after, "out", int_block_facts);
        b.cond_br(
            inner,
            cond,
            Branch::new(header, vec![i2, total2]),
            Branch::new(after, vec![total2]),
        );
        b.ret(after, out);
    }
    (b.f, arr, header)
}

#[test]
fn loop_region_alias_closure_rejects_escape_and_allows_loop_local_aliases() {
    let (local_function, local_arr, local_header) = loop_alias_fixture(false);
    verify(&local_function).unwrap();
    let local_plan = plans_for(&local_function, &FunctionMetadata::new());
    let local_arr_plan = local_plan.value(local_arr).unwrap();
    let StrategyPlan::Selected {
        strategy: MemoryStrategy::Region(local_region),
        ..
    } = local_arr_plan.strategy
    else {
        panic!("expected loop region for local alias fixture");
    };
    let local_region_index = u32::from(local_region.into_raw()) as usize;
    assert_eq!(
        local_plan.regions[local_region_index].kind,
        RegionKind::LoopIteration
    );
    assert_eq!(
        local_plan.regions[local_region_index].scope_block,
        Some(local_header)
    );

    let (escaping_function, escaping_arr, escaping_header) = loop_alias_fixture(true);
    verify(&escaping_function).unwrap();
    let escaping_plan = plans_for(&escaping_function, &FunctionMetadata::new());
    let escaping_arr_plan = escaping_plan.value(escaping_arr).unwrap();
    let StrategyPlan::Selected {
        strategy: MemoryStrategy::Region(escaping_region),
        ..
    } = escaping_arr_plan.strategy
    else {
        panic!("expected function region for escaping alias baseline");
    };
    let escaping_region_index = u32::from(escaping_region.into_raw()) as usize;
    assert_eq!(
        escaping_plan.regions[escaping_region_index].kind,
        RegionKind::Function
    );

    // Forge the function region into a loop-iteration region with a header reset and no
    // function-exit resets. Escape through the block-parameter alias chain must still fail.
    let mut forged = escaping_plan.clone();
    forged.source.regions[escaping_region].kind = RegionKind::LoopIteration;
    forged.regions[escaping_region_index].kind = RegionKind::LoopIteration;
    forged.regions[escaping_region_index].scope_block = Some(escaping_header);
    for block in &mut forged.blocks {
        block.ops.retain(|op| {
            !matches!(
                op,
                PlanOp::RegionReset { region, .. } if *region == escaping_region
            )
        });
    }
    if let Some(header_block) = forged
        .blocks
        .iter_mut()
        .find(|block| block.block == escaping_header)
    {
        header_block.ops.insert(
            0,
            PlanOp::RegionReset {
                source_index: None,
                region: escaping_region,
            },
        );
    }
    let errors = verify_plan_function(&forged).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.kind == PlanErrorKind::RegionLifetime
                && (error.message.contains("alias")
                    || error.message.contains("iteration boundary")
                    || error.message.contains("outside the loop iteration"))
        }),
        "{errors:?}"
    );
}

fn read_only_call_input(callee_escape_override: Option<EscapeState>) -> PlanInput {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("read_len", Type::Int);
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    let clen = callee.array_len(centry, ca);
    callee.ret(centry, clen);
    let callee_index = input.add_function(callee.f);
    let mut caller = B::new("caller_read", Type::Int);
    let cx = caller.param(
        "x",
        array_facts(Type::Int, Some(Ownership::Shared), Some(layout), Vec::new()),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    let mut call = CallSiteInput::direct(caller_index, callee_index, vec![cx]).with_block(entry);
    if let Some(escape) = callee_escape_override {
        call = call.with_arg_escape(0, escape);
    }
    input.add_call(call);
    input
}

fn identity_array_input(arg_escape: Option<EscapeState>) -> PlanInput {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("identity_array", Type::Array(Box::new(Type::Int)));
    let ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(layout.clone()),
            Vec::new(),
        ),
    );
    let centry = callee.f.entry;
    callee.ret(centry, ca);
    let callee_index = input.add_function(callee.f);
    let mut caller = B::new("caller_identity", Type::Int);
    let cx = caller.param(
        "x",
        array_facts(Type::Int, Some(Ownership::Shared), Some(layout), Vec::new()),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    let mut call = CallSiteInput::direct(caller_index, callee_index, vec![cx])
        .with_block(entry)
        .with_result(cx);
    if let Some(escape) = arg_escape {
        call = call.with_arg_escape(0, escape);
    }
    input.add_call(call);
    input
}

fn identity_array_module(arg_escape: Option<EscapeState>) -> Result<PlanModule, PlanError> {
    plan_module(&identity_array_input(arg_escape), &CostModel::default())
}

#[test]
fn escape_overrides_are_monotone_and_cannot_weaken_callee_escapes() {
    // Callee returns its parameter, so the parameter escapes. A NonEscaping override weakens it
    // and must be rejected by planning.
    let error = identity_array_module(Some(EscapeState::NonEscaping)).unwrap_err();
    assert!(
        error.message.contains("weakens callee parameter escape"),
        "{error}"
    );
    let unknown_weakening = identity_array_module(Some(EscapeState::Unknown)).unwrap_err();
    assert!(
        unknown_weakening
            .message
            .contains("weakens callee parameter escape"),
        "{unknown_weakening}"
    );

    // Equal or stronger overrides are accepted.
    let escaping_override = identity_array_module(Some(EscapeState::Escaping))
        .expect("Escaping override on an escaping parameter is monotone");
    verify_plan(&escaping_override).unwrap_or_else(|errors| {
        panic!(
            "monotone escaping override verifies: {:#?}",
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    let baseline = identity_array_module(None).expect("baseline identity call plans");
    verify_plan(&baseline).unwrap();
    let mut forged = baseline.clone();
    forged.calls[0].escape_overrides[0] = Some(EscapeState::NonEscaping);
    forged.calls[0].escapes[0] = EscapeState::NonEscaping;
    let errors = verify_plan(&forged).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == PlanErrorKind::ConstraintMismatch),
        "{errors:?}"
    );

    // Unknown is allowed on a non-escaping callee parameter and triggers conservative
    // fallbacks.
    let mut input = read_only_call_input(Some(EscapeState::Unknown));
    let module = plan_module(&input, &CostModel::default()).expect("unknown override plans");
    verify_plan(&module).unwrap_or_else(|errors| {
        panic!(
            "unknown override verifies: {:#?}",
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    assert_eq!(module.calls[0].escapes[0], EscapeState::Unknown);
    // NonEscaping on the same non-escaping callee is monotone and accepted.
    input = read_only_call_input(Some(EscapeState::NonEscaping));
    let module = plan_module(&input, &CostModel::default()).expect("non-escaping override plans");
    verify_plan(&module).unwrap();
}

#[test]
fn metadata_constraints_join_monotonically_with_body_facts() {
    let (function, _value) = unsafe_readonly_function("unsafe_suspend");
    let metadata = FunctionMetadata::new().with_may_suspend(ConstraintState::Known(false));
    let plan = plan_function(&function, &metadata, &CostModel::default()).unwrap();
    verify_plan_function(&plan).unwrap_or_else(|errors| {
        panic!(
            "monotone metadata plan verifies: {:#?}",
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    assert!(plan.function_constraints.local_may_suspend.is_true());
    assert_eq!(
        plan.function_constraints.metadata_may_suspend,
        Some(ConstraintState::Known(false))
    );
    assert!(plan.function_constraints.may_suspend.is_true());
}

#[derive(Debug, Clone, Copy)]
enum LoopAliasKind {
    Share,
    ReprConvert,
}

fn loop_alias_instruction_fixture(
    kind: LoopAliasKind,
    escapes_iteration: bool,
) -> (Function, ValueId, ValueId, BlockId) {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new(
        match (kind, escapes_iteration) {
            (LoopAliasKind::Share, false) => "loop_share_local",
            (LoopAliasKind::Share, true) => "loop_share_escape",
            (LoopAliasKind::ReprConvert, false) => "loop_convert_local",
            (LoopAliasKind::ReprConvert, true) => "loop_convert_escape",
        },
        Type::Int,
    );
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let four = b.c_int(entry, 4);
    let header = b.block("header");
    let body = b.block("body");
    let inner = b.block("inner");
    b.br(entry, header, vec![zero, zero]);
    let mut int_block_facts = int_facts();
    int_block_facts.effects = None;
    int_block_facts.defects = None;
    let i = b.block_param(header, "i", int_block_facts.clone());
    let total = b.block_param(header, "total", int_block_facts.clone());
    b.br(header, body, Vec::new());
    let arr = b.array_repeat(body, i, four, Type::Int, layout);
    let alias = match kind {
        LoopAliasKind::Share => {
            let arr_facts = b.f.values[arr].facts.clone();
            b.share(body, arr, &arr_facts)
        }
        LoopAliasKind::ReprConvert => {
            let mut facts = b.f.values[arr].facts.clone();
            facts.repr = Repr::Region;
            facts.ownership = Some(Ownership::Shared);
            facts.provenance = Provenance::Derived {
                rule: SmolStr::from("loop convert alias"),
                sources: vec![arr],
            };
            let op = InstOp::ReprConvert {
                value: arr,
                to: Repr::Region,
                kind: ConversionKind::ToRegion,
            };
            let alias = b.alloc("converted", facts);
            b.emit(body, Some(alias), op);
            alias
        }
    };
    b.br(body, inner, vec![alias]);
    let p = b.block_param(inner, "p", clone_param_facts(&b.f, alias));
    let len = b.array_len(inner, p);
    let total2 = b.bin(inner, BinaryOp::Add, total, len);
    let i2 = b.bin(inner, BinaryOp::Add, i, one);
    let cond = b.bin(inner, BinaryOp::Lt, i2, n);
    if escapes_iteration {
        let leave = b.block("leave");
        let q = b.block_param(leave, "q", clone_param_facts(&b.f, alias));
        b.cond_br(
            inner,
            cond,
            Branch::new(header, vec![i2, total2]),
            Branch::new(leave, vec![p]),
        );
        let qlen = b.array_len(leave, q);
        b.ret(leave, qlen);
    } else {
        let after = b.block("after");
        let out = b.block_param(after, "out", int_block_facts);
        b.cond_br(
            inner,
            cond,
            Branch::new(header, vec![i2, total2]),
            Branch::new(after, vec![total2]),
        );
        b.ret(after, out);
    }
    (b.f, arr, alias, header)
}

fn forge_loop_region_plan(plan: &PlanFunction, root: ValueId, header: BlockId) -> PlanFunction {
    let StrategyPlan::Selected {
        strategy: MemoryStrategy::Region(region),
        ..
    } = &plan.value(root).unwrap().strategy
    else {
        panic!("expected a region baseline");
    };
    let region = *region;
    let region_index = u32::from(region.into_raw()) as usize;
    let mut forged = plan.clone();
    forged.source.regions[region].kind = RegionKind::LoopIteration;
    forged.regions[region_index].kind = RegionKind::LoopIteration;
    forged.regions[region_index].scope_block = Some(header);
    for block in &mut forged.blocks {
        block.ops.retain(|op| {
            !matches!(
                op,
                PlanOp::RegionReset { region: r, .. } if *r == region
            )
        });
    }
    if let Some(header_block) = forged.blocks.iter_mut().find(|block| block.block == header) {
        header_block.ops.insert(
            0,
            PlanOp::RegionReset {
                source_index: None,
                region,
            },
        );
    }
    forged
}

#[test]
fn share_and_repr_convert_loop_aliases_cannot_escape_iteration() {
    for kind in [LoopAliasKind::Share, LoopAliasKind::ReprConvert] {
        let (local_fn, local_arr, local_alias, local_header) =
            loop_alias_instruction_fixture(kind, false);
        verify(&local_fn).unwrap();
        let local_plan = plans_for(&local_fn, &FunctionMetadata::new());
        let local_root = local_plan.value(local_arr).unwrap();
        let StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(local_region),
            ..
        } = &local_root.strategy
        else {
            panic!("expected loop region for loop-local alias");
        };
        let local_region_index = u32::from(local_region.into_raw()) as usize;
        assert_eq!(
            local_plan.regions[local_region_index].kind,
            RegionKind::LoopIteration
        );
        assert_eq!(
            local_plan.regions[local_region_index].scope_block,
            Some(local_header)
        );
        assert!(local_plan.value(local_alias).is_some());
        verify_plan_function(&local_plan).unwrap_or_else(|errors| {
            panic!(
                "loop-local alias plan verifies: {:#?}",
                errors.iter().map(ToString::to_string).collect::<Vec<_>>()
            )
        });

        let (escape_fn, escape_arr, escape_alias, escape_header) =
            loop_alias_instruction_fixture(kind, true);
        verify(&escape_fn).unwrap();
        let escape_plan = plans_for(&escape_fn, &FunctionMetadata::new());
        let escape_root = escape_plan.value(escape_arr).unwrap();
        let StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(escape_region),
            ..
        } = &escape_root.strategy
        else {
            panic!("expected function region for escaping alias baseline");
        };
        let escape_region_index = u32::from(escape_region.into_raw()) as usize;
        assert_eq!(
            escape_plan.regions[escape_region_index].kind,
            RegionKind::Function
        );
        assert!(escape_plan.value(escape_alias).is_some());
        verify_plan_function(&escape_plan).unwrap_or_else(|errors| {
            panic!(
                "escaping alias baseline verifies: {:#?}",
                errors.iter().map(ToString::to_string).collect::<Vec<_>>()
            )
        });

        let forged = forge_loop_region_plan(&escape_plan, escape_arr, escape_header);
        let errors = verify_plan_function(&forged).unwrap_err();
        assert!(
            errors.iter().any(|error| {
                error.kind == PlanErrorKind::RegionLifetime
                    && (error.message.contains("alias")
                        || error.message.contains("iteration boundary")
                        || error.message.contains("outside the loop iteration"))
            }),
            "{errors:?}"
        );
    }
}

#[test]
fn read_only_callee_with_monotone_override_matrix_verifies() {
    for escape in [
        None,
        Some(EscapeState::NonEscaping),
        Some(EscapeState::Unknown),
        Some(EscapeState::Escaping),
    ] {
        let input = read_only_call_input(escape);
        let module = plan_module(&input, &CostModel::default()).unwrap_or_else(|error| {
            panic!("read-only callee with override {escape:?} must plan: {error}")
        });
        verify_plan(&module).unwrap_or_else(|errors| {
            panic!(
                "read-only callee with override {escape:?} verifies: {:#?}",
                errors.iter().map(ToString::to_string).collect::<Vec<_>>()
            )
        });
        if escape == Some(EscapeState::Escaping) {
            assert_eq!(module.functions[0].params[0].convention, Convention::Deopt);
            assert_eq!(
                module.calls[0].arg_conventions[0].convention,
                Convention::Deopt
            );
            assert!(matches!(
                module.calls[0].specialization,
                CallSpecialization::Deopt { .. }
            ));
        }
    }
}

fn result_slotless_resource_input(obligations: Obligations) -> PlanInput {
    let layout = ArrayElementLayout::Word;
    let metadata = FunctionMetadata::new()
        .with_type_obligations(Type::Array(Box::new(Type::Int)), obligations);
    let mut input = PlanInput::new();
    let mut callee = B::new("make_resource_result", Type::Array(Box::new(Type::Int)));
    let centry = callee.f.entry;
    let czero = callee.c_int(centry, 0);
    let cfour = callee.c_int(centry, 4);
    let carr = callee.array_repeat(centry, czero, cfour, Type::Int, layout);
    callee.ret(centry, carr);
    let callee_index = input.add_function_with_metadata(callee.f, metadata);
    let mut caller = B::new("caller_without_result", Type::Int);
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, Vec::new()).with_block(entry));
    input
}

fn slotless_unique_result_input() -> PlanInput {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("make_unique_result", Type::Array(Box::new(Type::Int)));
    let centry = callee.f.entry;
    let czero = callee.c_int(centry, 0);
    let cfour = callee.c_int(centry, 4);
    let carr = callee.array_repeat(centry, czero, cfour, Type::Int, layout);
    callee.ret(centry, carr);
    let callee_index = input.add_function(callee.f);
    let mut caller = B::new("caller_ignores_unique", Type::Int);
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, Vec::new()).with_block(entry));
    input
}

#[test]
fn resultless_calls_require_slots_for_release_conventions_but_allow_value_and_unique() {
    for obligations in [
        Obligations::pure_data().with_finalizer(),
        Obligations::pure_data().with_with_release(),
    ] {
        let input = result_slotless_resource_input(obligations);
        for function in &input.functions {
            verify(&function.function).expect("source function verifies");
        }
        let error = plan_module(&input, &CostModel::default()).unwrap_err();
        assert!(
            error.message.contains("input contract")
                && error.message.contains("requires a result slot"),
            "{error}"
        );
        assert_eq!(error.function.as_deref(), Some("make_resource_result"));
    }

    let unique_input = slotless_unique_result_input();
    for function in &unique_input.functions {
        verify(&function.function).expect("source function verifies");
    }
    let unique_module = plan_module(&unique_input, &CostModel::default())
        .expect("unique result without slot plans");
    verify_plan(&unique_module).unwrap_or_else(|errors| {
        panic!(
            "unique slotless module verifies: {:#?}",
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    assert_eq!(
        unique_module.functions[0].result.convention,
        Convention::Unique
    );
    assert_eq!(unique_module.calls[0].result, None);

    let value_input = read_only_call_input(None);
    let value_module =
        plan_module(&value_input, &CostModel::default()).expect("value result without slot plans");
    verify_plan(&value_module).unwrap();
    assert_eq!(
        value_module.functions[0].result.convention,
        Convention::Value
    );
    assert_eq!(value_module.calls[0].result, None);
}

#[test]
fn pure_inline_unknown_escape_parameters_deopt_and_verify() {
    let fixtures = [
        (Type::Int, Repr::Scalar(Scalar::I32)),
        (Type::Record(vec![Type::Int]), Repr::InlineAggregate),
        (Type::Sum(vec![vec![Type::Int]]), Repr::Ref),
    ];
    for (ty, repr) in fixtures {
        let mut b = B::new("pure_inline_unknown_escape", Type::Int);
        let x = b.param("x", base_facts(ty.clone(), repr));
        let entry = b.f.entry;
        let zero = b.c_int(entry, 0);
        b.ret(entry, zero);
        verify(&b.f).unwrap();
        let metadata = FunctionMetadata::new().with_escape(x, EscapeState::Unknown);
        let plan = plan_function(&b.f, &metadata, &CostModel::default())
            .unwrap_or_else(|error| panic!("pure inline {ty} plans with unknown escape: {error}"));
        verify_plan_function(&plan).unwrap_or_else(|errors| {
            panic!(
                "pure inline {ty} plan verifies: {:#?}",
                errors.iter().map(ToString::to_string).collect::<Vec<_>>()
            )
        });
        let x_plan = plan.value(x).unwrap();
        assert!(matches!(
            x_plan.strategy,
            StrategyPlan::Deopt { ref reason } if reason.code == FallbackCode::EscapeUnknown
        ));
        assert_eq!(plan.params[0].convention, Convention::Deopt);
    }
}

fn pure_inline_unknown_escape_input(ty: Type, repr: Repr) -> PlanInput {
    let mut b = B::new("pure_inline_module_param", Type::Int);
    let x = b.param("x", base_facts(ty, repr));
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let mut input = PlanInput::new();
    input.functions.push(FunctionInput::with_metadata(
        b.f,
        FunctionMetadata::new().with_escape(x, EscapeState::Unknown),
    ));
    input
}

fn pure_inline_call_with_deopt_caller_input(ty: Type, repr: Repr) -> PlanInput {
    let mut input = PlanInput::new();
    let mut callee = B::new("pure_inline_callee", Type::Int);
    let _callee_x = callee.param("x", base_facts(ty.clone(), repr));
    let callee_entry = callee.f.entry;
    let callee_zero = callee.c_int(callee_entry, 0);
    callee.ret(callee_entry, callee_zero);
    let callee_index = input.add_function(callee.f);

    let mut caller = B::new("pure_inline_caller_deopt", Type::Int);
    let caller_x = caller.param("x", base_facts(ty, repr));
    let caller_entry = caller.f.entry;
    let caller_zero = caller.c_int(caller_entry, 0);
    caller.ret(caller_entry, caller_zero);
    let caller_index = input.functions.len();
    input.functions.push(FunctionInput::with_metadata(
        caller.f,
        FunctionMetadata::new().with_escape(caller_x, EscapeState::Unknown),
    ));
    input.add_call(
        CallSiteInput::direct(caller_index, callee_index, vec![caller_x]).with_block(caller_entry),
    );
    input
}

#[test]
fn pure_inline_callee_deopts_parameter_convention_for_deopt_caller_arguments() {
    let fixtures = [
        (Type::Int, Repr::Scalar(Scalar::I32)),
        (Type::Record(vec![Type::Int]), Repr::InlineAggregate),
        (Type::Sum(vec![vec![Type::Int]]), Repr::Ref),
    ];
    for (ty, repr) in fixtures {
        let input = pure_inline_call_with_deopt_caller_input(ty.clone(), repr);
        for function in &input.functions {
            verify(&function.function)
                .unwrap_or_else(|errors| panic!("pure inline {ty} source verifies: {errors:?}"));
        }
        let module = plan_module(&input, &CostModel::default()).unwrap_or_else(|error| {
            panic!("pure inline {ty} with Deopt caller argument plans: {error}")
        });
        verify_plan(&module).unwrap_or_else(|errors| {
            panic!(
                "pure inline {ty} with Deopt caller argument verifies: {:#?}",
                errors.iter().map(ToString::to_string).collect::<Vec<_>>()
            )
        });
        let caller_plan = &module.functions[1];
        let callee_plan = &module.functions[0];
        let caller_arg = caller_plan.source.params[0];
        assert!(matches!(
            caller_plan.value(caller_arg).unwrap().strategy,
            StrategyPlan::Deopt { ref reason } if reason.code == FallbackCode::EscapeUnknown
        ));
        assert!(matches!(
            callee_plan
                .value(callee_plan.source.params[0])
                .unwrap()
                .strategy,
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Stack | MemoryStrategy::Inline,
                ..
            }
        ));
        assert_eq!(callee_plan.params[0].convention, Convention::Deopt);
        assert_eq!(caller_plan.params[0].convention, Convention::Deopt);
        assert_eq!(
            module.calls[0].arg_conventions[0].convention,
            Convention::Deopt
        );
        assert!(matches!(
            module.calls[0].specialization,
            CallSpecialization::Deopt { .. }
        ));
    }
}

fn assert_plan_self_consistent(label: &str, input: PlanInput) -> Result<PlanModule, PlanError> {
    let first = plan_module(&input, &CostModel::default());
    let second = plan_module(&input, &CostModel::default());
    match (&first, &second) {
        (Ok(a), Ok(b)) => assert_eq!(a, b, "{label}: planning must be deterministic"),
        (Err(a), Err(b)) => assert_eq!(
            a.to_string(),
            b.to_string(),
            "{label}: planning errors must be deterministic"
        ),
        _ => panic!("{label}: planning changed between identical invocations"),
    }
    match first {
        Ok(module) => {
            verify_plan(&module).unwrap_or_else(|errors| {
                panic!(
                    "{label}: successful planner output must verify: {:#?}",
                    errors.iter().map(ToString::to_string).collect::<Vec<_>>()
                )
            });
            Ok(module)
        }
        Err(error) => {
            assert!(
                !error.message.trim().is_empty(),
                "{label}: planner error has an empty message"
            );
            Err(error)
        }
    }
}

#[test]
fn planner_verifier_self_consistency_matrix() {
    let mut cases: Vec<(String, PlanInput)> = Vec::new();
    for escape in [
        None,
        Some(EscapeState::NonEscaping),
        Some(EscapeState::Unknown),
        Some(EscapeState::Escaping),
    ] {
        cases.push((
            format!("read_only_callee_override_{escape:?}"),
            read_only_call_input(escape),
        ));
    }
    for kind in [LoopAliasKind::Share, LoopAliasKind::ReprConvert] {
        for escapes in [false, true] {
            let (function, _, _, _) = loop_alias_instruction_fixture(kind, escapes);
            let mut input = PlanInput::new();
            input.add_function(function);
            cases.push((format!("loop_alias_{kind:?}_{escapes}"), input));
        }
    }
    for (label, ty, repr) in [
        ("pure_scalar", Type::Int, Repr::Scalar(Scalar::I32)),
        (
            "pure_record",
            Type::Record(vec![Type::Int]),
            Repr::InlineAggregate,
        ),
        ("pure_sum", Type::Sum(vec![vec![Type::Int]]), Repr::Ref),
    ] {
        cases.push((
            format!("unknown_escape_{label}"),
            pure_inline_unknown_escape_input(ty.clone(), repr),
        ));
        cases.push((
            format!("pure_inline_callee_deopt_caller_{label}"),
            pure_inline_call_with_deopt_caller_input(ty, repr),
        ));
    }
    cases.push(("unique_call".to_owned(), unique_call_input(|call| call)));
    cases.push((
        "unique_call_fail".to_owned(),
        unique_call_input(|call| call.with_may_fail(ConstraintState::Known(true))),
    ));
    cases.push((
        "unique_call_suspend_unknown".to_owned(),
        unique_call_input(|call| call.with_may_suspend(ConstraintState::Unknown)),
    ));
    cases.push((
        "unique_call_escape".to_owned(),
        unique_call_input(|call| call.with_arg_escape(0, EscapeState::Escaping)),
    ));
    let mut finalizer_input = unique_call_input(|call| call);
    for function in &mut finalizer_input.functions {
        function.metadata.type_obligations.push((
            Type::Array(Box::new(Type::Int)),
            Obligations::pure_data().with_finalizer(),
        ));
    }
    cases.push(("unique_call_finalizer".to_owned(), finalizer_input));
    for kind in ["unsafe_suspend", "unsafe_host", "unsafe_fail"] {
        let (function, _) = unsafe_readonly_function(kind);
        let mut input = PlanInput::new();
        input.add_function(function);
        cases.push((format!("unsafe_{kind}"), input));
    }
    let (suspend_function, suspend_value) = unsafe_readonly_function("unsafe_suspend");
    let mut suppress_input = PlanInput::new();
    suppress_input.functions.push(FunctionInput::with_metadata(
        suspend_function,
        FunctionMetadata::new()
            .with_may_suspend(ConstraintState::Known(false))
            .with_escape(suspend_value, EscapeState::NonEscaping),
    ));
    cases.push(("monotone_metadata_known_false".to_owned(), suppress_input));
    cases.push((
        "slotless_unique_result".to_owned(),
        slotless_unique_result_input(),
    ));
    cases.push((
        "error_weakening_override".to_owned(),
        identity_array_input(Some(EscapeState::NonEscaping)),
    ));
    cases.push((
        "error_result_slot_required".to_owned(),
        result_slotless_resource_input(Obligations::pure_data().with_finalizer()),
    ));

    for (label, input) in cases {
        for function in &input.functions {
            verify(&function.function).unwrap_or_else(|errors| {
                panic!("{label}: source function must verify before planning: {errors:?}")
            });
        }
        let result = assert_plan_self_consistent(&label, input);
        if label.starts_with("error_") {
            let error = result.expect_err("expected structured planner error");
            if label == "error_weakening_override" {
                assert!(
                    error.message.contains("weakens callee parameter escape"),
                    "{error}"
                );
            } else {
                assert!(
                    error.message.contains("input contract")
                        && error.message.contains("requires a result slot"),
                    "{error}"
                );
            }
        } else {
            result.unwrap_or_else(|error| panic!("{label}: unexpected planner error: {error}"));
        }
    }
}
