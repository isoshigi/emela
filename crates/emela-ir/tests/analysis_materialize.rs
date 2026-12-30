//! Proof-analysis and plan-materialisation tests.

use emela_core::{
    EnumDef, Expr as CoreExpr, Lit as CoreLit, Module as CoreModule, Type as CoreType,
    TypeId as CoreTypeId, VariantDef, WithBind,
};
use emela_ir::plan::*;
use emela_ir::*;
use smol_str::SmolStr;

fn base_facts(ty: Type, repr: Repr) -> Facts {
    let mut f = Facts::new(ty, repr);
    f.effects = Some(Row::pure());
    f.defects = Some(Row::pure());
    f
}

fn int_facts() -> Facts {
    base_facts(Type::Int, Repr::Scalar(Scalar::I32))
}

fn array_facts(
    elem: Type,
    ownership: Option<Ownership>,
    layout: ArrayElementLayout,
    sizes: Vec<SizeFact>,
) -> Facts {
    let mut f = base_facts(Type::Array(Box::new(elem)), Repr::Ref);
    f.ownership = ownership;
    f.element_layout = Some(layout);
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

    fn c_int(&mut self, block: BlockId, value: i32) -> ValueId {
        let v = self.alloc("int", int_facts());
        self.emit(block, Some(v), InstOp::Const(Const::Int(value as i64)));
        v
    }

    fn bin(&mut self, block: BlockId, op: BinaryOp, lhs: ValueId, rhs: ValueId) -> ValueId {
        let ty = match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Rem => Type::Int,
            _ => Type::Bool,
        };
        let repr = match ty {
            Type::Int | Type::Bool => Repr::Scalar(Scalar::I32),
            _ => unreachable!(),
        };
        let op_value = InstOp::Binary { op, lhs, rhs };
        let facts = result_facts(&op_value, ty, repr, None, None, Vec::new());
        let v = self.alloc("bin", facts);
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
        let facts = result_facts(
            &op,
            self.f.values[value].facts.ty.clone(),
            Repr::Ref,
            Some(Ownership::Shared),
            Some(layout),
            self.f.values[value].facts.sizes.clone(),
        );
        let result = self.alloc("share", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn ret(&mut self, block: BlockId, value: ValueId) {
        self.term(block, Terminator::Return { value });
    }
}

fn assert_plan_ok(plan: &PlanFunction) {
    verify_plan_function(plan).unwrap_or_else(|errors| {
        panic!(
            "{} plan failed verification: {:?}",
            plan.name,
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
}

fn plan_with_derived(function: &Function) -> PlanFunction {
    verify(function).unwrap_or_else(|errors| {
        panic!(
            "source {} failed verification: {:?}",
            function.name,
            errors.iter().map(ToString::to_string).collect::<Vec<_>>()
        )
    });
    let metadata = derive_function_metadata(function);
    let plan = plan_function(function, &metadata, &CostModel::default()).expect("plan succeeds");
    assert_plan_ok(&plan);
    plan
}

#[test]
fn escape_and_read_only_analysis_covers_extraction_containers_and_calls() {
    // Record field extraction escapes when the extracted array is returned.
    let mut b = B::new("record_extract_escape", Type::Array(Box::new(Type::Int)));
    let layout = ArrayElementLayout::Word;
    let record_ty = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
    let record_facts = base_facts(record_ty, Repr::InlineAggregate);
    let r = b.param("r", record_facts);
    let entry = b.f.entry;
    let get_op = InstOp::RecordGet { base: r, index: 0 };
    let mut get_facts = base_facts(Type::Array(Box::new(Type::Int)), Repr::Ref);
    get_facts.ownership = Some(Ownership::Shared);
    get_facts.element_layout = Some(layout.clone());
    let extracted = b.alloc("extracted", get_facts);
    b.emit(entry, Some(extracted), get_op);
    b.ret(entry, extracted);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis succeeds");
    assert_eq!(proof.values[&r].escape, EscapeState::Escaping);
    assert_eq!(proof.values[&extracted].escape, EscapeState::Escaping);
    assert!(!proof.values[&r].read_only);

    // A container value returned to the caller propagates escape to stored elements.
    let mut b = B::new(
        "container_escape",
        Type::Array(Box::new(Type::Array(Box::new(Type::Int)))),
    );
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let inner = b.array_repeat(entry, zero, four, Type::Int, layout.clone());
    let outer_ty = Type::Array(Box::new(Type::Array(Box::new(Type::Int))));
    let op = InstOp::ArrayFromList { elems: vec![inner] };
    let outer_facts = result_facts(
        &op,
        outer_ty,
        Repr::Ref,
        Some(Ownership::Unique),
        Some(ArrayElementLayout::Word),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(1),
        }],
    );
    let outer = b.alloc("outer", outer_facts);
    b.emit(entry, Some(outer), op);
    b.ret(entry, outer);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis succeeds");
    assert_eq!(proof.values[&outer].escape, EscapeState::Escaping);
    assert_eq!(
        proof.values[&inner].escape,
        EscapeState::Escaping,
        "storing an array in a returned container makes the stored value escape"
    );

    // Read-only callee and a caller passing the array through a direct call.
    let mut input = PlanInput::new();
    let mut callee = B::new("read_len", Type::Int);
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

    let mut caller = B::new("caller", Type::Int);
    let cx = caller.param(
        "x",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, vec![cx]).with_block(entry));
    let proofs = analyze_plan_input(&input).expect("module analysis succeeds");
    assert_eq!(proofs[0].values[&ca].escape, EscapeState::NonEscaping);
    assert!(proofs[0].values[&ca].read_only);
    assert!(proofs[1].values[&cx].read_only);
    assert!(proofs[1].values[&cx].call_can_borrow);
    assert!(proofs[0].pure);

    // The callee returning its parameter makes the caller argument escape across the call.
    let mut input = PlanInput::new();
    let mut escaped_callee = B::new("identity", Type::Array(Box::new(Type::Int)));
    let ca = escaped_callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let centry = escaped_callee.f.entry;
    escaped_callee.ret(centry, ca);
    let callee_index = input.add_function(escaped_callee.f);
    let mut caller = B::new("caller_identity", Type::Int);
    let cx = caller.param(
        "x",
        array_facts(Type::Int, Some(Ownership::Shared), layout, Vec::new()),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, vec![cx]).with_block(entry));
    let proofs = analyze_plan_input(&input).expect("module analysis succeeds");
    assert_eq!(proofs[0].values[&ca].escape, EscapeState::Escaping);
    assert_eq!(proofs[1].values[&cx].escape, EscapeState::Escaping);
    assert!(!proofs[1].values[&cx].read_only);
}

#[test]
fn unique_proofs_cover_joins_loops_share_and_repr_convert() {
    let layout = ArrayElementLayout::Word;

    // Branch join of one unique allocation proves the join parameter unique.
    let mut b = B::new("join_unique", Type::Array(Box::new(Type::Int)));
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, layout.clone());
    let join = b.block("join");
    let mut param_facts = array_facts(
        Type::Int,
        Some(Ownership::Owned),
        layout.clone(),
        Vec::new(),
    );
    param_facts.effects = None;
    param_facts.defects = None;
    let p = b.block_param(join, "p", param_facts);
    b.br(entry, join, vec![arr]);
    b.ret(join, p);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis succeeds");
    assert!(proof.values[&arr].proven_unique);
    assert!(proof.values[&p].proven_unique);
    assert!(proof.values[&p].shared_free());
    assert!(!proof.values[&p].static_unique);
    let plan = plan_with_derived(&b.f);
    let p_plan = plan.value(p).unwrap();
    assert!(matches!(
        p_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Unique,
            ..
        }
    ));
    assert!(plan_rule_contains(&plan, p, "derived-unique-flow"));

    // Loop header parameter receiving a unique allocation and passing itself on the back edge.
    let mut b = B::new("loop_unique", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, layout.clone());
    let header = b.block("header");
    let exit = b.block("exit");
    b.br(entry, header, vec![arr]);
    let mut header_facts = array_facts(
        Type::Int,
        Some(Ownership::Owned),
        layout.clone(),
        Vec::new(),
    );
    header_facts.effects = None;
    header_facts.defects = None;
    let hp = b.block_param(header, "loop_arr", header_facts);
    let header_len = b.array_len(header, hp);
    let cond_op = InstOp::Binary {
        op: BinaryOp::Gt,
        lhs: header_len,
        rhs: zero,
    };
    let cond_facts = result_facts(
        &cond_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let cond = b.alloc("cond", cond_facts);
    b.emit(header, Some(cond), cond_op);
    b.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(header, vec![hp]),
            else_branch: Branch::new(exit, Vec::new()),
        },
    );
    let out = b.c_int(exit, 0);
    b.ret(exit, out);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis succeeds");
    assert!(proof.values[&hp].proven_unique);
    let plan = plan_with_derived(&b.f);
    assert!(matches!(
        plan.value(hp).unwrap().strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Unique | MemoryStrategy::Borrowed,
            ..
        }
    ));

    // Share creates another owning token: neither the source nor the shared value is unique.
    let mut b = B::new("shared_not_unique", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let shared = b.share(entry, a, layout.clone());
    let len = b.array_len(entry, a);
    let out = b.bin(entry, BinaryOp::Add, len, zero);
    let _ = shared;
    b.ret(entry, out);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis succeeds");
    assert!(!proof.values[&a].proven_unique);
    assert!(!proof.values[&shared].proven_unique);
    assert_eq!(proof.values[&a].shares, 1);

    // ReprConvert of a unique value remains a unique alias when no Share is present.
    let mut b = B::new("convert_unique", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, layout);
    let op = InstOp::ReprConvert {
        value: arr,
        to: Repr::Box,
        kind: ConversionKind::Box,
    };
    let mut facts = b.f.values[arr].facts.clone();
    facts.repr = Repr::Box;
    facts.provenance = Provenance::Derived {
        rule: SmolStr::from("test-convert"),
        sources: vec![arr],
    };
    let converted = b.alloc("converted", facts);
    b.emit(entry, Some(converted), op);
    let out = b.c_int(entry, 1);
    b.ret(entry, out);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis succeeds");
    assert!(proof.values[&arr].proven_unique);
    assert!(proof.values[&converted].proven_unique);
}

fn plan_rule_contains(plan: &PlanFunction, value: ValueId, text: &str) -> bool {
    plan.values.iter().any(|planned| {
        planned.value == value
            && matches!(
                &planned.strategy,
                StrategyPlan::Selected { rule, .. } if rule.contains(text)
            )
    })
}

#[test]
fn purity_fail_suspend_host_and_defect_rows_follow_events_and_terminators() {
    let mut b = B::new("pure_math", Type::Int);
    let a = b.param("a", int_facts());
    let one = b.c_int(b.f.entry, 1);
    let sum = b.bin(b.f.entry, BinaryOp::Add, a, one);
    b.ret(b.f.entry, sum);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis");
    assert!(proof.pure);
    assert_eq!(proof.constraints.may_fail, ConstraintState::Known(false));
    assert_eq!(proof.constraints.may_suspend, ConstraintState::Known(false));
    assert!(!proof.constraints.host_interaction);
    assert_eq!(proof.effects, Some(Row::pure()));
    assert_eq!(proof.defects, Some(Row::pure()));

    let mut b = B::new("suspends", Type::Int);
    let entry = b.f.entry;
    let order = b.token();
    b.emit(
        entry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::Suspend,
            order,
            detail: None,
        }),
    );
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis");
    assert_eq!(proof.constraints.may_suspend, ConstraintState::Known(true));
    assert!(!proof.pure);
    assert!(
        proof
            .effects
            .as_ref()
            .is_some_and(|row| row.atoms().contains(&RowAtom::Effect(EffectAtom::Suspend)))
    );

    let mut b = B::new("host_call", Type::Int);
    let entry = b.f.entry;
    let order = b.token();
    b.emit(
        entry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::HostCall,
            order,
            detail: None,
        }),
    );
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis");
    assert!(proof.constraints.host_interaction);
    assert!(!proof.pure);

    let mut b = B::new("may_fail", Type::Int);
    let error_facts = base_facts(Type::Error, Repr::Ref);
    let error = b.param("err", error_facts);
    let order = b.token();
    b.term(b.f.entry, Terminator::Fail { error, order });
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis");
    assert_eq!(proof.constraints.may_fail, ConstraintState::Known(true));
    assert!(!proof.pure);

    let mut b = B::new("defects", Type::Int);
    let order = b.token();
    b.term(
        b.f.entry,
        Terminator::Defect(Defect {
            kind: DefectKind::AssertFailed,
            order,
            message: DefectMessage::Static(SmolStr::from("assert")),
        }),
    );
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis");
    assert!(!proof.pure);
    assert!(proof.defects.as_ref().is_some_and(|row| {
        row.atoms()
            .contains(&RowAtom::Defect(DefectKind::AssertFailed))
    }));
}

#[test]
fn type_obligations_propagate_through_core_and_ir_containers() {
    // IR type rules propagate through records, sums and arrays.
    let rules = vec![(Type::String, Obligations::pure_data().with_finalizer())];
    assert!(
        derive_type_obligations(
            &Type::Record(vec![Type::Array(Box::new(Type::String))]),
            &rules
        )
        .finalizer
    );
    assert!(
        derive_type_obligations(
            &Type::Sum(vec![vec![Type::Int], vec![Type::String]]),
            &rules
        )
        .finalizer
    );
    let with_rules = vec![(Type::String, Obligations::pure_data().with_with_release())];
    let sum = derive_type_obligations(
        &Type::Record(vec![Type::Sum(vec![vec![Type::String]])]),
        &with_rules,
    );
    assert!(sum.with_release);
    assert!(!sum.finalizer);

    // Monomorphic Core type obligations through arrays, tuples and enum variants.
    let mut core = CoreModule::new();
    let cell_int = core.intern(CoreType::Cell(CoreTypeId::INT));
    let array_cell = core.intern(CoreType::Array(cell_int));
    let tuple_cell = core.tuple(vec![CoreTypeId::INT, array_cell]);
    let cell_obligations = core_type_obligations(&core, tuple_cell);
    assert!(cell_obligations.finalizer);
    assert!(!cell_obligations.untracked);

    let any_tuple = core.tuple(vec![CoreTypeId::INT, CoreTypeId::ANY]);
    assert!(core_type_obligations(&core, any_tuple).untracked);
    assert!(core_type_obligations(&core, CoreTypeId::EVIDENCE).finalizer);

    let option = core.add_enum(EnumDef {
        name: "MaybeCell".to_owned(),
        params: 0,
        variants: vec![
            VariantDef::positional("Some", vec![cell_int]),
            VariantDef::unit("None"),
        ],
        error: false,
        external: false,
    });
    let option_ty = core.enum_type(option, Vec::new());
    assert!(core_type_obligations(&core, option_ty).finalizer);

    // A `with` release on a nested container type adds with_release to the container and keeps
    // the nested finalizer obligation.
    let holder_ty = core.intern(CoreType::Array(array_cell));
    let var = core.local("h", holder_ty);
    let managed = WithBind::managed(
        var,
        CoreExpr::Lit(CoreLit::Unit),
        "holder",
        CoreExpr::Lit(CoreLit::Unit),
    );
    let f = core.declare("with_holder", false);
    core.define(
        f,
        Vec::new(),
        CoreTypeId::UNIT,
        CoreExpr::With {
            binds: vec![managed],
            body: Box::new(CoreExpr::Lit(CoreLit::Unit)),
        },
    );
    let report = analyze_core_function_obligations(&core, f);
    assert!(report.with_release_types.contains(&holder_ty));
    let obligations = core_type_obligations(&core, holder_ty);
    assert!(obligations.finalizer);
    let nested = core.intern(CoreType::Tuple(vec![CoreTypeId::INT, holder_ty]));
    assert!(core_type_obligations(&core, nested).finalizer);
}

#[test]
fn range_and_size_analysis_keeps_unknown_values_unknown() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("ranges", Type::Int);
    let entry = b.f.entry;
    let c0 = b.c_int(entry, 0);
    let c1 = b.c_int(entry, 1);
    let c2 = b.c_int(entry, 2);
    let list = b.array_from_list(entry, vec![c0, c1, c2], Type::Int, layout.clone());
    let len = b.array_len(entry, list);
    let two = b.c_int(entry, 2);
    let sum = b.bin(entry, BinaryOp::Add, len, two);
    let unknown = b.param("unknown", int_facts());
    let one = b.c_int(entry, 1);
    let unknown_sum = b.bin(entry, BinaryOp::Add, unknown, one);
    let _ = unknown_sum;
    let four = b.c_int(entry, 4);
    let repeat = b.array_repeat(entry, c0, four, Type::Int, layout.clone());
    let repeat_len = b.array_len(entry, repeat);
    let _ = repeat_len;
    b.ret(entry, sum);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis");
    assert_eq!(proof.values[&len].range, Some(IntRange { lo: 3, hi: 3 }));
    assert_eq!(proof.values[&sum].range, Some(IntRange { lo: 5, hi: 5 }));
    assert_eq!(proof.values[&unknown].range, None);
    assert_eq!(proof.values[&unknown_sum].range, None);
    assert_eq!(
        proof.values[&repeat_len].range,
        Some(IntRange { lo: 4, hi: 4 })
    );
    assert!(
        proof.values[&list]
            .sizes
            .iter()
            .any(|s| { s.relation == SizeRelation::Equal && s.other == SizeTerm::Const(3) })
    );
    assert!(
        proof.values[&repeat]
            .sizes
            .iter()
            .any(|s| { s.relation == SizeRelation::Equal && s.other == SizeTerm::Const(4) })
    );

    // The planner carries the same range/size proof and verifies it.
    let plan = plan_with_derived(&b.f);
    assert_eq!(
        plan.value(sum).unwrap().constraints.range,
        Some(IntRange { lo: 5, hi: 5 })
    );
    assert_eq!(plan.value(unknown).unwrap().constraints.range, None);

    // A loop counter whose range is not bounded stays unknown rather than inventing an interval.
    let mut b = B::new("loop_counter", Type::Int);
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    b.br(entry, header, vec![zero]);
    let i = b.block_param(header, "i", int_facts());
    let header_len = b.bin(header, BinaryOp::Lt, i, n);
    b.term(
        header,
        Terminator::CondBr {
            cond: header_len,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, Vec::new()),
        },
    );
    let one = b.c_int(body, 1);
    let next = b.bin(body, BinaryOp::Add, i, one);
    b.br(body, header, vec![next]);
    let out = b.c_int(exit, 0);
    b.ret(exit, out);
    verify(&b.f).unwrap();
    let proof = analyze_function(&b.f).expect("analysis");
    assert_eq!(proof.values[&i].range, None);
    assert_eq!(proof.values[&next].range, None);
    let metadata1 = derive_function_metadata(&b.f);
    let metadata2 = derive_function_metadata(&b.f);
    assert_eq!(metadata1, metadata2);
    assert_eq!(
        analyze_function(&b.f).unwrap(),
        analyze_function(&b.f).unwrap()
    );
    let plan1 = plan_function(&b.f, &metadata1, &CostModel::default()).unwrap();
    let plan2 = plan_function(&b.f, &metadata2, &CostModel::default()).unwrap();
    assert_eq!(plan1, plan2);
    assert_plan_ok(&plan1);
}

#[test]
fn materialization_produces_verified_low_ssa_and_preserves_execution() {
    let layout = ArrayElementLayout::Word;

    // Pure scalars/records: no conversions, verifier and evaluator agreement.
    let mut b = B::new("pure_add", Type::Int);
    let a = b.param("a", int_facts());
    let c = b.param("c", int_facts());
    let entry = b.f.entry;
    let sum = b.bin(entry, BinaryOp::Add, a, c);
    b.ret(entry, sum);
    let plan = plan_with_derived(&b.f);
    let materialized = materialize_function(&plan).expect("materializes");
    verify_materialized_function(&materialized).expect("materialized function verifies");
    assert!(materialized.conversions.is_empty());
    let args = [EvalValue::Int(20), EvalValue::Int(22)];
    let source = eval_traced_with_limit(&b.f, &args, 10_000);
    let low = eval_traced_with_limit(&materialized.function, &args, 10_000);
    assert_eq!(source.result.outcome, low.result.outcome);
    assert_eq!(source.trace, low.trace);

    // Unique store with explicit Alias/unique shape and evaluator agreement.
    let mut b = B::new("unique_store", Type::Array(Box::new(Type::Int)));
    let param = b.param(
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
    let len = b.array_len(entry, param);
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
    let seven = b.c_int(pass, 7);
    let set_op = InstOp::ArraySetUnique {
        array: param,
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
    let set_result = b.alloc("set", set_facts);
    b.emit(pass, Some(set_result), set_op);
    b.ret(pass, set_result);
    let plan = plan_with_derived(&b.f);
    let materialized = materialize_function(&plan).expect("materializes");
    verify_materialized_function(&materialized).expect("materialized verifies");
    let args = [EvalValue::Array(vec![
        EvalValue::Int(1),
        EvalValue::Int(2),
        EvalValue::Int(3),
    ])];
    let source = eval_traced_with_limit(&b.f, &args, 10_000);
    let low = eval_traced_with_limit(&materialized.function, &args, 10_000);
    assert_eq!(source.result.outcome, low.result.outcome);
    assert_eq!(
        low.result.outcome,
        Outcome::Returned(EvalValue::Array(vec![
            EvalValue::Int(7),
            EvalValue::Int(2),
            EvalValue::Int(3)
        ]))
    );

    // Read-only Share alias becomes explicit non-owning Alias with no Share op.
    let mut b = B::new("read_share", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let len = b.array_len(entry, a);
    let shared = b.share(entry, a, layout.clone());
    let shared_len = b.array_len(entry, shared);
    let out = b.bin(entry, BinaryOp::Add, len, shared_len);
    b.ret(entry, out);
    let plan = plan_with_derived(&b.f);
    let materialized = materialize_function(&plan).expect("materializes");
    verify_materialized_function(&materialized).expect("verifies");
    let has_alias = materialized.function.blocks.iter().any(|(_, block)| {
        block
            .insts
            .iter()
            .any(|i| matches!(i.op, InstOp::Alias { .. }))
    });
    let has_share = materialized.function.blocks.iter().any(|(_, block)| {
        block
            .insts
            .iter()
            .any(|i| matches!(i.op, InstOp::Share { .. }))
    });
    assert!(has_alias, "non-RC Share materialises as explicit Alias");
    assert!(!has_share, "non-RC Share must not emit Share");
    let args = [EvalValue::Array(vec![EvalValue::Int(21)])];
    let source = eval_traced_with_limit(&b.f, &args, 10_000);
    let low = eval_traced_with_limit(&materialized.function, &args, 10_000);
    assert_eq!(source.result.outcome, low.result.outcome);
    assert_eq!(source.trace, low.trace);
    assert_eq!(low.result.outcome, Outcome::Returned(EvalValue::Int(2)));

    // Fresh non-escaping loop allocation: explicit ToRegion conversion and RegionReset.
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
    let out_param = b.block_param(exit, "out", int_facts());
    let four = b.c_int(body, 4);
    let loop_arr = b.array_repeat(body, i, four, Type::Int, layout.clone());
    let loop_len = b.array_len(body, loop_arr);
    let total2 = b.bin(body, BinaryOp::Add, total, loop_len);
    let i2 = b.bin(body, BinaryOp::Add, i, one);
    b.br(body, header, vec![i2, total2]);
    b.ret(exit, out_param);
    let plan = plan_with_derived(&b.f);
    let materialized = materialize_function(&plan).expect("region loop materializes");
    verify_materialized_function(&materialized).expect("region loop low SSA verifies");
    let has_to_region = materialized.function.blocks.iter().any(|(_, block)| {
        block.insts.iter().any(|inst| {
            matches!(
                inst.op,
                InstOp::ReprConvert {
                    kind: ConversionKind::ToRegion,
                    ..
                }
            )
        })
    });
    let reset_count = materialized
        .function
        .blocks
        .iter()
        .flat_map(|(_, block)| &block.insts)
        .filter(|inst| matches!(inst.op, InstOp::RegionReset { .. }))
        .count();
    assert!(has_to_region, "region representation change is explicit");
    assert!(reset_count >= 1, "region reset is explicit");
    let args = [EvalValue::Int(3)];
    let source = eval_traced_with_limit(&b.f, &args, 10_000);
    let low = eval_traced_with_limit(&materialized.function, &args, 10_000);
    assert_eq!(source.result.outcome, low.result.outcome);
    assert_eq!(low.result.outcome, Outcome::Returned(EvalValue::Int(12)));
    assert!(low.result.counts.region_resets >= 1);
}

#[test]
fn materialization_preserves_finalizer_with_release_and_elided_drop_order() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("resource", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            layout.clone(),
            Vec::new(),
        ),
    );
    let mut string_facts = base_facts(Type::String, Repr::Ref);
    string_facts.ownership = Some(Ownership::Owned);
    let s = b.param("s", string_facts);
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
            b.emit(entry, None, InstOp::Drop { value: a });
        } else {
            b.emit(entry, None, InstOp::Drop { value: s });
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
    let plan = plan_function(&b.f, &metadata, &CostModel::default()).expect("plans");
    assert_plan_ok(&plan);
    let materialized = materialize_function(&plan).expect("resource materializes");
    verify_materialized_function(&materialized).expect("resource verifies");
    let args = [
        EvalValue::Array(vec![EvalValue::Int(1)]),
        EvalValue::String("x".to_owned()),
    ];
    let source_trace = eval_traced_with_limit(&b.f, &args, 10_000);
    let low_trace = eval_traced_with_limit(&materialized.function, &args, 10_000);
    assert_eq!(source_trace.trace, low_trace.trace);
    assert_eq!(
        low_trace.trace,
        vec![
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
        ]
    );

    // A pure-data drop is elided in the materialised function.
    let mut b = B::new("elide_drop", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, layout);
    let len = b.array_len(entry, arr);
    b.emit(entry, None, InstOp::Drop { value: arr });
    b.ret(entry, len);
    let plan = plan_with_derived(&b.f);
    let materialized = materialize_function(&plan).expect("elided drop materializes");
    verify_materialized_function(&materialized).expect("verifies");
    let drops = materialized
        .function
        .blocks
        .iter()
        .flat_map(|(_, block)| &block.insts)
        .filter(|inst| matches!(inst.op, InstOp::Drop { .. }))
        .count();
    assert_eq!(drops, 0, "pure-data drop is elided by the plan");
    let source = eval_traced_with_limit(&b.f, &[], 1000);
    let low = eval_traced_with_limit(&materialized.function, &[], 1000);
    assert_eq!(source.result.outcome, low.result.outcome);
    assert_eq!(
        source.trace.len(),
        1,
        "source pure drop is the only trace event"
    );
    assert!(
        low.trace.is_empty(),
        "elided pure drop emits no release event"
    );
}

#[test]
fn materialization_refuses_invalid_plans_with_structured_errors() {
    let layout = ArrayElementLayout::Word;

    // Missing fallback.
    let mut b = B::new("missing_fallback", Type::Int);
    let a = b.param("a", int_facts());
    let zero = b.c_int(b.f.entry, 0);
    let _ = a;
    b.ret(b.f.entry, zero);
    let plan = plan_with_derived(&b.f);
    let mut missing = plan.clone();
    missing.decision_log[0].fallback = None;
    let err = materialize_function(&missing).unwrap_err();
    assert_eq!(err.kind, MaterializeErrorKind::MissingFallback);

    // Dropped finalizer release.
    let mut b = B::new("dropped_release", Type::Int);
    let param = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    b.emit(entry, None, InstOp::Drop { value: param });
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let metadata = FunctionMetadata::new().with_type_obligations(
        Type::Array(Box::new(Type::Int)),
        Obligations::pure_data().with_finalizer(),
    );
    let plan = plan_function(&b.f, &metadata, &CostModel::default()).expect("plans");
    assert_plan_ok(&plan);
    let mut dropped = plan.clone();
    for block in &mut dropped.blocks {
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
    let err = materialize_function(&dropped).unwrap_err();
    assert_eq!(err.kind, MaterializeErrorKind::MissingRelease, "{err}");

    // Dropped `with` release observation.
    let mut b = B::new("dropped_with", Type::Int);
    let entry = b.f.entry;
    let order = b.token();
    b.emit(
        entry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::WithRelease,
            order,
            detail: Some(SmolStr::from("close")),
        }),
    );
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let with_plan = plan_with_derived(&b.f);
    let mut with_dropped = with_plan.clone();
    for block in &mut with_dropped.blocks {
        for op in &mut block.ops {
            if let PlanOp::Observe {
                source_index,
                event,
            } = op.clone()
            {
                *op = PlanOp::Source {
                    source_index,
                    result: None,
                    op: InstOp::Observe(event),
                };
            }
        }
    }
    let err = materialize_function(&with_dropped).unwrap_err();
    assert_eq!(err.kind, MaterializeErrorKind::MissingRelease, "{err}");

    // Missing region reset on a region allocation.
    let mut b = B::new("missing_reset", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, layout.clone());
    let len = b.array_len(entry, arr);
    b.ret(entry, len);
    let plan = plan_with_derived(&b.f);
    assert!(
        plan.blocks
            .iter()
            .flat_map(|block| &block.ops)
            .any(|op| matches!(op, PlanOp::RegionReset { .. }))
    );
    let mut no_reset = plan.clone();
    for block in &mut no_reset.blocks {
        block
            .ops
            .retain(|op| !matches!(op, PlanOp::RegionReset { .. }));
    }
    let err = materialize_function(&no_reset).unwrap_err();
    assert_eq!(err.kind, MaterializeErrorKind::InvalidRegionReset, "{err}");

    // Unsafe fast call convention on a finalizer-obligated direct-call module.
    let mut input = PlanInput::new();
    let obligation = Obligations::pure_data().with_finalizer();
    let metadata =
        FunctionMetadata::new().with_type_obligations(Type::Array(Box::new(Type::Int)), obligation);
    let mut callee = B::new("unsafe_callee", Type::Int);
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
    let callee_index = input.add_function_with_metadata(callee.f, metadata.clone());
    let mut caller = B::new("unsafe_caller", Type::Int);
    let cx = caller.param(
        "x",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function_with_metadata(caller.f, metadata);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, vec![cx]).with_block(entry));
    let mut module = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&module).expect("module plan verifies");
    assert_eq!(
        module.functions[callee_index].params[0].convention,
        Convention::ReferenceCounted
    );
    let bad = ConventionDecision {
        convention: Convention::Borrowed,
        reason: SmolStr::from("unsafe forged borrow"),
        rule: SmolStr::from("forged"),
        cost: 1,
        fallback: Some(FallbackPlan::deopt(FallbackReason::simple(
            FallbackCode::UnknownConstraint,
        ))),
    };
    module.calls[0].arg_conventions[0] = bad.clone();
    module.functions[callee_index].params[0] = bad.clone();
    module.functions[caller_index].params[0] = bad;
    let err = materialize_module(&module).unwrap_err();
    assert_eq!(err.kind, MaterializeErrorKind::UnsafeConvention, "{err}");

    // Unproved fast strategy on a scalar.
    let mut b = B::new("unproved_strategy", Type::Int);
    let a = b.param("a", int_facts());
    let c = b.c_int(b.f.entry, 1);
    let sum = b.bin(b.f.entry, BinaryOp::Add, a, c);
    b.ret(b.f.entry, sum);
    let mut plan = plan_with_derived(&b.f);
    let value_plan = plan.values.iter_mut().find(|v| v.value == a).unwrap();
    value_plan.strategy = StrategyPlan::Selected {
        strategy: MemoryStrategy::Borrowed,
        cost: 0,
        rule: SmolStr::from("forged borrow"),
    };
    let err = materialize_function(&plan).unwrap_err();
    assert!(
        matches!(
            err.kind,
            MaterializeErrorKind::UnsoundProof
                | MaterializeErrorKind::UnsafeConvention
                | MaterializeErrorKind::PlanInvalid
        ),
        "{err:?}"
    );

    // Unknown escape deopt keeps original operations and materialises successfully.
    let mut b = B::new("unknown_escape", Type::Int);
    let a = b.param(
        "a",
        array_facts(Type::Int, Some(Ownership::Shared), layout, Vec::new()),
    );
    let entry = b.f.entry;
    let len = b.array_len(entry, a);
    b.ret(entry, len);
    verify(&b.f).unwrap();
    let metadata = FunctionMetadata::new().with_escape(a, EscapeState::Unknown);
    let plan = plan_function(&b.f, &metadata, &CostModel::default()).expect("plans");
    assert_plan_ok(&plan);
    assert!(matches!(
        plan.value(a).unwrap().strategy,
        StrategyPlan::Deopt { .. }
    ));
    let materialized = materialize_function(&plan).expect("deopt materialises");
    verify_materialized_function(&materialized).expect("deopt low SSA verifies");
    let args = [EvalValue::Array(vec![EvalValue::Int(4)])];
    let source = eval_with_limit(&b.f, &args, 1000);
    let low = eval_with_limit(&materialized.function, &args, 1000);
    assert_eq!(source.outcome, low.outcome);
}

#[test]
fn materialized_direct_call_module_verifies_and_executes_with_call_contract() {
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
    verify_plan(&module).expect("module verifies");
    let materialized = materialize_module(&module).expect("module materializes");
    verify_materialized_module(&materialized).expect("materialized module verifies");
    assert_eq!(materialized.calls.len(), 1);
    assert!(materialized.calls[0].fallback.is_some());
    assert!(
        materialized.functions[caller_index]
            .function
            .blocks
            .iter()
            .flat_map(|(_, block)| &block.insts)
            .any(|inst| matches!(inst.op, InstOp::DirectCall { .. }))
    );
    let functions: Vec<Function> = materialized
        .functions
        .iter()
        .map(|f| f.function.clone())
        .collect();
    let result = eval_module(
        &functions,
        caller_index,
        &[
            EvalValue::Array(vec![
                EvalValue::Int(1),
                EvalValue::Int(2),
                EvalValue::Int(3),
            ]),
            EvalValue::Int(99),
        ],
    );
    assert_eq!(
        result.outcome,
        Outcome::Returned(EvalValue::Int(3)),
        "direct call result replaces the caller result slot in the terminator"
    );
    assert_eq!(result.counts.direct_calls, 1);

    // A call with no block placement is refused.
    let mut missing_block = module.clone();
    missing_block.calls[0].block = None;
    let err = materialize_module(&missing_block).unwrap_err();
    assert_eq!(err.kind, MaterializeErrorKind::UnsupportedCall, "{err}");

    // Mutating the materialised module to drop the call fallback is rejected by module verification.
    let mut bad_fallback = materialized.clone();
    bad_fallback.calls[0].fallback = None;
    assert!(verify_materialized_module(&bad_fallback).is_err());

    let mut bad_fast = materialized.clone();
    bad_fast.calls[0].may_fail = ConstraintState::Known(true);
    bad_fast.calls[0].arg_conventions[0] = Convention::Borrowed;
    assert!(verify_materialized_module(&bad_fast).is_err());
}

#[test]
fn materialized_call_result_used_by_instruction_is_refused() {
    let mut input = PlanInput::new();
    let mut callee = B::new("callee_zero", Type::Int);
    let entry = callee.f.entry;
    let zero = callee.c_int(entry, 0);
    callee.ret(entry, zero);
    let callee_index = input.add_function(callee.f);
    let mut caller = B::new("caller_uses_slot", Type::Int);
    let slot = caller.param("slot", int_facts());
    let entry = caller.f.entry;
    let one = caller.c_int(entry, 1);
    let sum = caller.bin(entry, BinaryOp::Add, slot, one);
    caller.ret(entry, sum);
    let caller_index = input.add_function(caller.f);
    input.add_call(
        CallSiteInput::direct(caller_index, callee_index, Vec::new())
            .with_block(entry)
            .with_result(slot),
    );
    let module = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&module).expect("verifies");
    let err = materialize_module(&module).unwrap_err();
    assert_eq!(err.kind, MaterializeErrorKind::UnsupportedCall, "{err}");
}

#[test]
fn low_ssa_verifier_and_evaluator_check_region_reset_and_alias() {
    let layout = ArrayElementLayout::Word;
    // Build a function using RegionReset of an unknown region and check rejection.
    let mut b = B::new("bad_reset", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    b.emit(
        entry,
        None,
        InstOp::RegionReset {
            region: unsafe_region_id(7),
        },
    );
    b.ret(entry, zero);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidRegionReset)
    );

    // Alias invents a shared ownership claim not held by its source.
    let mut b = B::new("bad_alias", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Owned),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let mut facts = b.f.values[a].facts.clone();
    facts.ownership = Some(Ownership::Shared);
    facts.provenance = Provenance::Instruction;
    let alias = b.alloc("alias", facts);
    b.emit(entry, Some(alias), InstOp::Alias { value: a });
    let zero = b.c_int(entry, 0);
    b.ret(entry, zero);
    let errors = verify(&b.f).unwrap_err();
    assert!(errors.iter().any(|e| e.kind == ErrorKind::InvalidAlias));

    // Region reset frees an object tagged with the region; a later read is an ownership defect.
    let mut f = Function::new("reset_free", Type::Int);
    let region = f.add_region("region_test", RegionKind::Function);
    let entry = f.entry;
    let zero = f.alloc_value("zero", {
        let mut facts = int_facts();
        facts.provenance = Provenance::Instruction;
        facts
    });
    f.blocks[entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    let four = f.alloc_value("four", {
        let mut facts = int_facts();
        facts.provenance = Provenance::Instruction;
        facts
    });
    f.blocks[entry]
        .insts
        .push(Instruction::new(Some(four), InstOp::Const(Const::Int(4))));
    let mut arr_facts = result_facts(
        &InstOp::ArrayRepeat {
            value: zero,
            len: four,
        },
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Int(four),
        }],
    );
    arr_facts.provenance = Provenance::Instruction;
    let arr = f.alloc_value("arr", arr_facts);
    f.blocks[entry].insts.push(Instruction::new(
        Some(arr),
        InstOp::ArrayRepeat {
            value: zero,
            len: four,
        },
    ));
    let mut region_facts = f.values[arr].facts.clone();
    region_facts.repr = Repr::Region;
    region_facts.region = Some(region);
    region_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("test-region"),
        sources: vec![arr],
    };
    let region_arr = f.alloc_value("region_arr", region_facts);
    f.blocks[entry].insts.push(Instruction::new(
        Some(region_arr),
        InstOp::ReprConvert {
            value: arr,
            to: Repr::Region,
            kind: ConversionKind::ToRegion,
        },
    ));
    f.blocks[entry]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    f.blocks[entry].term = Some(Terminator::Return { value: zero });
    verify(&f).expect("region reset in an exit block verifies");
    // The evaluator executes the reset and frees the tagged array object.
    let result = eval_with_limit(&f, &[], 1000);
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(0)));
    assert_eq!(result.counts.region_resets, 1);

    // A reset outside an exit block is rejected.
    let mut misplaced = Function::new("misplaced_reset", Type::Int);
    let region = misplaced.add_region("misplaced_region", RegionKind::Function);
    let entry = misplaced.entry;
    let exit = misplaced.blocks.alloc(Block::new("exit"));
    let zero_facts = {
        let mut facts = int_facts();
        facts.provenance = Provenance::Instruction;
        facts
    };
    let zero = misplaced.alloc_value("zero", zero_facts.clone());
    misplaced.blocks[entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    misplaced.blocks[entry]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    misplaced.blocks[entry].term = Some(Terminator::Br(Branch::new(exit, Vec::new())));
    let exit_zero = misplaced.alloc_value("exit_zero", zero_facts);
    misplaced.blocks[exit].insts.push(Instruction::new(
        Some(exit_zero),
        InstOp::Const(Const::Int(0)),
    ));
    misplaced.blocks[exit]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    misplaced.blocks[exit].term = Some(Terminator::Return { value: exit_zero });
    let error = verify(&misplaced).unwrap_err();
    assert!(
        error
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidRegionReset),
        "{error:?}"
    );
}

fn unsafe_region_id(raw: u32) -> RegionId {
    la_arena::Idx::from_raw(la_arena::RawIdx::from_u32(raw))
}

#[test]
fn materialized_module_rejects_malformed_call_instruction() {
    let mut input = PlanInput::new();
    let mut callee = B::new("id_int", Type::Int);
    let c = callee.param("c", int_facts());
    let entry = callee.f.entry;
    callee.ret(entry, c);
    let callee_index = input.add_function(callee.f);

    let mut caller = B::new("caller_module", Type::Int);
    let x = caller.param("x", int_facts());
    let entry = caller.f.entry;
    caller.ret(entry, x);
    let caller_index = input.add_function(caller.f);
    input.add_call(CallSiteInput::direct(caller_index, callee_index, vec![x]).with_block(entry));

    let module = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&module).expect("verifies");
    let mut materialized = materialize_module(&module).expect("materializes");
    verify_materialized_module(&materialized).expect("verifies");
    // Corrupt the call target name.
    for (_, block) in materialized.functions[caller_index]
        .function
        .blocks
        .iter_mut()
    {
        for inst in &mut block.insts {
            if let InstOp::DirectCall { callee, .. } = &mut inst.op {
                *callee = SmolStr::from("nonexistent");
            }
        }
    }
    assert!(verify_materialized_module(&materialized).is_err());
}

#[test]
fn direct_call_constraints_are_derived_from_callee_terminators_and_events() {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("callee_unsafe", Type::Int);
    let _ca = callee.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let error_facts = base_facts(Type::Error, Repr::Ref);
    let error = callee.param("err", error_facts);
    let entry = callee.f.entry;
    let suspend_order = callee.token();
    callee.emit(
        entry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::Suspend,
            order: suspend_order,
            detail: None,
        }),
    );
    let host_order = callee.token();
    callee.emit(
        entry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::HostCall,
            order: host_order,
            detail: None,
        }),
    );
    let fail_order = callee.token();
    callee.term(
        entry,
        Terminator::Fail {
            error,
            order: fail_order,
        },
    );
    let callee_index = input.add_function(callee.f);

    let mut caller = B::new("caller_unsafe", Type::Int);
    let cx = caller.param(
        "x",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let caller_error_facts = base_facts(Type::Error, Repr::Ref);
    let cerror = caller.param("err", caller_error_facts);
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    let caller_index = input.add_function(caller.f);
    input.add_call(
        CallSiteInput::direct(caller_index, callee_index, vec![cx, cerror]).with_block(entry),
    );
    let input = derive_plan_input_from_functions(
        input.functions.into_iter().map(|f| f.function).collect(),
        input.calls,
    )
    .expect("derived input");
    let proofs = analyze_plan_input(&input).expect("input analysis");
    assert_eq!(proofs[0].constraints.may_fail, ConstraintState::Known(true));
    assert_eq!(
        proofs[0].constraints.may_suspend,
        ConstraintState::Known(true)
    );
    assert!(proofs[0].constraints.host_interaction);
    assert!(!proofs[0].pure);
    assert_eq!(proofs[1].constraints.may_fail, ConstraintState::Known(true));
    assert_eq!(
        proofs[1].constraints.may_suspend,
        ConstraintState::Known(true)
    );
    assert!(proofs[1].constraints.host_interaction);
    let module = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&module).expect("planned module verifies");
    assert_eq!(module.calls[0].may_fail, ConstraintState::Known(true));
    assert_eq!(module.calls[0].may_suspend, ConstraintState::Known(true));
    assert!(module.calls[0].host_interaction);
    assert!(!matches!(
        module.calls[0].specialization,
        CallSpecialization::Borrowed { .. }
            | CallSpecialization::Unique { .. }
            | CallSpecialization::Region { .. }
    ));
    assert!(
        module.functions[callee_index]
            .function_constraints
            .may_fail
            .is_true()
    );
    assert!(
        module.functions[caller_index]
            .function_constraints
            .host_interaction
    );
}

fn clone_param_facts_without_effects(f: &Function, value: ValueId) -> Facts {
    let mut facts = f.values[value].facts.clone();
    facts.effects = None;
    facts.defects = None;
    facts.provenance = Provenance::Parameter;
    facts
}

fn add_region_reset(b: &mut B, block: BlockId, region: RegionId) {
    b.emit(block, None, InstOp::RegionReset { region });
}

#[test]
fn region_share_cow_probe_materializes_with_share_and_rejects_forged_region() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("cow_share_probe", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let len_value = one;
    let arr = b.array_repeat(entry, zero, len_value, Type::Int, layout.clone());
    let arr_sizes = b.f.values[arr].facts.sizes.clone();
    let shared = b.share(entry, arr, layout.clone());
    let _ = shared;
    let len = b.array_len(entry, arr);
    let bounds = b.bin(entry, BinaryOp::Lt, zero, len);
    let after_bounds = b.block("after_bounds");
    let defect = b.block("bounds_defect");
    let defect_order = b.token();
    b.term(
        defect,
        Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order: defect_order,
            message: DefectMessage::Static(SmolStr::from("oob")),
        }),
    );
    b.term(
        entry,
        Terminator::Guard {
            cond: bounds,
            pass: Some(Branch::new(after_bounds, Vec::new())),
            fail: Some(Branch::new(defect, Vec::new())),
        },
    );
    let unique_op = InstOp::OwnershipUnique { value: arr };
    let unique_facts = result_facts(
        &unique_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let unique = b.alloc("unique", unique_facts);
    b.emit(after_bounds, Some(unique), unique_op);
    let unique_block = b.block("unique_arm");
    let copy_block = b.block("copy_arm");
    let join = b.block("join");
    let mut join_param_facts = array_facts(
        Type::Int,
        Some(Ownership::Owned),
        layout.clone(),
        Vec::new(),
    );
    join_param_facts.effects = None;
    join_param_facts.defects = None;
    let _join_param = b.block_param(join, "set_result", join_param_facts);
    b.term(
        after_bounds,
        Terminator::Guard {
            cond: unique,
            pass: Some(Branch::new(unique_block, Vec::new())),
            fail: Some(Branch::new(copy_block, Vec::new())),
        },
    );
    let unique_set_op = InstOp::ArraySetUnique {
        array: arr,
        index: zero,
        value: one,
        bounds_guard: bounds,
        unique_guard: Some(unique),
    };
    let mut unique_set_facts = result_facts(
        &unique_set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        arr_sizes.clone(),
    );
    unique_set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    unique_set_facts.defects = Some(Row::pure());
    let unique_result = b.alloc("set_unique", unique_set_facts);
    b.emit(unique_block, Some(unique_result), unique_set_op);
    b.br(unique_block, join, vec![unique_result]);
    let copy_set_op = InstOp::ArraySetCopy {
        array: arr,
        index: zero,
        value: one,
        bounds_guard: bounds,
    };
    let mut copy_set_facts = result_facts(
        &copy_set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        arr_sizes,
    );
    copy_set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
        EffectAtom::Allocate,
    ]));
    copy_set_facts.defects = Some(Row::pure());
    let copy_result = b.alloc("set_copy", copy_set_facts);
    b.emit(copy_block, Some(copy_result), copy_set_op);
    b.br(copy_block, join, vec![copy_result]);
    let get_op = InstOp::ArrayGet {
        array: shared,
        index: zero,
        guard: bounds,
    };
    let mut get_facts = base_facts(Type::Int, Repr::Scalar(Scalar::I32));
    get_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    get_facts.defects = Some(Row::pure());
    let read = b.alloc("read_shared", get_facts);
    b.emit(join, Some(read), get_op);
    b.ret(join, read);
    verify(&b.f).expect("source COW probe verifies");

    let plan = plan_with_derived(&b.f);
    let arr_plan = plan.value(arr).expect("array plan");
    assert!(!matches!(
        arr_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    ));
    assert!(arr_plan.constraints.ownership_observable);
    let has_rc_share = plan
        .blocks
        .iter()
        .flat_map(|block| &block.ops)
        .any(|op| matches!(op, PlanOp::RcShare { .. }));
    assert!(has_rc_share, "observable Share must not be elided to Alias");
    let materialized = materialize_function(&plan).expect("COW probe plan materializes");
    verify_materialized_function(&materialized).expect("materialized COW probe verifies");
    let has_share = materialized
        .function
        .blocks
        .iter()
        .flat_map(|(_, block)| &block.insts)
        .any(|inst| matches!(inst.op, InstOp::Share { .. }));
    assert!(has_share, "materialized COW probe keeps explicit Share");
    let source = eval_with_limit(&b.f, &[], 10_000);
    let low = eval_with_limit(&materialized.function, &[], 10_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(0)));

    // A forged plan that claims Region while an ownership-count observation exists is rejected.
    let mut forged = plan.clone();
    let region = unsafe_region_id(0);
    if let Some(value_plan) = forged.values.iter_mut().find(|value| value.value == arr) {
        value_plan.strategy = StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(region),
            cost: 0,
            rule: SmolStr::from("forged region"),
        };
        value_plan.planned_facts.region = Some(region);
        value_plan.planned_facts.repr = Repr::Region;
    }
    let errors = verify_plan_function(&forged).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.kind == PlanErrorKind::RegionLifetime && error.message.contains("ownership-count")
        }),
        "{errors:?}"
    );
}

#[test]
fn static_unique_with_share_is_not_proven_unique() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("unique_share_not_free", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let three = b.c_int(entry, 3);
    let arr = b.array_repeat(entry, zero, three, Type::Int, layout.clone());
    let shared = b.share(entry, arr, layout);
    let len_a = b.array_len(entry, arr);
    let len_b = b.array_len(entry, shared);
    let out = b.bin(entry, BinaryOp::Add, len_a, len_b);
    b.ret(entry, out);
    verify(&b.f).expect("source verifies");
    let proof = analyze_function(&b.f).expect("analysis succeeds");
    assert!(proof.values[&arr].static_unique);
    assert_eq!(proof.values[&arr].shares, 1);
    assert!(!proof.values[&arr].proven_unique);
    assert!(!proof.values[&arr].shared_free());
    let plan = plan_with_derived(&b.f);
    assert!(!plan.value(arr).unwrap().constraints.proven_unique);
    assert!(!matches!(
        plan.value(arr).unwrap().strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Unique,
            ..
        }
    ));
}

#[test]
fn direct_call_proofs_join_callee_effects_defects_and_keep_unknown_calls_conservative() {
    // Callee with an observable effect and a defect terminator.
    let mut callee = B::new("callee_effect_defect", Type::Int);
    let entry = callee.f.entry;
    let effect_order = callee.token();
    callee.emit(
        entry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::Effect(EffectAtom::Output),
            order: effect_order,
            detail: None,
        }),
    );
    let defect_order = callee.token();
    callee.term(
        entry,
        Terminator::Defect(Defect {
            kind: DefectKind::AssertFailed,
            order: defect_order,
            message: DefectMessage::Static(SmolStr::from("assert")),
        }),
    );
    verify(&callee.f).expect("callee verifies");

    let mut caller = B::new("caller_effect_defect", Type::Int);
    let entry = caller.f.entry;
    let result = caller.alloc("call_result", int_facts());
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("callee_effect_defect"),
            args: Vec::new(),
        },
    );
    caller.ret(entry, result);
    verify(&caller.f).expect("caller verifies");

    let mut input = PlanInput::new();
    input.add_function(caller.f.clone());
    input.add_function(callee.f.clone());
    let proofs = analyze_plan_input(&input).expect("module analysis succeeds");
    let caller_proof = &proofs[0];
    assert_eq!(caller_proof.constraints.may_fail, ConstraintState::Unknown);
    assert_eq!(
        caller_proof.constraints.may_suspend,
        ConstraintState::Unknown
    );
    assert!(caller_proof.constraints.host_interaction);
    assert!(!caller_proof.pure);
    assert!(
        caller_proof
            .effects
            .as_ref()
            .is_some_and(|row| row.atoms().contains(&RowAtom::Effect(EffectAtom::Output)))
    );
    assert!(caller_proof.defects.as_ref().is_some_and(|row| {
        row.atoms()
            .contains(&RowAtom::Defect(DefectKind::AssertFailed))
    }));
    let metadata = derive_function_metadata(&caller.f);
    assert_eq!(metadata.may_fail, Some(ConstraintState::Unknown));
    assert_eq!(metadata.may_suspend, Some(ConstraintState::Unknown));

    // Unresolved callee keeps effects/defects unknown and fail/suspend unknown.
    let mut unresolved = B::new("caller_unresolved", Type::Int);
    let entry = unresolved.f.entry;
    let result = unresolved.alloc("missing_result", int_facts());
    unresolved.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("missing_callee"),
            args: Vec::new(),
        },
    );
    unresolved.ret(entry, result);
    verify(&unresolved.f).expect("unresolved DirectCall source verifies");
    let proof = analyze_function(&unresolved.f).expect("analysis succeeds");
    assert_eq!(proof.constraints.may_fail, ConstraintState::Unknown);
    assert_eq!(proof.constraints.may_suspend, ConstraintState::Unknown);
    assert!(proof.constraints.host_interaction);
    assert!(proof.effects.is_none());
    assert!(proof.defects.is_none());
    assert!(!proof.pure);
    let metadata = derive_function_metadata(&unresolved.f);
    assert_eq!(metadata.may_fail, Some(ConstraintState::Unknown));
    assert_eq!(metadata.may_suspend, Some(ConstraintState::Unknown));
}

#[test]
fn share_with_rc_source_and_borrowed_result_materializes_with_valid_contract_facts() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("share_rc_borrowed", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let shared = b.share(entry, a, layout);
    let len = b.array_len(entry, shared);
    b.ret(entry, len);
    verify(&b.f).expect("source verifies");
    let metadata = FunctionMetadata::new()
        .with_value_obligations(a, Obligations::pure_data().with_finalizer());
    let plan = plan_function(&b.f, &metadata, &CostModel::default()).expect("plans");
    assert_plan_ok(&plan);
    let a_plan = plan.value(a).unwrap();
    assert!(matches!(a_plan.strategy, StrategyPlan::RcFallback { .. }));
    let shared_plan = plan.value(shared).unwrap();
    assert!(matches!(
        shared_plan.strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Borrowed,
            ..
        }
    ));
    assert!(
        plan.blocks
            .iter()
            .flat_map(|block| &block.ops)
            .any(|op| matches!(op, PlanOp::RcShare { .. }))
    );
    let materialized = materialize_function(&plan).expect("valid verified plan materializes");
    verify_materialized_function(&materialized).expect("materialized function verifies");
    let share_result = materialized
        .function
        .blocks
        .iter()
        .flat_map(|(_, block)| &block.insts)
        .find_map(|inst| {
            if matches!(inst.op, InstOp::Share { .. }) {
                inst.result
            } else {
                None
            }
        })
        .expect("materialized Share instruction");
    assert_eq!(
        materialized.function.values[share_result].facts.ownership,
        Some(Ownership::Shared),
        "Share contract requires a Shared result fact"
    );
    let args = [EvalValue::Array(vec![
        EvalValue::Int(1),
        EvalValue::Int(2),
        EvalValue::Int(3),
    ])];
    let source = eval_with_limit(&b.f, &args, 10_000);
    let low = eval_with_limit(&materialized.function, &args, 10_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(3)));
}

#[test]
fn materialisation_rewrites_uses_and_terminators_to_converted_values() {
    // Scalar Box conversion is consumed directly by the return terminator.
    let mut b = B::new("boxed_return", Type::Int);
    let x = b.param("x", int_facts());
    let entry = b.f.entry;
    b.ret(entry, x);
    verify(&b.f).expect("source verifies");
    let metadata = FunctionMetadata::new()
        .with_value_obligations(x, Obligations::pure_data().with_finalizer());
    let plan = plan_function(&b.f, &metadata, &CostModel::default()).expect("plans");
    assert_plan_ok(&plan);
    let materialized = materialize_function(&plan).expect("materializes");
    verify_materialized_function(&materialized).expect("verifies");
    assert_eq!(materialized.conversions.len(), 1);
    let converted = materialized.conversions[0].converted;
    let returned = match materialized.function.blocks[entry].term.as_ref().unwrap() {
        Terminator::Return { value } => *value,
        other => panic!("expected return terminator, got {other:?}"),
    };
    assert_eq!(
        returned, converted,
        "return terminator must consume the converted value"
    );
    let args = [EvalValue::Int(42)];
    let source = eval_with_limit(&b.f, &args, 1000);
    let low = eval_with_limit(&materialized.function, &args, 1000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(42)));

    // Region conversion is consumed by the ArrayLen instruction.
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_len", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let four = b.c_int(entry, 4);
    let arr = b.array_repeat(entry, zero, four, Type::Int, layout);
    let len = b.array_len(entry, arr);
    b.ret(entry, len);
    verify(&b.f).expect("source verifies");
    let plan = plan_with_derived(&b.f);
    let materialized = materialize_function(&plan).expect("region materializes");
    verify_materialized_function(&materialized).expect("verifies");
    assert_eq!(materialized.conversions.len(), 1);
    let converted = materialized.conversions[0].converted;
    let uses_conversion = materialized.function.blocks.iter().any(|(_, block)| {
        block
            .insts
            .iter()
            .any(|inst| matches!(inst.op, InstOp::ArrayLen { array } if array == converted))
    });
    assert!(
        uses_conversion,
        "ArrayLen must consume the converted Region value"
    );
    let source = eval_with_limit(&b.f, &[], 1000);
    let low = eval_with_limit(&materialized.function, &[], 1000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(4)));
}

#[test]
fn low_ssa_verifier_enforces_region_lifetimes_and_alias_facts() {
    let layout = ArrayElementLayout::Word;
    let zero_facts = || {
        let mut facts = int_facts();
        facts.provenance = Provenance::Instruction;
        facts
    };

    // Missing reset for a function region.
    let mut f = Function::new("missing_reset_probe", Type::Int);
    let region = f.add_region("frame", RegionKind::Function);
    let mut param_facts = array_facts(
        Type::Int,
        Some(Ownership::Unique),
        layout.clone(),
        Vec::new(),
    );
    param_facts.region = Some(region);
    param_facts.effects = None;
    param_facts.defects = None;
    param_facts.provenance = Provenance::Parameter;
    let _param = f.alloc_value("a", param_facts);
    let zero = f.alloc_value("zero", zero_facts());
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    f.blocks[f.entry].term = Some(Terminator::Return { value: zero });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.kind == ErrorKind::InvalidRegionReset
                && error.message.contains("requires exactly one reset")
        }),
        "{errors:?}"
    );

    // Returning a region-tagged value escapes the region scope.
    let mut f = Function::new("returned_region_probe", Type::Array(Box::new(Type::Int)));
    let region = f.add_region("frame", RegionKind::Function);
    let mut param_facts = array_facts(
        Type::Int,
        Some(Ownership::Unique),
        layout.clone(),
        Vec::new(),
    );
    param_facts.region = Some(region);
    param_facts.effects = None;
    param_facts.defects = None;
    param_facts.provenance = Provenance::Parameter;
    let param = f.alloc_value("a", param_facts);
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    f.blocks[f.entry].term = Some(Terminator::Return { value: param });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.kind == ErrorKind::InvalidRegionReset
                && (error.message.contains("escape") || error.message.contains("return"))
        }),
        "{errors:?}"
    );

    // Function-region reset inside a loop is rejected.
    let mut f = Function::new("function_reset_in_loop_probe", Type::Int);
    let region = f.add_region("frame", RegionKind::Function);
    let header = f.blocks.alloc(Block::new("header"));
    let mut param_facts = array_facts(
        Type::Int,
        Some(Ownership::Unique),
        layout.clone(),
        Vec::new(),
    );
    param_facts.region = Some(region);
    param_facts.effects = None;
    param_facts.defects = None;
    param_facts.provenance = Provenance::Parameter;
    let _param = f.alloc_value("a", param_facts);
    f.blocks[f.entry].term = Some(Terminator::Br(Branch::new(header, Vec::new())));
    f.blocks[header]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    f.blocks[header].term = Some(Terminator::Br(Branch::new(header, Vec::new())));
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.kind == ErrorKind::InvalidRegionReset && error.message.contains("natural loop")
        }),
        "{errors:?}"
    );

    // A multiply-owned region value cannot be reset.
    let mut f = Function::new("shared_region_probe", Type::Int);
    let region = f.add_region("frame", RegionKind::Function);
    let mut param_facts = array_facts(
        Type::Int,
        Some(Ownership::Shared),
        layout.clone(),
        Vec::new(),
    );
    param_facts.region = Some(region);
    param_facts.effects = None;
    param_facts.defects = None;
    param_facts.provenance = Provenance::Parameter;
    let _param = f.alloc_value("a", param_facts);
    let zero = f.alloc_value("zero", zero_facts());
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    f.blocks[f.entry].term = Some(Terminator::Return { value: zero });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.kind == ErrorKind::InvalidRegionReset && error.message.contains("uniquely owned")
        }),
        "{errors:?}"
    );

    // Alias cannot invent or change a region or range.
    let mut f = Function::new("alias_region_probe", Type::Int);
    let r1 = f.add_region("r1", RegionKind::Static);
    let r2 = f.add_region("r2", RegionKind::Static);
    let mut param_facts = array_facts(
        Type::Int,
        Some(Ownership::Owned),
        layout.clone(),
        Vec::new(),
    );
    param_facts.region = Some(r1);
    param_facts.effects = None;
    param_facts.defects = None;
    param_facts.provenance = Provenance::Parameter;
    let param = f.alloc_value("a", param_facts.clone());
    f.params.push(param);
    let mut alias_facts = param_facts;
    alias_facts.ownership = Some(Ownership::Borrowed);
    alias_facts.region = Some(r2);
    alias_facts.provenance = Provenance::Instruction;
    let alias = f.alloc_value("alias", alias_facts);
    f.blocks[f.entry].insts.push(Instruction::new(
        Some(alias),
        InstOp::Alias { value: param },
    ));
    let zero = f.alloc_value("zero", zero_facts());
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    f.blocks[f.entry].term = Some(Terminator::Return { value: zero });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidAlias && error.message.contains("region")),
        "{errors:?}"
    );

    let mut f = Function::new("alias_range_probe", Type::Int);
    let mut param_facts = int_facts();
    param_facts.range = Some(IntRange { lo: 0, hi: 10 });
    param_facts.effects = None;
    param_facts.defects = None;
    param_facts.provenance = Provenance::Parameter;
    let param = f.alloc_value("x", param_facts.clone());
    f.params.push(param);
    let mut alias_facts = param_facts;
    alias_facts.range = Some(IntRange { lo: 0, hi: 5 });
    alias_facts.provenance = Provenance::Instruction;
    let alias = f.alloc_value("alias_range", alias_facts);
    f.blocks[f.entry].insts.push(Instruction::new(
        Some(alias),
        InstOp::Alias { value: param },
    ));
    let zero = f.alloc_value("zero", zero_facts());
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    f.blocks[f.entry].term = Some(Terminator::Return { value: zero });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidAlias && error.message.contains("range")),
        "{errors:?}"
    );
}

#[test]
fn alias_ownership_duplication_and_freed_evaluator_probes() {
    let layout = ArrayElementLayout::Word;
    for claimed in [Ownership::Unique, Ownership::Owned, Ownership::Shared] {
        let mut b = B::new("alias_owner_probe", Type::Int);
        let a = b.param(
            "a",
            array_facts(
                Type::Int,
                Some(Ownership::Unique),
                layout.clone(),
                Vec::new(),
            ),
        );
        let entry = b.f.entry;
        let mut alias_facts = b.f.values[a].facts.clone();
        alias_facts.ownership = Some(claimed);
        alias_facts.provenance = Provenance::Instruction;
        let alias = b.alloc("alias", alias_facts);
        b.emit(entry, Some(alias), InstOp::Alias { value: a });
        b.emit(entry, None, InstOp::Drop { value: alias });
        b.emit(entry, None, InstOp::Drop { value: a });
        let zero = b.c_int(entry, 0);
        b.ret(entry, zero);
        let errors = verify(&b.f).unwrap_err();
        assert!(
            errors.iter().any(|error| {
                error.kind == ErrorKind::InvalidAlias && error.message.contains("non-owning")
            }),
            "{errors:?}"
        );
    }

    // Freed ArrayLen is an ownership defect rather than reading the stale length.
    let mut b = B::new("freed_len", Type::Int);
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    b.f.values[arr].facts.region = Some(region);
    add_region_reset(&mut b, entry, region);
    let len = b.array_len(entry, arr);
    b.ret(entry, len);
    let result = eval_with_limit(&b.f, &[], 1000);
    assert!(
        matches!(
            result.outcome,
            Outcome::Defect {
                kind: DefectKind::OwnershipViolation,
                ..
            }
        ),
        "{:?}",
        result.outcome
    );

    // Tagging a freed object with a region is a defect.
    let mut b = B::new("freed_tag", Type::Int);
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let mut region_facts = b.f.values[arr].facts.clone();
    region_facts.repr = Repr::Region;
    region_facts.region = Some(region);
    region_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("tag"),
        sources: vec![arr],
    };
    let tagged = b.alloc("tagged", region_facts.clone());
    let convert_op = InstOp::ReprConvert {
        value: arr,
        to: Repr::Region,
        kind: ConversionKind::ToRegion,
    };
    b.emit(entry, Some(tagged), convert_op.clone());
    add_region_reset(&mut b, entry, region);
    let retag = b.alloc("retagged", region_facts);
    b.emit(entry, Some(retag), convert_op);
    let ret_zero = b.c_int(entry, 0);
    b.ret(entry, ret_zero);
    let result = eval_with_limit(&b.f, &[], 1000);
    assert!(
        matches!(
            result.outcome,
            Outcome::Defect {
                kind: DefectKind::OwnershipViolation,
                ..
            }
        ),
        "{:?}",
        result.outcome
    );

    // Returning a freed region object through export is a defect.
    let mut b = B::new("freed_export", Type::Array(Box::new(Type::Int)));
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout);
    b.f.values[arr].facts.region = Some(region);
    add_region_reset(&mut b, entry, region);
    b.ret(entry, arr);
    let result = eval_with_limit(&b.f, &[], 1000);
    assert!(
        matches!(
            result.outcome,
            Outcome::Defect {
                kind: DefectKind::OwnershipViolation,
                ..
            }
        ),
        "{:?}",
        result.outcome
    );
    let _ = clone_param_facts_without_effects;
}

fn direct_call_plan_fixture() -> PlanModule {
    let layout = ArrayElementLayout::Word;
    let mut input = PlanInput::new();
    let mut callee = B::new("callee_len_neg", Type::Int);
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
    let mut caller = B::new("caller_call_neg", Type::Int);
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
    let module = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&module).expect("module plan verifies");
    module
}

#[test]
fn materialized_module_verifier_rejects_unrecorded_duplicate_and_unsafe_calls() {
    let module = direct_call_plan_fixture();
    let materialized = materialize_module(&module).expect("valid module materializes");
    verify_materialized_module(&materialized).expect("valid materialized module verifies");

    // Duplicate function names are rejected because call resolution is by name.
    let mut duplicate = materialized.clone();
    duplicate.functions[1].function.name = duplicate.functions[0].function.name.clone();
    assert!(verify_materialized_module(&duplicate).is_err());

    // Argument convention count must match argument count.
    let mut wrong_conventions = materialized.clone();
    wrong_conventions.calls[0].arg_conventions.clear();
    assert!(verify_materialized_module(&wrong_conventions).is_err());

    // Borrowed/Region cannot be a result convention.
    let mut borrowed_result = materialized.clone();
    borrowed_result.calls[0].result_convention = Some(Convention::Borrowed);
    assert!(verify_materialized_module(&borrowed_result).is_err());

    // Fast conventions require Known(false) constraints; Unknown is not safe.
    let mut unknown_suspend = materialized.clone();
    unknown_suspend.calls[0].may_suspend = ConstraintState::Unknown;
    unknown_suspend.calls[0].arg_conventions[0] = Convention::Borrowed;
    unknown_suspend.calls[0].specialization = CallSpecialization::Borrowed {
        params: vec![0],
        proof: SmolStr::from("forged borrow"),
    };
    assert!(verify_materialized_module(&unknown_suspend).is_err());

    // A resultless call cannot keep ReferenceCounted/Deopt result semantics.
    let mut bad_resultless = materialized.clone();
    bad_resultless.calls[0].result = None;
    bad_resultless.calls[0].result_convention = Some(Convention::Deopt);
    assert!(verify_materialized_module(&bad_resultless).is_err());

    // Record with no matching DirectCall instruction.
    let mut orphan_record = materialized.clone();
    orphan_record.calls[0].instruction = 999;
    assert!(verify_materialized_module(&orphan_record).is_err());

    // A source DirectCall with no recorded MaterializedCall is refused.
    let mut caller = B::new("ghost_caller", Type::Int);
    let entry = caller.f.entry;
    let result = caller.alloc("ghost_result", int_facts());
    caller.emit(
        entry,
        Some(result),
        InstOp::DirectCall {
            callee: SmolStr::from("ghost_callee"),
            args: Vec::new(),
        },
    );
    caller.ret(entry, result);
    verify(&caller.f).expect("ghost caller source verifies");
    let mut input = PlanInput::new();
    input.add_function(caller.f);
    let plan_module_ghost = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&plan_module_ghost).expect("ghost module plan verifies");
    let err = materialize_module(&plan_module_ghost).unwrap_err();
    assert_eq!(err.kind, MaterializeErrorKind::UnsupportedCall, "{err}");
    let caller_plan = plan_function(
        &plan_module_ghost.functions[0].source,
        &plan_module_ghost.functions[0].function_metadata,
        &CostModel::default(),
    )
    .expect("plans caller");
    let caller_mat = materialize_function(&caller_plan).expect("ghost caller materializes");
    let ghost_module = MaterializedModule {
        functions: vec![caller_mat],
        calls: Vec::new(),
        stats: MaterializationStats::default(),
    };
    assert!(verify_materialized_module(&ghost_module).is_err());
}

#[test]
fn ownership_observation_propagates_across_branch_parameters_and_share_alias() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("obs_branch", Type::Bool);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let branch = b.block("branch_param");
    let mut param_facts = array_facts(
        Type::Int,
        Some(Ownership::Owned),
        layout.clone(),
        Vec::new(),
    );
    param_facts.effects = None;
    param_facts.defects = None;
    let p = b.block_param(branch, "p", param_facts);
    b.br(entry, branch, vec![arr]);
    let shared = b.share(branch, p, layout);
    let shared_len = b.array_len(branch, shared);
    let unique_op = InstOp::OwnershipUnique { value: arr };
    let unique_facts = result_facts(
        &unique_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let unique = b.alloc("unique", unique_facts);
    b.emit(branch, Some(unique), unique_op);
    let nonzero = b.bin(branch, BinaryOp::Gt, shared_len, zero);
    let combined = b.bin(branch, BinaryOp::And, unique, nonzero);
    b.ret(branch, combined);
    verify(&b.f).expect("obs_branch source verifies");

    let proof = analyze_function(&b.f).expect("analysis succeeds");
    assert!(proof.values[&arr].ownership_observable);
    assert!(
        proof.values[&p].ownership_observable,
        "observation on arr must propagate to branch parameter p"
    );
    assert!(
        proof.values[&shared].ownership_observable,
        "observation must propagate through Share alias storage"
    );
    let plan = plan_with_derived(&b.f);
    assert!(plan.value(arr).unwrap().constraints.ownership_observable);
    assert!(plan.value(p).unwrap().constraints.ownership_observable);
    assert!(
        plan.blocks
            .iter()
            .flat_map(|block| &block.ops)
            .any(|op| matches!(op, PlanOp::RcShare { .. })),
        "observable Share must remain RcShare"
    );
    assert!(
        plan.blocks
            .iter()
            .flat_map(|block| &block.ops)
            .all(|op| !matches!(op, PlanOp::Alias { .. })),
        "no Share may be elided to Alias when owner counts are observed"
    );
    let materialized = materialize_function(&plan).expect("obs_branch plan materializes");
    verify_materialized_function(&materialized).expect("materialized obs_branch verifies");
    let source = eval_with_limit(&b.f, &[], 10_000);
    let low = eval_with_limit(&materialized.function, &[], 10_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Bool(false)));
}

#[test]
fn call_site_ownership_observation_and_effect_defect_proofs_join_call_edges() {
    // Ownership observation in a callee propagates back to the caller argument across PlanInput
    // call edges.
    let layout = ArrayElementLayout::Word;
    let mut callee = B::new("callee_observes_param", Type::Bool);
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
    let obs_op = InstOp::OwnershipUnique { value: ca };
    let obs_facts = result_facts(
        &obs_op,
        Type::Bool,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let obs = callee.alloc("obs", obs_facts);
    callee.emit(centry, Some(obs), obs_op);
    callee.ret(centry, obs);
    verify(&callee.f).expect("callee verifies");

    let mut caller = B::new("caller_observes_call", Type::Int);
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    let one = caller.c_int(entry, 1);
    let arr = caller.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let shared = caller.share(entry, arr, layout);
    let shared_len = caller.array_len(entry, shared);
    let out = caller.bin(entry, BinaryOp::Add, shared_len, zero);
    caller.ret(entry, out);
    verify(&caller.f).expect("caller verifies");
    let mut input = PlanInput::new();
    let caller_index = input.add_function(caller.f);
    let callee_index = input.add_function(callee.f);
    let caller_entry = input.functions[caller_index].function.entry;
    input.add_call(
        CallSiteInput::direct(caller_index, callee_index, vec![arr]).with_block(caller_entry),
    );
    let proofs = analyze_plan_input(&input).expect("module analysis");
    assert!(
        proofs[caller_index].values[&arr].ownership_observable,
        "callee OwnershipUnique must taint caller argument"
    );
    let module = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&module).expect("module verifies");
    assert!(
        module.functions[caller_index]
            .value(arr)
            .unwrap()
            .constraints
            .ownership_observable
    );
    assert!(
        module.functions[caller_index]
            .blocks
            .iter()
            .flat_map(|block| &block.ops)
            .any(|op| matches!(op, PlanOp::RcShare { .. })),
        "observed caller share must not be elided to Alias"
    );
    assert!(
        module.functions[caller_index]
            .blocks
            .iter()
            .flat_map(|block| &block.ops)
            .all(|op| !matches!(op, PlanOp::Alias { .. })),
        "observed caller share must not be elided to Alias"
    );
    let materialized = materialize_module(&module).expect("materializes");
    verify_materialized_module(&materialized).expect("materialized module verifies");

    // Effect/defect rows join across explicit PlanInput calls, not only DirectCall instructions.
    let mut effect_callee = B::new("callee_effect_defect_call", Type::Int);
    let entry = effect_callee.f.entry;
    let effect_order = effect_callee.token();
    effect_callee.emit(
        entry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::Effect(EffectAtom::Output),
            order: effect_order,
            detail: None,
        }),
    );
    let defect_order = effect_callee.token();
    effect_callee.term(
        entry,
        Terminator::Defect(Defect {
            kind: DefectKind::AssertFailed,
            order: defect_order,
            message: DefectMessage::Static(SmolStr::from("assert")),
        }),
    );
    verify(&effect_callee.f).expect("effect callee verifies");
    let mut plain_caller = B::new("caller_plain_body", Type::Int);
    let entry = plain_caller.f.entry;
    let zero = plain_caller.c_int(entry, 0);
    plain_caller.ret(entry, zero);
    verify(&plain_caller.f).expect("plain caller verifies");
    let mut input = PlanInput::new();
    let caller_index = input.add_function(plain_caller.f);
    let callee_index = input.add_function(effect_callee.f);
    let block = input.functions[caller_index].function.entry;
    input.add_call(CallSiteInput::direct(caller_index, callee_index, Vec::new()).with_block(block));
    let proofs = analyze_plan_input(&input).expect("module analysis");
    assert!(!proofs[caller_index].pure);
    assert!(
        proofs[caller_index]
            .effects
            .as_ref()
            .is_some_and(|row| row.atoms().contains(&RowAtom::Effect(EffectAtom::Output)))
    );
    assert!(proofs[caller_index].defects.as_ref().is_some_and(|row| {
        row.atoms()
            .contains(&RowAtom::Defect(DefectKind::AssertFailed))
    }));
    assert!(
        proofs[callee_index]
            .effects
            .as_ref()
            .is_some_and(|row| row.atoms().contains(&RowAtom::Effect(EffectAtom::Output)))
    );
}

#[test]
fn low_ssa_region_storage_aliases_and_borrowed_alias_lifetime_are_checked() {
    let layout = ArrayElementLayout::Word;
    let zero_facts = || {
        let mut facts = int_facts();
        facts.provenance = Provenance::Instruction;
        facts
    };

    // Region array stored in a returned record is rejected (store and escape).
    let mut f = Function::new(
        "region_in_record",
        Type::Record(vec![Type::Array(Box::new(Type::Int))]),
    );
    let region = f.add_region("frame", RegionKind::Function);
    let entry = f.entry;
    let zero = f.alloc_value("zero", zero_facts());
    f.blocks[entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    let one = f.alloc_value("one", zero_facts());
    f.blocks[entry]
        .insts
        .push(Instruction::new(Some(one), InstOp::Const(Const::Int(1))));
    let mut arr_facts = result_facts(
        &InstOp::ArrayRepeat {
            value: zero,
            len: one,
        },
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout.clone()),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(1),
        }],
    );
    arr_facts.region = Some(region);
    arr_facts.provenance = Provenance::Instruction;
    let arr = f.alloc_value("arr", arr_facts);
    f.blocks[entry].insts.push(Instruction::new(
        Some(arr),
        InstOp::ArrayRepeat {
            value: zero,
            len: one,
        },
    ));
    let mut rec_facts = base_facts(
        Type::Record(vec![Type::Array(Box::new(Type::Int))]),
        Repr::InlineAggregate,
    );
    rec_facts.provenance = Provenance::Instruction;
    let record = f.alloc_value("record", rec_facts);
    f.blocks[entry].insts.push(Instruction::new(
        Some(record),
        InstOp::RecordNew { fields: vec![arr] },
    ));
    f.blocks[entry]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    f.blocks[entry].term = Some(Terminator::Return { value: record });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidRegionReset),
        "{errors:?}"
    );
    let eval_result = eval_with_limit(&f, &[], 1000);
    assert!(
        matches!(
            eval_result.outcome,
            Outcome::Defect {
                kind: DefectKind::OwnershipViolation,
                ..
            }
        ),
        "{:?}",
        eval_result.outcome
    );

    // Region->Ref conversion cannot hide a returned region value.
    let mut f = Function::new("region_converted_return", Type::Array(Box::new(Type::Int)));
    let region = f.add_region("frame", RegionKind::Function);
    let entry = f.entry;
    let zero = f.alloc_value("zero", zero_facts());
    f.blocks[entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    let one = f.alloc_value("one", zero_facts());
    f.blocks[entry]
        .insts
        .push(Instruction::new(Some(one), InstOp::Const(Const::Int(1))));
    let mut arr_facts = result_facts(
        &InstOp::ArrayRepeat {
            value: zero,
            len: one,
        },
        Type::Array(Box::new(Type::Int)),
        Repr::Region,
        Some(Ownership::Unique),
        Some(layout.clone()),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(1),
        }],
    );
    arr_facts.region = Some(region);
    arr_facts.provenance = Provenance::Instruction;
    let arr = f.alloc_value("arr", arr_facts);
    f.blocks[entry].insts.push(Instruction::new(
        Some(arr),
        InstOp::ArrayRepeat {
            value: zero,
            len: one,
        },
    ));
    let mut ref_facts = f.values[arr].facts.clone();
    ref_facts.repr = Repr::Ref;
    ref_facts.region = None;
    ref_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("convert to ref"),
        sources: vec![arr],
    };
    let converted = f.alloc_value("converted", ref_facts);
    f.blocks[entry].insts.push(Instruction::new(
        Some(converted),
        InstOp::ReprConvert {
            value: arr,
            to: Repr::Ref,
            kind: ConversionKind::ToRef,
        },
    ));
    f.blocks[entry]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    f.blocks[entry].term = Some(Terminator::Return { value: converted });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidRegionReset),
        "{errors:?}"
    );

    // Region->Ref conversion then Share cannot leave a live owner across reset.
    let mut f = Function::new("region_converted_share", Type::Array(Box::new(Type::Int)));
    let region = f.add_region("frame", RegionKind::Function);
    let entry = f.entry;
    let zero = f.alloc_value("zero", zero_facts());
    f.blocks[entry]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    let one = f.alloc_value("one", zero_facts());
    f.blocks[entry]
        .insts
        .push(Instruction::new(Some(one), InstOp::Const(Const::Int(1))));
    let mut arr_facts = result_facts(
        &InstOp::ArrayRepeat {
            value: zero,
            len: one,
        },
        Type::Array(Box::new(Type::Int)),
        Repr::Region,
        Some(Ownership::Unique),
        Some(layout.clone()),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(1),
        }],
    );
    arr_facts.region = Some(region);
    arr_facts.provenance = Provenance::Instruction;
    let arr = f.alloc_value("arr", arr_facts);
    f.blocks[entry].insts.push(Instruction::new(
        Some(arr),
        InstOp::ArrayRepeat {
            value: zero,
            len: one,
        },
    ));
    let mut ref_facts = f.values[arr].facts.clone();
    ref_facts.repr = Repr::Ref;
    ref_facts.region = None;
    ref_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("convert to ref"),
        sources: vec![arr],
    };
    let converted = f.alloc_value("converted", ref_facts.clone());
    f.blocks[entry].insts.push(Instruction::new(
        Some(converted),
        InstOp::ReprConvert {
            value: arr,
            to: Repr::Ref,
            kind: ConversionKind::ToRef,
        },
    ));
    let mut shared_facts = ref_facts;
    shared_facts.ownership = Some(Ownership::Shared);
    shared_facts.provenance = Provenance::Instruction;
    let shared = f.alloc_value("shared", shared_facts);
    f.blocks[entry].insts.push(Instruction::new(
        Some(shared),
        InstOp::Share { value: converted },
    ));
    f.blocks[entry]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    f.blocks[entry].term = Some(Terminator::Return { value: shared });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidRegionReset),
        "{errors:?}"
    );

    // Borrowed Alias becomes invalid after its source is consumed by Drop.
    let mut b = B::new("alias_after_source_drop", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Unique),
            layout.clone(),
            Vec::new(),
        ),
    );
    let entry = b.f.entry;
    let mut alias_facts = b.f.values[a].facts.clone();
    alias_facts.ownership = Some(Ownership::Borrowed);
    alias_facts.provenance = Provenance::Instruction;
    let alias = b.alloc("alias", alias_facts);
    b.emit(entry, Some(alias), InstOp::Alias { value: a });
    b.emit(entry, None, InstOp::Drop { value: a });
    let len = b.array_len(entry, alias);
    b.ret(entry, len);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::UseAfterConsume),
        "{errors:?}"
    );
    let eval_result = eval_with_limit(&b.f, &[EvalValue::Array(vec![EvalValue::Int(1)])], 1000);
    assert!(
        matches!(
            eval_result.outcome,
            Outcome::Defect {
                kind: DefectKind::OwnershipViolation,
                ..
            }
        ),
        "{:?}",
        eval_result.outcome
    );

    // A legitimate region->ref roundtrip conversion used inside its loop verifies.
    let mut f = Function::new("region_roundtrip_in_loop", Type::Int);
    let region = f.add_region("iteration", RegionKind::LoopIteration);
    let entry = f.entry;
    let header = f.blocks.alloc(Block::new("header"));
    let body = f.blocks.alloc(Block::new("body"));
    let exit = f.blocks.alloc(Block::new("exit"));
    let cond_facts = base_facts(Type::Bool, Repr::Scalar(Scalar::I32));
    let flag = f.alloc_value("flag", {
        let mut facts = cond_facts.clone();
        facts.provenance = Provenance::Parameter;
        facts
    });
    f.params.push(flag);
    f.blocks[entry].term = Some(Terminator::Br(Branch::new(header, Vec::new())));
    f.blocks[header]
        .insts
        .push(Instruction::new(None, InstOp::RegionReset { region }));
    f.blocks[header].term = Some(Terminator::CondBr {
        cond: flag,
        then_branch: Branch::new(body, Vec::new()),
        else_branch: Branch::new(exit, Vec::new()),
    });
    let zero = f.alloc_value("zero", zero_facts());
    f.blocks[body]
        .insts
        .push(Instruction::new(Some(zero), InstOp::Const(Const::Int(0))));
    let one = f.alloc_value("one", zero_facts());
    f.blocks[body]
        .insts
        .push(Instruction::new(Some(one), InstOp::Const(Const::Int(1))));
    let mut arr_facts = result_facts(
        &InstOp::ArrayRepeat {
            value: zero,
            len: one,
        },
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Int(one),
        }],
    );
    arr_facts.provenance = Provenance::Instruction;
    let arr = f.alloc_value("arr", arr_facts);
    f.blocks[body].insts.push(Instruction::new(
        Some(arr),
        InstOp::ArrayRepeat {
            value: zero,
            len: one,
        },
    ));
    let mut region_facts = f.values[arr].facts.clone();
    region_facts.repr = Repr::Region;
    region_facts.region = Some(region);
    region_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("region"),
        sources: vec![arr],
    };
    let region_arr = f.alloc_value("region_arr", region_facts);
    f.blocks[body].insts.push(Instruction::new(
        Some(region_arr),
        InstOp::ReprConvert {
            value: arr,
            to: Repr::Region,
            kind: ConversionKind::ToRegion,
        },
    ));
    let mut back_facts = f.values[arr].facts.clone();
    back_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("roundtrip"),
        sources: vec![region_arr],
    };
    let back = f.alloc_value("back", back_facts);
    f.blocks[body].insts.push(Instruction::new(
        Some(back),
        InstOp::ReprConvert {
            value: region_arr,
            to: Repr::Ref,
            kind: ConversionKind::ToRef,
        },
    ));
    let len = f.alloc_value("len", {
        let mut facts = int_facts();
        facts.provenance = Provenance::Instruction;
        facts
    });
    f.blocks[body].insts.push(Instruction::new(
        Some(len),
        InstOp::ArrayLen { array: back },
    ));
    f.blocks[body].term = Some(Terminator::Br(Branch::new(header, Vec::new())));
    let zero_exit = f.alloc_value("zero_exit", zero_facts());
    f.blocks[exit].insts.push(Instruction::new(
        Some(zero_exit),
        InstOp::Const(Const::Int(0)),
    ));
    f.blocks[exit].term = Some(Terminator::Return { value: zero_exit });
    verify(&f).expect("legitimate roundtrip conversion inside loop verifies");
}

#[test]
fn scalar_value_convention_survives_suspending_callee_and_materializes() {
    let mut callee = B::new("suspending_scalar", Type::Int);
    let entry = callee.f.entry;
    let order = callee.token();
    callee.emit(
        entry,
        None,
        InstOp::Observe(Event {
            kind: EventKind::Suspend,
            order,
            detail: None,
        }),
    );
    let zero = callee.c_int(entry, 0);
    callee.ret(entry, zero);
    verify(&callee.f).expect("suspending callee verifies");
    let mut caller = B::new("scalar_value_caller", Type::Int);
    let entry = caller.f.entry;
    let zero = caller.c_int(entry, 0);
    caller.ret(entry, zero);
    verify(&caller.f).expect("caller verifies");
    let mut input = PlanInput::new();
    let caller_index = input.add_function(caller.f);
    let callee_index = input.add_function(callee.f);
    let block = input.functions[caller_index].function.entry;
    input.add_call(CallSiteInput::direct(caller_index, callee_index, Vec::new()).with_block(block));
    let module = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&module).expect("verified plan allows Value on suspending callee");
    assert_eq!(
        module.calls[0]
            .result_convention
            .as_ref()
            .unwrap()
            .convention,
        Convention::Value
    );
    assert_eq!(module.calls[0].may_suspend, ConstraintState::Known(true));
    let materialized = materialize_module(&module).expect("Value call materializes");
    verify_materialized_module(&materialized).expect("materialized module verifies");
    let functions: Vec<Function> = materialized
        .functions
        .iter()
        .map(|f| f.function.clone())
        .collect();
    let result = eval_module(&functions, caller_index, &[]);
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(0)));
    assert_eq!(result.counts.direct_calls, 1);
}

#[test]
fn direct_call_result_slot_with_planned_conversion_materializes() {
    let mut callee = B::new("callee_finalized_result", Type::Int);
    let centry = callee.f.entry;
    let seven = callee.c_int(centry, 7);
    callee.ret(centry, seven);
    verify(&callee.f).expect("callee verifies");
    let callee_metadata = FunctionMetadata::new()
        .with_value_obligations(seven, Obligations::pure_data().with_finalizer());

    let mut caller = B::new("caller_finalized_slot", Type::Int);
    let slot = caller.param("slot", int_facts());
    let entry = caller.f.entry;
    caller.ret(entry, slot);
    verify(&caller.f).expect("caller verifies");
    let caller_metadata = FunctionMetadata::new()
        .with_value_obligations(slot, Obligations::pure_data().with_finalizer());

    let mut input = PlanInput::new();
    let caller_index = input.add_function_with_metadata(caller.f, caller_metadata);
    let callee_index = input.add_function_with_metadata(callee.f, callee_metadata);
    let block = input.functions[caller_index].function.entry;
    input.add_call(
        CallSiteInput::direct(caller_index, callee_index, Vec::new())
            .with_block(block)
            .with_result(slot),
    );
    let module = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&module).expect("plan verifies");
    let slot_plan = module.functions[caller_index].value(slot).unwrap();
    assert!(matches!(
        slot_plan.strategy,
        StrategyPlan::RcFallback { .. }
    ));
    assert_eq!(slot_plan.planned_facts.repr, Repr::Box);
    let materialized = materialize_module(&module).expect("converted result slot materializes");
    verify_materialized_module(&materialized).expect("materialized module verifies");
    assert_eq!(
        materialized.calls[0]
            .result
            .map(
                |value| materialized.functions[caller_index].function.values[value]
                    .facts
                    .repr
            ),
        Some(Repr::Box)
    );
}

#[test]
fn materializer_roundtrip_conversion_inside_loop_verifies() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_loop_mutate", Type::Int);
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let four = b.c_int(entry, 4);
    let header = b.block("header");
    let body = b.block("body");
    let set_block = b.block("set_block");
    let defect = b.block("defect");
    let exit = b.block("exit");
    b.br(entry, header, vec![zero, zero]);
    let mut int_block_facts = int_facts();
    int_block_facts.effects = None;
    int_block_facts.defects = None;
    let i = b.block_param(header, "i", int_block_facts.clone());
    let total = b.block_param(header, "total", int_block_facts.clone());
    let out = b.block_param(exit, "out", int_block_facts);
    let cond = b.bin(header, BinaryOp::Lt, i, n);
    b.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, vec![total]),
        },
    );
    let arr = b.array_repeat(body, i, four, Type::Int, layout.clone());
    let arr_sizes = b.f.values[arr].facts.sizes.clone();
    let len = b.array_len(body, arr);
    let bounds = b.bin(body, BinaryOp::Lt, zero, len);
    let defect_order = b.token();
    b.term(
        defect,
        Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order: defect_order,
            message: DefectMessage::Static(SmolStr::from("oob")),
        }),
    );
    b.term(
        body,
        Terminator::Guard {
            cond: bounds,
            pass: Some(Branch::new(set_block, Vec::new())),
            fail: Some(Branch::new(defect, Vec::new())),
        },
    );
    let set_op = InstOp::ArraySetUnique {
        array: arr,
        index: zero,
        value: i,
        bounds_guard: bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        arr_sizes,
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
    ]));
    set_facts.defects = Some(Row::pure());
    let set_result = b.alloc("set_result", set_facts);
    b.emit(set_block, Some(set_result), set_op);
    let len2 = b.array_len(set_block, set_result);
    let total2 = b.bin(set_block, BinaryOp::Add, total, len2);
    let i2 = b.bin(set_block, BinaryOp::Add, i, one);
    b.br(set_block, header, vec![i2, total2]);
    b.ret(exit, out);
    verify(&b.f).expect("loop mutation source verifies");
    let plan = plan_with_derived(&b.f);
    let arr_plan = plan.value(arr).unwrap();
    assert!(
        matches!(
            arr_plan.strategy,
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Region(_),
                ..
            }
        ),
        "fresh loop array should plan Region: {:?}",
        arr_plan.strategy
    );
    let materialized = materialize_function(&plan).expect("loop mutation materializes");
    verify_materialized_function(&materialized).expect("materialized loop mutation verifies");
    let converted = materialized
        .conversions
        .iter()
        .find(|conversion| conversion.value == arr)
        .expect("array Region conversion")
        .converted;
    let has_back_conversion = materialized.function.blocks.iter().any(|(_, block)| {
        block.insts.iter().any(|inst| {
            matches!(
                inst.op,
                InstOp::ReprConvert { value, to: Repr::Ref, .. } if value == converted
            )
        })
    });
    assert!(
        has_back_conversion,
        "materializer inserts an explicit roundtrip conversion inside the loop"
    );
    let args = [EvalValue::Int(3)];
    let source = eval_with_limit(&b.f, &args, 100_000);
    let low = eval_with_limit(&materialized.function, &args, 100_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(12)));
}

#[test]
fn nested_array_function_region_extraction_materializes_and_verifies() {
    // An array-of-arrays allocation selected as a function region contains an inner array
    // extracted as a Shared owning view and used only for its length.
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("nested_array_function_region", Type::Int);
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
    let shared = b.share(entry, outer, layout.clone());
    let _shared_len = b.array_len(entry, shared);
    let index = b.c_int(entry, 0);
    b.f.values[index].facts.range = Some(IntRange { lo: 0, hi: 0 });
    let op = InstOp::ArrayGetProven {
        array: outer,
        index,
    };
    let mut get_facts = result_facts(
        &op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Shared),
        Some(layout),
        Vec::new(),
    );
    get_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    get_facts.defects = Some(Row::pure());
    let get = b.alloc("get", get_facts);
    b.emit(entry, Some(get), op);
    let inner_len = b.array_len(entry, get);
    b.ret(entry, inner_len);
    verify(&b.f).expect("nested array function-region source verifies");
    let plan = plan_with_derived(&b.f);
    let outer_plan = plan.value(outer).unwrap();
    let StrategyPlan::Selected {
        strategy: MemoryStrategy::Region(region),
        ..
    } = &outer_plan.strategy
    else {
        panic!("outer should plan Region: {:?}", outer_plan.strategy);
    };
    assert_eq!(
        plan.regions[u32::from(region.into_raw()) as usize].kind,
        RegionKind::Function
    );
    let get_plan = plan.value(get).unwrap();
    assert_eq!(get_plan.planned_facts.ownership, Some(Ownership::Borrowed));
    let materialized =
        materialize_function(&plan).expect("nested array function-region plan materializes");
    verify_materialized_function(&materialized)
        .expect("materialized nested array function-region verifies");
    let mut forged = materialized.function.clone();
    forged.values[get].facts.region = Some(*region);
    forged.values[get].facts.ownership = Some(Ownership::Unique);
    let errors = verify(&forged).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidRegionReset),
        "{errors:?}"
    );
    let source = eval_with_limit(&b.f, &[], 10_000);
    let low = eval_with_limit(&materialized.function, &[], 10_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(1)));
    assert_eq!(low.counts.region_resets, 1);
}

#[test]
fn nested_array_loop_region_extraction_materializes_and_verifies() {
    // The same nested extraction shape inside a loop selects a loop-iteration region and
    // reuses the loop-region reset.
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("nested_array_loop_region", Type::Int);
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let header = b.block("header");
    let body = b.block("body");
    let pass = b.block("get_pass");
    let defect = b.block("get_defect");
    let exit = b.block("exit");
    let mut int_block_facts = int_facts();
    int_block_facts.effects = None;
    int_block_facts.defects = None;
    let i = b.block_param(header, "i", int_block_facts.clone());
    let total = b.block_param(header, "total", int_block_facts.clone());
    let out = b.block_param(exit, "out", int_block_facts);
    b.br(entry, header, vec![zero, zero]);
    let cond = b.bin(header, BinaryOp::Lt, i, n);
    b.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, vec![total]),
        },
    );
    let body_zero = b.c_int(body, 0);
    let body_one = b.c_int(body, 1);
    let inner = b.array_repeat(body, body_zero, body_one, Type::Int, layout.clone());
    let outer = b.array_from_list(
        body,
        vec![inner],
        Type::Array(Box::new(Type::Int)),
        layout.clone(),
    );
    let shared = b.share(body, outer, layout.clone());
    let _shared_len = b.array_len(body, shared);
    let outer_len = b.array_len(body, outer);
    let bounds = b.bin(body, BinaryOp::Lt, body_zero, outer_len);
    let defect_order = b.token();
    b.term(
        defect,
        Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order: defect_order,
            message: DefectMessage::Static(SmolStr::from("oob")),
        }),
    );
    b.term(
        body,
        Terminator::Guard {
            cond: bounds,
            pass: Some(Branch::new(pass, Vec::new())),
            fail: Some(Branch::new(defect, Vec::new())),
        },
    );
    let get_op = InstOp::ArrayGet {
        array: outer,
        index: body_zero,
        guard: bounds,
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
    b.emit(pass, Some(get), get_op);
    let inner_len = b.array_len(pass, get);
    let total2 = b.bin(pass, BinaryOp::Add, total, inner_len);
    let one = b.c_int(pass, 1);
    let i2 = b.bin(pass, BinaryOp::Add, i, one);
    b.br(pass, header, vec![i2, total2]);
    let _exit_zero = b.c_int(exit, 0);
    b.ret(exit, out);
    verify(&b.f).expect("nested array loop-region source verifies");
    let plan = plan_with_derived(&b.f);
    let outer_plan = plan.value(outer).unwrap();
    let StrategyPlan::Selected {
        strategy: MemoryStrategy::Region(region),
        ..
    } = &outer_plan.strategy
    else {
        panic!("outer should plan Region: {:?}", outer_plan.strategy);
    };
    let region = *region;
    let region_entry = &plan.regions[u32::from(region.into_raw()) as usize];
    assert_eq!(region_entry.kind, RegionKind::LoopIteration);
    assert_eq!(region_entry.scope_block, Some(header));
    let get_plan = plan.value(get).unwrap();
    assert_eq!(get_plan.planned_facts.ownership, Some(Ownership::Borrowed));
    let materialized =
        materialize_function(&plan).expect("nested array loop-region plan materializes");
    verify_materialized_function(&materialized)
        .expect("materialized nested array loop-region verifies");
    let args = [EvalValue::Int(3)];
    let source = eval_with_limit(&b.f, &args, 100_000);
    let low = eval_with_limit(&materialized.function, &args, 100_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(3)));
    assert!(low.counts.region_resets >= 3);
}

#[test]
fn region_extracted_element_escaping_outer_reset_remains_live() {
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
    let op = InstOp::ArrayGetProven {
        array: outer,
        index,
    };
    let mut get_facts = result_facts(
        &op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Shared),
        Some(layout),
        Vec::new(),
    );
    get_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    get_facts.defects = Some(Row::pure());
    let get = b.alloc("get", get_facts);
    b.emit(entry, Some(get), op);
    add_region_reset(&mut b, entry, region);
    b.ret(entry, get);
    verify(&b.f).expect("extracted element escaping outer region reset verifies");
    let evaluated = eval_with_limit(&b.f, &[], 1000);
    assert_eq!(
        evaluated.outcome,
        Outcome::Returned(EvalValue::Array(vec![EvalValue::Int(0)]))
    );
    assert_eq!(evaluated.counts.region_resets, 1);
}

#[test]
fn non_observable_region_share_materializes_borrowed_alias_and_verifies() {
    // Region + non-observable Share: materialisation emits a non-owning Borrowed Alias that
    // belongs to the region and is allowed by the Low SSA region verifier.
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_share_plan", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let shared = b.share(entry, arr, layout);
    let len_a = b.array_len(entry, arr);
    let len_b = b.array_len(entry, shared);
    let out = b.bin(entry, BinaryOp::Add, len_a, len_b);
    b.ret(entry, out);
    verify(&b.f).expect("region_share source verifies");
    let plan = plan_with_derived(&b.f);
    assert!(matches!(
        plan.value(arr).unwrap().strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    ));
    let materialized = materialize_function(&plan).expect("region_share plan materializes");
    verify_materialized_function(&materialized).expect("materialized region_share verifies");
    let has_alias = materialized
        .function
        .blocks
        .iter()
        .flat_map(|(_, block)| &block.insts)
        .any(|inst| matches!(inst.op, InstOp::Alias { .. }));
    assert!(has_alias, "non-observable Share becomes an explicit Alias");
    let source = eval_with_limit(&b.f, &[], 10_000);
    let low = eval_with_limit(&materialized.function, &[], 10_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(2)));
}

#[test]
fn region_container_storage_is_rejected_by_planner_and_materialization_agrees() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_record_plan", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout);
    let record_ty = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
    let mut record_facts = base_facts(record_ty, Repr::InlineAggregate);
    record_facts.provenance = Provenance::Instruction;
    let record = b.alloc("record", record_facts);
    b.emit(entry, Some(record), InstOp::RecordNew { fields: vec![arr] });
    let out = b.c_int(entry, 0);
    b.ret(entry, out);
    verify(&b.f).expect("region_record source verifies");
    let plan = plan_with_derived(&b.f);
    assert!(!matches!(
        plan.value(arr).unwrap().strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    ));
    assert_plan_ok(&plan);
    let materialized = materialize_function(&plan)
        .expect("planner never returns a region-stored plan that materialisation rejects");
    verify_materialized_function(&materialized).expect("materialized region_record verifies");
    let source = eval_with_limit(&b.f, &[], 1000);
    let low = eval_with_limit(&materialized.function, &[], 1000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(0)));
}

#[test]
fn region_source_array_set_copy_returns_independent_fresh_copy() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_copy_return", Type::Array(Box::new(Type::Int)));
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let shared = b.share(entry, arr, layout.clone());
    let len = b.array_len(entry, shared);
    let bounds = b.bin(entry, BinaryOp::Lt, zero, len);
    let copy_block = b.block("copy_block");
    let defect = b.block("defect");
    let defect_order = b.token();
    b.term(
        defect,
        Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order: defect_order,
            message: DefectMessage::Static(SmolStr::from("oob")),
        }),
    );
    b.term(
        entry,
        Terminator::Guard {
            cond: bounds,
            pass: Some(Branch::new(copy_block, Vec::new())),
            fail: Some(Branch::new(defect, Vec::new())),
        },
    );
    let set_op = InstOp::ArraySetCopy {
        array: arr,
        index: zero,
        value: one,
        bounds_guard: bounds,
    };
    let mut set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        b.f.values[arr].facts.sizes.clone(),
    );
    set_facts.effects = Some(Row::effects([
        EffectAtom::ReadMemory,
        EffectAtom::WriteMemory,
        EffectAtom::Allocate,
    ]));
    set_facts.defects = Some(Row::pure());
    let copied = b.alloc("copied", set_facts);
    b.emit(copy_block, Some(copied), set_op);
    b.ret(copy_block, copied);
    verify(&b.f).expect("region_copy source verifies");
    let plan = plan_with_derived(&b.f);
    assert!(matches!(
        plan.value(arr).unwrap().strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    ));
    assert_plan_ok(&plan);
    let materialized = materialize_function(&plan).expect("region_copy plan materializes");
    verify_materialized_function(&materialized).expect("materialized region_copy verifies");
    let source = eval_with_limit(&b.f, &[], 10_000);
    let low = eval_with_limit(&materialized.function, &[], 10_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(
        low.outcome,
        Outcome::Returned(EvalValue::Array(vec![EvalValue::Int(1)]))
    );
}

#[test]
fn consume_alias_equivalence_is_undirected_and_flows_across_branches() {
    let layout = ArrayElementLayout::Word;

    // Drop conversion result, then use original source.
    let mut b = B::new("consume_convert_then_source", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let mut conv_facts = b.f.values[arr].facts.clone();
    conv_facts.repr = Repr::Box;
    conv_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("box"),
        sources: vec![arr],
    };
    let conv = b.alloc("conv", conv_facts);
    b.emit(
        entry,
        Some(conv),
        InstOp::ReprConvert {
            value: arr,
            to: Repr::Box,
            kind: ConversionKind::Box,
        },
    );
    b.emit(entry, None, InstOp::Drop { value: conv });
    let len = b.array_len(entry, arr);
    b.ret(entry, len);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::UseAfterConsume),
        "{errors:?}"
    );

    // Branch path: drop a conversion alias inside a successor block, then use the branch
    // parameter (which flows from the original source) later.
    let mut b = B::new("consume_branch_alias", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let consume = b.block("consume");
    let mut param_facts = array_facts(
        Type::Int,
        Some(Ownership::Unique),
        layout.clone(),
        Vec::new(),
    );
    param_facts.effects = None;
    param_facts.defects = None;
    let p = b.block_param(consume, "p", param_facts);
    b.br(entry, consume, vec![arr]);
    let mut conv_facts = b.f.values[p].facts.clone();
    conv_facts.repr = Repr::Box;
    conv_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("box"),
        sources: vec![p],
    };
    let conv = b.alloc("conv", conv_facts);
    b.emit(
        consume,
        Some(conv),
        InstOp::ReprConvert {
            value: p,
            to: Repr::Box,
            kind: ConversionKind::Box,
        },
    );
    b.emit(consume, None, InstOp::Drop { value: conv });
    let len = b.array_len(consume, p);
    b.ret(consume, len);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::UseAfterConsume),
        "{errors:?}"
    );
}

#[test]
fn direct_call_result_slot_branch_argument_gets_roundtrip_conversion() {
    let mut callee = B::new("callee_branch_result", Type::Int);
    let centry = callee.f.entry;
    let seven = callee.c_int(centry, 7);
    callee.ret(centry, seven);
    verify(&callee.f).expect("callee verifies");
    let callee_metadata = FunctionMetadata::new()
        .with_value_obligations(seven, Obligations::pure_data().with_finalizer());

    let mut caller = B::new("caller_branch_slot", Type::Int);
    let slot = caller.param("slot", int_facts());
    let entry = caller.f.entry;
    let target = caller.block("target");
    let q = caller.block_param(target, "q", int_facts());
    caller.br(entry, target, vec![slot]);
    caller.ret(target, q);
    verify(&caller.f).expect("caller verifies");
    let caller_metadata = FunctionMetadata::new()
        .with_value_obligations(slot, Obligations::pure_data().with_finalizer());

    let mut input = PlanInput::new();
    let caller_index = input.add_function_with_metadata(caller.f, caller_metadata);
    let callee_index = input.add_function_with_metadata(callee.f, callee_metadata);
    let entry_block = input.functions[caller_index].function.entry;
    input.add_call(
        CallSiteInput::direct(caller_index, callee_index, Vec::new())
            .with_block(entry_block)
            .with_result(slot),
    );
    let module = plan_module(&input, &CostModel::default()).expect("plans");
    verify_plan(&module).expect("plan verifies");
    let materialized = materialize_module(&module).expect("branch slot materializes");
    verify_materialized_module(&materialized).expect("materialized branch slot verifies");
    let has_roundtrip = materialized.functions[caller_index]
        .function
        .blocks
        .iter()
        .flat_map(|(_, block)| &block.insts)
        .any(|inst| {
            matches!(
                inst.op,
                InstOp::ReprConvert {
                    to: Repr::Scalar(Scalar::I32),
                    kind: ConversionKind::Unbox,
                    ..
                }
            )
        });
    assert!(
        has_roundtrip,
        "call result branch argument gets an explicit Box->Scalar roundtrip conversion"
    );
    let functions: Vec<Function> = materialized
        .functions
        .iter()
        .map(|f| f.function.clone())
        .collect();
    let result = eval_module(&functions, caller_index, &[EvalValue::Int(0)]);
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(7)));
    assert_eq!(result.counts.direct_calls, 1);
}

#[test]
fn region_share_drop_uses_rc_fallback_and_materializes_with_balanced_share_drop() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_share_drop", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let shared = b.share(entry, arr, layout);
    b.emit(entry, None, InstOp::Drop { value: shared });
    let len = b.array_len(entry, arr);
    b.ret(entry, len);
    verify(&b.f).expect("region_share_drop source verifies");
    let plan = plan_with_derived(&b.f);
    assert_plan_ok(&plan);
    let arr_plan = plan.value(arr).unwrap();
    assert!(arr_plan.constraints.share_rc_required);
    assert!(
        !matches!(
            arr_plan.strategy,
            StrategyPlan::Selected {
                strategy: MemoryStrategy::Region(_),
                ..
            }
        ),
        "Region must not be selected when the Share use requires RcShare"
    );
    assert!(
        plan.blocks
            .iter()
            .flat_map(|block| &block.ops)
            .any(|op| matches!(op, PlanOp::RcShare { .. })),
        "Share with a dropped result stays explicit RcShare"
    );
    let materialized = materialize_function(&plan).expect("region_share_drop plan materializes");
    verify_materialized_function(&materialized).expect("materialized region_share_drop verifies");
    let source = eval_with_limit(&b.f, &[], 10_000);
    let low = eval_with_limit(&materialized.function, &[], 10_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(1)));
    assert_eq!(low.counts.shares, 1);
    assert_eq!(low.counts.drops, 1);
}

#[test]
fn region_value_flows_through_block_parameter_and_materializes() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_branch_param", Type::Int);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let shared = b.share(entry, arr, layout.clone());
    let _shared_len = b.array_len(entry, shared);
    let target = b.block("target");
    let mut param_facts = array_facts(Type::Int, Some(Ownership::Owned), layout, Vec::new());
    param_facts.effects = None;
    param_facts.defects = None;
    let p = b.block_param(target, "p", param_facts);
    b.br(entry, target, vec![arr]);
    let len = b.array_len(target, p);
    b.ret(target, len);
    verify(&b.f).expect("region_branch_param source verifies");
    let plan = plan_with_derived(&b.f);
    assert!(matches!(
        plan.value(arr).unwrap().strategy,
        StrategyPlan::Selected {
            strategy: MemoryStrategy::Region(_),
            ..
        }
    ));
    assert_plan_ok(&plan);
    let materialized = materialize_function(&plan).expect("region_branch_param materializes");
    verify_materialized_function(&materialized).expect("materialized region_branch_param verifies");
    let source = eval_with_limit(&b.f, &[], 10_000);
    let low = eval_with_limit(&materialized.function, &[], 10_000);
    assert_eq!(source.outcome, low.outcome);
    assert_eq!(low.outcome, Outcome::Returned(EvalValue::Int(1)));
}

#[derive(Clone, Copy, Debug)]
enum ExtractKind {
    ArrayGet,
    ArrayGetProven,
    RecordGet,
    EnumField,
}

impl ExtractKind {
    fn label(self) -> &'static str {
        match self {
            ExtractKind::ArrayGet => "array_get",
            ExtractKind::ArrayGetProven => "array_get_proven",
            ExtractKind::RecordGet => "record_get",
            ExtractKind::EnumField => "enum_field",
        }
    }

    fn is_array_get(self) -> bool {
        matches!(self, ExtractKind::ArrayGet)
    }
}

#[derive(Clone, Copy, Debug)]
enum LoopExtractionMode {
    LocalUse,
    EscapeAfterReset,
    OwningReturn,
}

fn ownership_label(ownership: Option<Ownership>) -> &'static str {
    match ownership {
        Some(Ownership::Owned) => "owned",
        Some(Ownership::Borrowed) => "borrowed",
        Some(Ownership::Unique) => "unique",
        Some(Ownership::Shared) => "shared",
        None => "none",
    }
}

fn extraction_result_facts(op: &InstOp, ownership: Option<Ownership>) -> Facts {
    result_facts(
        op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        ownership,
        Some(ArrayElementLayout::Word),
        Vec::new(),
    )
}

fn emit_scoped_container(
    b: &mut B,
    block: BlockId,
    kind: ExtractKind,
    region: RegionId,
) -> (ValueId, ValueId) {
    let layout = ArrayElementLayout::Word;
    let zero = b.c_int(block, 0);
    let one = b.c_int(block, 1);
    let inner = b.array_repeat(block, zero, one, Type::Int, layout.clone());
    match kind {
        ExtractKind::ArrayGet | ExtractKind::ArrayGetProven => {
            let outer =
                b.array_from_list(block, vec![inner], Type::Array(Box::new(Type::Int)), layout);
            b.f.values[outer].facts.repr = Repr::Region;
            b.f.values[outer].facts.region = Some(region);
            b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
            (outer, zero)
        }
        ExtractKind::RecordGet => {
            let record_ty = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
            let op = InstOp::RecordNew {
                fields: vec![inner],
            };
            let mut facts = base_facts(record_ty, Repr::InlineAggregate);
            facts.ownership = Some(Ownership::Unique);
            facts.region = Some(region);
            let record = b.alloc("record", facts);
            b.emit(block, Some(record), op);
            (record, zero)
        }
        ExtractKind::EnumField => {
            let sum_ty = Type::Sum(vec![vec![Type::Array(Box::new(Type::Int))], vec![]]);
            let op = InstOp::EnumNew {
                variant: 0,
                fields: vec![inner],
            };
            let mut facts = base_facts(sum_ty, Repr::Ref);
            facts.ownership = Some(Ownership::Unique);
            facts.region = Some(region);
            let sum = b.alloc("sum", facts);
            b.emit(block, Some(sum), op);
            (sum, zero)
        }
    }
}

fn extraction_op(
    kind: ExtractKind,
    container: ValueId,
    index: ValueId,
    guard: Option<ValueId>,
) -> InstOp {
    match kind {
        ExtractKind::ArrayGet => InstOp::ArrayGet {
            array: container,
            index,
            guard: guard.expect("ArrayGet requires a guard"),
        },
        ExtractKind::ArrayGetProven => InstOp::ArrayGetProven {
            array: container,
            index,
        },
        ExtractKind::RecordGet => InstOp::RecordGet {
            base: container,
            index: 0,
        },
        ExtractKind::EnumField => InstOp::EnumField {
            value: container,
            variant: 0,
            index: 0,
        },
    }
}

fn emit_loop_extraction_body(
    b: &mut B,
    body: BlockId,
    kind: ExtractKind,
    region: RegionId,
    ownership: Option<Ownership>,
) -> (ValueId, BlockId) {
    let (container, index) = emit_scoped_container(b, body, kind, region);
    if !kind.is_array_get() {
        let op = extraction_op(kind, container, index, None);
        let facts = extraction_result_facts(&op, ownership);
        let extracted = b.alloc("extracted", facts);
        b.emit(body, Some(extracted), op);
        return (extracted, body);
    }
    let outer_len = b.array_len(body, container);
    let bounds = b.bin(body, BinaryOp::Lt, index, outer_len);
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
        body,
        Terminator::Guard {
            cond: bounds,
            pass: Some(Branch::new(pass, Vec::new())),
            fail: Some(Branch::new(defect, Vec::new())),
        },
    );
    let op = extraction_op(kind, container, index, Some(bounds));
    let facts = extraction_result_facts(&op, ownership);
    let extracted = b.alloc("extracted", facts);
    b.emit(pass, Some(extracted), op);
    (extracted, pass)
}

fn function_region_extraction_fixture(
    kind: ExtractKind,
    ownership: Option<Ownership>,
    local_use: bool,
) -> Function {
    let ret_ty = if local_use {
        Type::Int
    } else {
        Type::Array(Box::new(Type::Int))
    };
    let name = format!(
        "function_{}_{}_{}",
        kind.label(),
        ownership_label(ownership),
        if local_use { "local" } else { "escape" }
    );
    let mut b = B::new(&name, ret_ty);
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let (container, index) = emit_scoped_container(&mut b, entry, kind, region);
    if kind.is_array_get() {
        let outer_len = b.array_len(entry, container);
        let bounds = b.bin(entry, BinaryOp::Lt, index, outer_len);
        let pass = b.block("pass");
        let defect = b.block("defect");
        let order = b.token();
        add_region_reset(&mut b, defect, region);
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
        let op = extraction_op(kind, container, index, Some(bounds));
        let facts = extraction_result_facts(&op, ownership);
        let extracted = b.alloc("extracted", facts);
        b.emit(pass, Some(extracted), op);
        let exit = b.block("exit");
        if local_use {
            let len = b.array_len(pass, extracted);
            b.br(pass, exit, Vec::new());
            add_region_reset(&mut b, exit, region);
            b.ret(exit, len);
        } else {
            b.br(pass, exit, Vec::new());
            add_region_reset(&mut b, exit, region);
            b.ret(exit, extracted);
        }
    } else {
        let op = extraction_op(kind, container, index, None);
        let facts = extraction_result_facts(&op, ownership);
        let extracted = b.alloc("extracted", facts);
        b.emit(entry, Some(extracted), op);
        if local_use {
            let len = b.array_len(entry, extracted);
            add_region_reset(&mut b, entry, region);
            b.ret(entry, len);
        } else {
            add_region_reset(&mut b, entry, region);
            b.ret(entry, extracted);
        }
    }
    b.f
}

fn loop_region_extraction_fixture(
    kind: ExtractKind,
    ownership: Option<Ownership>,
    mode: LoopExtractionMode,
) -> Function {
    let ret_ty = if matches!(mode, LoopExtractionMode::OwningReturn) {
        Type::Array(Box::new(Type::Int))
    } else {
        Type::Int
    };
    let mode_label = match mode {
        LoopExtractionMode::LocalUse => "local",
        LoopExtractionMode::EscapeAfterReset => "escape",
        LoopExtractionMode::OwningReturn => "owning_return",
    };
    let name = format!(
        "loop_{}_{}_{}",
        kind.label(),
        ownership_label(ownership),
        mode_label
    );
    let layout = ArrayElementLayout::Word;
    let mut b = B::new(&name, ret_ty);
    let region = b.f.add_region("iteration", RegionKind::LoopIteration);
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    let mut int_block_facts = int_facts();
    int_block_facts.effects = None;
    int_block_facts.defects = None;
    let i = b.block_param(header, "i", int_block_facts.clone());
    let mut total = None;
    let mut carried = None;
    match mode {
        LoopExtractionMode::LocalUse => {
            total = Some(b.block_param(header, "total", int_block_facts.clone()));
            b.br(entry, header, vec![zero, zero]);
        }
        LoopExtractionMode::EscapeAfterReset | LoopExtractionMode::OwningReturn => {
            let mut carried_facts = Facts::new(Type::Array(Box::new(Type::Int)), Repr::Ref);
            carried_facts.provenance = Provenance::Parameter;
            carried = Some(b.block_param(header, "carried", carried_facts));
            let one_entry = b.c_int(entry, 1);
            let dummy = b.array_repeat(entry, zero, one_entry, Type::Int, layout.clone());
            b.br(entry, header, vec![zero, dummy]);
        }
    }
    b.emit(header, None, InstOp::RegionReset { region });
    let cond = b.bin(header, BinaryOp::Lt, i, n);
    b.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, Vec::new()),
        },
    );
    let (extracted, work) = emit_loop_extraction_body(&mut b, body, kind, region, ownership);
    let one = b.c_int(work, 1);
    let i2 = b.bin(work, BinaryOp::Add, i, one);
    match mode {
        LoopExtractionMode::LocalUse => {
            let total = total.expect("local loop total parameter");
            let len = b.array_len(work, extracted);
            let total2 = b.bin(work, BinaryOp::Add, total, len);
            b.br(work, header, vec![i2, total2]);
            b.ret(exit, total);
        }
        LoopExtractionMode::EscapeAfterReset => {
            let carried = carried.expect("carried parameter");
            b.br(work, header, vec![i2, extracted]);
            let len = b.array_len(exit, carried);
            b.ret(exit, len);
        }
        LoopExtractionMode::OwningReturn => {
            let carried = carried.expect("carried parameter");
            b.br(work, header, vec![i2, extracted]);
            b.ret(exit, carried);
        }
    }
    b.f
}

#[test]
fn non_owning_extraction_views_from_function_region_containers_are_rejected() {
    for kind in [
        ExtractKind::ArrayGet,
        ExtractKind::ArrayGetProven,
        ExtractKind::RecordGet,
        ExtractKind::EnumField,
    ] {
        for ownership in [Some(Ownership::Borrowed), None] {
            let f = function_region_extraction_fixture(kind, ownership, true);
            let errors = verify(&f).unwrap_err();
            assert!(
                errors.iter().any(|error| {
                    error.kind == ErrorKind::InvalidRegionReset
                        && error.message.contains("non-owning heap extraction result")
                }),
                "{kind:?} {ownership:?}: {errors:?}"
            );
        }
    }
}

#[test]
fn non_owning_extraction_views_escaping_function_region_reset_are_rejected() {
    for kind in [
        ExtractKind::ArrayGet,
        ExtractKind::ArrayGetProven,
        ExtractKind::RecordGet,
        ExtractKind::EnumField,
    ] {
        for ownership in [Some(Ownership::Borrowed), None] {
            let f = function_region_extraction_fixture(kind, ownership, false);
            let errors = verify(&f).unwrap_err();
            assert!(
                errors.iter().any(|error| {
                    error.kind == ErrorKind::InvalidRegionReset
                        && error.message.contains("non-owning heap extraction result")
                }),
                "{kind:?} {ownership:?}: {errors:?}"
            );
        }
    }
}

#[test]
fn non_owning_extraction_views_from_loop_region_containers_are_rejected() {
    for kind in [
        ExtractKind::ArrayGet,
        ExtractKind::ArrayGetProven,
        ExtractKind::RecordGet,
        ExtractKind::EnumField,
    ] {
        for ownership in [Some(Ownership::Borrowed), None] {
            let f = loop_region_extraction_fixture(kind, ownership, LoopExtractionMode::LocalUse);
            let errors = verify(&f).unwrap_err();
            assert!(
                errors.iter().any(|error| {
                    error.kind == ErrorKind::InvalidRegionReset
                        && error.message.contains("non-owning heap extraction result")
                }),
                "{kind:?} {ownership:?}: {errors:?}"
            );
        }
    }
}

#[test]
fn non_owning_extraction_views_used_after_loop_region_reset_are_rejected() {
    for kind in [
        ExtractKind::ArrayGet,
        ExtractKind::ArrayGetProven,
        ExtractKind::RecordGet,
        ExtractKind::EnumField,
    ] {
        for ownership in [Some(Ownership::Borrowed), None] {
            let f = loop_region_extraction_fixture(
                kind,
                ownership,
                LoopExtractionMode::EscapeAfterReset,
            );
            let errors = verify(&f).unwrap_err();
            assert!(
                errors.iter().any(|error| {
                    error.kind == ErrorKind::InvalidRegionReset
                        && error.message.contains("non-owning heap extraction result")
                }),
                "{kind:?} {ownership:?}: {errors:?}"
            );
        }
    }
}

#[test]
fn owning_extraction_views_survive_scoped_region_reset() {
    for kind in [
        ExtractKind::ArrayGet,
        ExtractKind::ArrayGetProven,
        ExtractKind::RecordGet,
        ExtractKind::EnumField,
    ] {
        for ownership in [Ownership::Shared, Ownership::Owned, Ownership::Unique] {
            let function = function_region_extraction_fixture(kind, Some(ownership), false);
            verify(&function).unwrap_or_else(|errors| {
                panic!(
                    "{kind:?} {ownership:?} owning function extraction should verify: {errors:?}"
                )
            });
            let evaluated = eval_with_limit(&function, &[], 10_000);
            assert_eq!(
                evaluated.outcome,
                Outcome::Returned(EvalValue::Array(vec![EvalValue::Int(0)])),
                "{kind:?} {ownership:?} owning function extraction should remain live"
            );
            assert_eq!(evaluated.counts.region_resets, 1);

            let loop_function = loop_region_extraction_fixture(
                kind,
                Some(ownership),
                LoopExtractionMode::OwningReturn,
            );
            verify(&loop_function).unwrap_or_else(|errors| {
                panic!("{kind:?} {ownership:?} owning loop extraction should verify: {errors:?}")
            });
            let evaluated = eval_with_limit(&loop_function, &[EvalValue::Int(1)], 100_000);
            assert_eq!(
                evaluated.outcome,
                Outcome::Returned(EvalValue::Array(vec![EvalValue::Int(0)])),
                "{kind:?} {ownership:?} owning loop extraction should remain live"
            );
            assert!(evaluated.counts.region_resets >= 2);
        }
    }
}

#[test]
fn non_region_container_extraction_without_ownership_remains_valid() {
    let mut b = B::new(
        "non_region_none_extraction",
        Type::Array(Box::new(Type::Int)),
    );
    let record_ty = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
    let record = b.param("record", base_facts(record_ty, Repr::InlineAggregate));
    let entry = b.f.entry;
    let op = InstOp::RecordGet {
        base: record,
        index: 0,
    };
    let facts = extraction_result_facts(&op, None);
    let extracted = b.alloc("extracted", facts);
    b.emit(entry, Some(extracted), op);
    b.ret(entry, extracted);
    verify(&b.f).expect("non-region extraction without ownership verifies");
    let evaluated = eval_with_limit(
        &b.f,
        &[EvalValue::Record(vec![EvalValue::Array(vec![
            EvalValue::Int(7),
        ])])],
        1000,
    );
    assert_eq!(
        evaluated.outcome,
        Outcome::Returned(EvalValue::Array(vec![EvalValue::Int(7)]))
    );
}

#[derive(Clone, Copy, Debug)]
enum NonRegionExtractionMode {
    LocalUse,
    ConsumedUse,
    ConsumedReturn,
}

fn non_region_extraction_fixture(
    kind: ExtractKind,
    ownership: Option<Ownership>,
    mode: NonRegionExtractionMode,
) -> Function {
    let ret_ty = if matches!(mode, NonRegionExtractionMode::ConsumedReturn) {
        Type::Array(Box::new(Type::Int))
    } else {
        Type::Int
    };
    let mode_label = match mode {
        NonRegionExtractionMode::LocalUse => "local",
        NonRegionExtractionMode::ConsumedUse => "use_after_drop",
        NonRegionExtractionMode::ConsumedReturn => "return_after_drop",
    };
    let name = format!(
        "non_region_{}_{}_{}",
        kind.label(),
        ownership_label(ownership),
        mode_label
    );
    let layout = ArrayElementLayout::Word;
    let mut b = B::new(&name, ret_ty);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let inner = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let (container, index, work, guard) = match kind {
        ExtractKind::ArrayGet | ExtractKind::ArrayGetProven => {
            let outer = b.array_from_list(
                entry,
                vec![inner],
                Type::Array(Box::new(Type::Int)),
                layout.clone(),
            );
            b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
            if kind.is_array_get() {
                let outer_len = b.array_len(entry, outer);
                let bounds = b.bin(entry, BinaryOp::Lt, zero, outer_len);
                let pass = b.block("pass");
                let fail = b.block("fail");
                let order = b.token();
                b.term(
                    fail,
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
                        fail: Some(Branch::new(fail, Vec::new())),
                    },
                );
                (outer, zero, pass, Some(bounds))
            } else {
                (outer, zero, entry, None)
            }
        }
        ExtractKind::RecordGet => {
            let record_ty = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
            let mut facts = base_facts(record_ty, Repr::InlineAggregate);
            facts.ownership = Some(Ownership::Unique);
            let record = b.alloc("record", facts);
            b.emit(
                entry,
                Some(record),
                InstOp::RecordNew {
                    fields: vec![inner],
                },
            );
            (record, zero, entry, None)
        }
        ExtractKind::EnumField => {
            let sum_ty = Type::Sum(vec![vec![Type::Array(Box::new(Type::Int))], vec![]]);
            let mut facts = base_facts(sum_ty, Repr::Ref);
            facts.ownership = Some(Ownership::Unique);
            let sum = b.alloc("sum", facts);
            b.emit(
                entry,
                Some(sum),
                InstOp::EnumNew {
                    variant: 0,
                    fields: vec![inner],
                },
            );
            (sum, zero, entry, None)
        }
    };
    let op = extraction_op(kind, container, index, guard);
    let view = b.alloc("view", extraction_result_facts(&op, ownership));
    b.emit(work, Some(view), op);
    match mode {
        NonRegionExtractionMode::LocalUse => {
            let len = b.array_len(work, view);
            if !matches!(kind, ExtractKind::EnumField) {
                b.emit(work, None, InstOp::Drop { value: container });
            }
            b.ret(work, len);
        }
        NonRegionExtractionMode::ConsumedUse => {
            b.emit(work, None, InstOp::Drop { value: container });
            let len = b.array_len(work, view);
            b.ret(work, len);
        }
        NonRegionExtractionMode::ConsumedReturn => {
            b.emit(work, None, InstOp::Drop { value: container });
            b.ret(work, view);
        }
    }
    b.f
}

#[test]
fn non_region_non_owning_extraction_is_invalidated_by_container_consume() {
    for kind in [
        ExtractKind::ArrayGet,
        ExtractKind::ArrayGetProven,
        ExtractKind::RecordGet,
        ExtractKind::EnumField,
    ] {
        for ownership in [Some(Ownership::Borrowed), None] {
            let valid =
                non_region_extraction_fixture(kind, ownership, NonRegionExtractionMode::LocalUse);
            verify(&valid).unwrap_or_else(|errors| {
                panic!("{kind:?} {ownership:?} local non-region view should verify: {errors:?}")
            });
            let evaluated = eval_with_limit(&valid, &[], 10_000);
            assert_eq!(
                evaluated.outcome,
                Outcome::Returned(EvalValue::Int(1)),
                "{kind:?} {ownership:?}"
            );

            if matches!(kind, ExtractKind::EnumField) {
                continue;
            }
            for mode in [
                NonRegionExtractionMode::ConsumedUse,
                NonRegionExtractionMode::ConsumedReturn,
            ] {
                let invalid = non_region_extraction_fixture(kind, ownership, mode);
                let errors = verify(&invalid).unwrap_err();
                assert!(
                    errors
                        .iter()
                        .any(|error| error.kind == ErrorKind::UseAfterConsume),
                    "{kind:?} {ownership:?} {mode:?}: {errors:?}"
                );
            }
        }
    }
}

#[test]
fn non_region_non_owning_view_is_invalidated_by_array_set_unique() {
    let layout = ArrayElementLayout::Word;
    for ownership in [Some(Ownership::Borrowed), None] {
        for use_after_set in [false, true] {
            let name = format!(
                "non_region_set_{}_{}",
                ownership_label(ownership),
                if use_after_set { "invalid" } else { "local" }
            );
            let mut b = B::new(&name, Type::Int);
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
            b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
            let get_op = InstOp::ArrayGetProven {
                array: outer,
                index: zero,
            };
            let view = b.alloc("view", extraction_result_facts(&get_op, ownership));
            b.emit(entry, Some(view), get_op);
            let outer_len = b.array_len(entry, outer);
            let bounds = b.bin(entry, BinaryOp::Lt, zero, outer_len);
            let pass = b.block("pass");
            let fail = b.block("fail");
            let order = b.token();
            b.term(
                fail,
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
                    fail: Some(Branch::new(fail, Vec::new())),
                },
            );
            let replacement = b.array_repeat(pass, zero, one, Type::Int, layout.clone());
            let set_op = InstOp::ArraySetUnique {
                array: outer,
                index: zero,
                value: replacement,
                bounds_guard: bounds,
                unique_guard: None,
            };
            let set_facts = result_facts(
                &set_op,
                Type::Array(Box::new(Type::Array(Box::new(Type::Int)))),
                Repr::Ref,
                Some(Ownership::Unique),
                Some(layout.clone()),
                b.f.values[outer].facts.sizes.clone(),
            );
            let set_result = b.alloc("set", set_facts);
            if use_after_set {
                b.emit(pass, Some(set_result), set_op);
                let len = b.array_len(pass, view);
                b.ret(pass, len);
                let errors = verify(&b.f).unwrap_err();
                assert!(
                    errors
                        .iter()
                        .any(|error| error.kind == ErrorKind::UseAfterConsume),
                    "{ownership:?}: {errors:?}"
                );
            } else {
                let before = b.array_len(pass, view);
                b.emit(pass, Some(set_result), set_op);
                b.ret(pass, before);
                verify(&b.f).expect("view used before ArraySetUnique verifies");
                let evaluated = eval_with_limit(&b.f, &[], 10_000);
                assert_eq!(evaluated.outcome, Outcome::Returned(EvalValue::Int(1)));
            }
        }
    }
}

#[test]
fn non_region_non_owning_view_consume_flows_through_alias_and_branch_param() {
    let layout = ArrayElementLayout::Word;
    for ownership in [Some(Ownership::Borrowed), None] {
        for return_alias_after_drop in [false, true] {
            let ret_ty = if return_alias_after_drop {
                Type::Array(Box::new(Type::Int))
            } else {
                Type::Int
            };
            let name = format!(
                "non_region_alias_{}_{}",
                ownership_label(ownership),
                if return_alias_after_drop {
                    "escape"
                } else {
                    "local"
                }
            );
            let mut b = B::new(&name, ret_ty);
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
            b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
            let op = InstOp::ArrayGetProven {
                array: outer,
                index: zero,
            };
            let view = b.alloc("view", extraction_result_facts(&op, ownership));
            b.emit(entry, Some(view), op);
            let mut alias_facts = b.f.values[view].facts.clone();
            alias_facts.ownership = Some(Ownership::Borrowed);
            alias_facts.effects = Some(Row::pure());
            alias_facts.defects = Some(Row::pure());
            alias_facts.provenance = Provenance::Derived {
                rule: SmolStr::from("alias borrowed view"),
                sources: vec![view],
            };
            let alias = b.alloc("alias", alias_facts);
            b.emit(entry, Some(alias), InstOp::Alias { value: view });
            if return_alias_after_drop {
                b.emit(entry, None, InstOp::Drop { value: outer });
                b.ret(entry, alias);
                let errors = verify(&b.f).unwrap_err();
                assert!(
                    errors
                        .iter()
                        .any(|error| error.kind == ErrorKind::UseAfterConsume),
                    "{ownership:?}: {errors:?}"
                );
            } else {
                let len = b.array_len(entry, alias);
                b.emit(entry, None, InstOp::Drop { value: outer });
                b.ret(entry, len);
                verify(&b.f).expect("alias view used before container drop verifies");
                let evaluated = eval_with_limit(&b.f, &[], 10_000);
                assert_eq!(evaluated.outcome, Outcome::Returned(EvalValue::Int(1)));
            }
        }
    }

    for ownership in [Some(Ownership::Borrowed), None] {
        for use_after_drop in [false, true] {
            let name = format!(
                "non_region_branch_{}_{}",
                ownership_label(ownership),
                if use_after_drop { "invalid" } else { "local" }
            );
            let mut b = B::new(&name, Type::Int);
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
            b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
            let op = InstOp::ArrayGetProven {
                array: outer,
                index: zero,
            };
            let view = b.alloc("view", extraction_result_facts(&op, ownership));
            b.emit(entry, Some(view), op);
            let target = b.block("target");
            let mut param_facts = b.f.values[view].facts.clone();
            param_facts.provenance = Provenance::Parameter;
            let param = b.block_param(target, "param", param_facts);
            b.br(entry, target, vec![view]);
            if use_after_drop {
                b.emit(target, None, InstOp::Drop { value: outer });
                let len = b.array_len(target, param);
                b.ret(target, len);
                let errors = verify(&b.f).unwrap_err();
                assert!(
                    errors
                        .iter()
                        .any(|error| error.kind == ErrorKind::UseAfterConsume),
                    "{ownership:?}: {errors:?}"
                );
            } else {
                let len = b.array_len(target, param);
                b.emit(target, None, InstOp::Drop { value: outer });
                b.ret(target, len);
                verify(&b.f).expect("branch-forwarded view used before container drop verifies");
                let evaluated = eval_with_limit(&b.f, &[], 10_000);
                assert_eq!(evaluated.outcome, Outcome::Returned(EvalValue::Int(1)));
            }
        }
    }
}

#[test]
fn non_owning_extraction_view_storage_and_alias_from_region_are_rejected() {
    // Storing a borrowed extraction view from a scoped-region container is rejected.
    let mut b = B::new(
        "borrowed_view_stored",
        Type::Record(vec![Type::Array(Box::new(Type::Int))]),
    );
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let (container, index) =
        emit_scoped_container(&mut b, entry, ExtractKind::ArrayGetProven, region);
    let op = extraction_op(ExtractKind::ArrayGetProven, container, index, None);
    let get_facts = extraction_result_facts(&op, Some(Ownership::Borrowed));
    let get = b.alloc("get", get_facts);
    b.emit(entry, Some(get), op);
    let record_ty = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
    let mut record_facts = base_facts(record_ty, Repr::InlineAggregate);
    record_facts.ownership = Some(Ownership::Unique);
    let record = b.alloc("record", record_facts);
    b.emit(entry, Some(record), InstOp::RecordNew { fields: vec![get] });
    add_region_reset(&mut b, entry, region);
    b.ret(entry, record);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.kind == ErrorKind::InvalidRegionReset
                && error.message.contains("non-owning heap extraction result")
        }),
        "{errors:?}"
    );

    // A borrowed extraction view passed through Alias keeps the container's region rejection.
    let mut b = B::new("borrowed_view_alias", Type::Array(Box::new(Type::Int)));
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let (container, index) =
        emit_scoped_container(&mut b, entry, ExtractKind::ArrayGetProven, region);
    let op = extraction_op(ExtractKind::ArrayGetProven, container, index, None);
    let get_facts = extraction_result_facts(&op, Some(Ownership::Borrowed));
    let get = b.alloc("get", get_facts);
    b.emit(entry, Some(get), op);
    let mut alias_facts = b.f.values[get].facts.clone();
    alias_facts.ownership = Some(Ownership::Borrowed);
    alias_facts.effects = Some(Row::pure());
    alias_facts.defects = Some(Row::pure());
    alias_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("alias borrowed extraction"),
        sources: vec![get],
    };
    let alias = b.alloc("alias", alias_facts);
    b.emit(entry, Some(alias), InstOp::Alias { value: get });
    add_region_reset(&mut b, entry, region);
    b.ret(entry, alias);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.kind == ErrorKind::InvalidRegionReset
                && error.message.contains("non-owning heap extraction result")
        }),
        "{errors:?}"
    );
    assert!(
        !errors
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidAlias),
        "alias fixture must isolate the region rule: {errors:?}"
    );
}

fn emit_mixed_extractions(
    b: &mut B,
    block: BlockId,
    kind: ExtractKind,
    non_owning: Option<Ownership>,
    region: RegionId,
) -> (ValueId, ValueId, BlockId, Option<BlockId>) {
    let layout = ArrayElementLayout::Word;
    let zero = b.c_int(block, 0);
    let one = b.c_int(block, 1);
    let inner = b.array_repeat(block, zero, one, Type::Int, layout.clone());
    let (container, index, work, guard, fail) = match kind {
        ExtractKind::ArrayGet | ExtractKind::ArrayGetProven => {
            let outer = b.array_from_list(
                block,
                vec![inner],
                Type::Array(Box::new(Type::Int)),
                layout.clone(),
            );
            b.f.values[outer].facts.repr = Repr::Region;
            b.f.values[outer].facts.region = Some(region);
            b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
            if kind.is_array_get() {
                let outer_len = b.array_len(block, outer);
                let bounds = b.bin(block, BinaryOp::Lt, zero, outer_len);
                let pass = b.block("pass");
                let fail = b.block("fail");
                let order = b.token();
                b.term(
                    fail,
                    Terminator::Defect(Defect {
                        kind: DefectKind::IndexOutOfBounds,
                        order,
                        message: DefectMessage::Static(SmolStr::from("oob")),
                    }),
                );
                b.term(
                    block,
                    Terminator::Guard {
                        cond: bounds,
                        pass: Some(Branch::new(pass, Vec::new())),
                        fail: Some(Branch::new(fail, Vec::new())),
                    },
                );
                (outer, zero, pass, Some(bounds), Some(fail))
            } else {
                (outer, zero, block, None, None)
            }
        }
        ExtractKind::RecordGet => {
            let record_ty = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
            let mut facts = base_facts(record_ty, Repr::InlineAggregate);
            facts.ownership = Some(Ownership::Unique);
            facts.region = Some(region);
            let record = b.alloc("record", facts);
            b.emit(
                block,
                Some(record),
                InstOp::RecordNew {
                    fields: vec![inner],
                },
            );
            (record, zero, block, None, None)
        }
        ExtractKind::EnumField => {
            let sum_ty = Type::Sum(vec![vec![Type::Array(Box::new(Type::Int))], vec![]]);
            let mut facts = base_facts(sum_ty, Repr::Ref);
            facts.ownership = Some(Ownership::Unique);
            facts.region = Some(region);
            let sum = b.alloc("sum", facts);
            b.emit(
                block,
                Some(sum),
                InstOp::EnumNew {
                    variant: 0,
                    fields: vec![inner],
                },
            );
            (sum, zero, block, None, None)
        }
    };
    let op_x = extraction_op(kind, container, index, guard);
    let x = b.alloc("x", extraction_result_facts(&op_x, Some(Ownership::Shared)));
    b.emit(work, Some(x), op_x);
    let op_y = extraction_op(kind, container, index, guard);
    let y = b.alloc("y", extraction_result_facts(&op_y, non_owning));
    b.emit(work, Some(y), op_y);
    (x, y, work, fail)
}

fn mixed_region_extraction_fixture(
    kind: ExtractKind,
    non_owning: Option<Ownership>,
    loop_region: bool,
) -> Function {
    let name = format!(
        "mixed_{}_{}_{}",
        kind.label(),
        ownership_label(non_owning),
        if loop_region { "loop" } else { "frame" }
    );
    if loop_region {
        let layout = ArrayElementLayout::Word;
        let mut b = B::new(&name, Type::Array(Box::new(Type::Int)));
        let region = b.f.add_region("iteration", RegionKind::LoopIteration);
        let n = b.param("n", int_facts());
        let entry = b.f.entry;
        let zero = b.c_int(entry, 0);
        let one = b.c_int(entry, 1);
        let header = b.block("header");
        let body = b.block("body");
        let exit = b.block("exit");
        let mut int_block_facts = int_facts();
        int_block_facts.effects = None;
        int_block_facts.defects = None;
        let i = b.block_param(header, "i", int_block_facts);
        let mut carried_facts = Facts::new(Type::Array(Box::new(Type::Int)), Repr::Ref);
        carried_facts.provenance = Provenance::Parameter;
        let carried = b.block_param(header, "carried", carried_facts);
        let dummy = b.array_repeat(entry, zero, one, Type::Int, layout);
        b.br(entry, header, vec![zero, dummy]);
        b.emit(header, None, InstOp::RegionReset { region });
        let cond = b.bin(header, BinaryOp::Lt, i, n);
        b.term(
            header,
            Terminator::CondBr {
                cond,
                then_branch: Branch::new(body, Vec::new()),
                else_branch: Branch::new(exit, Vec::new()),
            },
        );
        let (x, y, work, _fail) = emit_mixed_extractions(&mut b, body, kind, non_owning, region);
        let _len = b.array_len(work, y);
        let one2 = b.c_int(work, 1);
        let i2 = b.bin(work, BinaryOp::Add, i, one2);
        b.br(work, header, vec![i2, x]);
        b.ret(exit, carried);
        b.f
    } else {
        let mut b = B::new(&name, Type::Array(Box::new(Type::Int)));
        let region = b.f.add_region("frame", RegionKind::Function);
        let entry = b.f.entry;
        let (x, y, work, fail) = emit_mixed_extractions(&mut b, entry, kind, non_owning, region);
        let _len = b.array_len(work, y);
        if let Some(fail) = fail {
            add_region_reset(&mut b, fail, region);
        }
        let exit = b.block("exit");
        b.br(work, exit, Vec::new());
        add_region_reset(&mut b, exit, region);
        b.ret(exit, x);
        b.f
    }
}

#[test]
fn mixed_owning_and_non_owning_extraction_from_scoped_region_is_rejected() {
    for kind in [
        ExtractKind::ArrayGet,
        ExtractKind::ArrayGetProven,
        ExtractKind::RecordGet,
        ExtractKind::EnumField,
    ] {
        for non_owning in [Some(Ownership::Borrowed), None] {
            for loop_region in [false, true] {
                let f = mixed_region_extraction_fixture(kind, non_owning, loop_region);
                let errors = verify(&f).unwrap_err();
                assert!(
                    errors.iter().any(|error| {
                        error.kind == ErrorKind::InvalidRegionReset
                            && error.message.contains("non-owning heap extraction result")
                    }),
                    "{kind:?} {non_owning:?} loop={loop_region}: {errors:?}"
                );
            }
        }
    }
}

fn independent_owner_region_fixture(extraction_ownership: Option<Ownership>) -> Function {
    let layout = ArrayElementLayout::Word;
    let name = format!(
        "independent_owner_{}",
        ownership_label(extraction_ownership)
    );
    let mut b = B::new(&name, Type::Array(Box::new(Type::Int)));
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let inner = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let shared = b.share(entry, inner, layout.clone());
    let outer = b.array_from_list(
        entry,
        vec![shared],
        Type::Array(Box::new(Type::Int)),
        layout,
    );
    b.f.values[outer].facts.repr = Repr::Region;
    b.f.values[outer].facts.region = Some(region);
    b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
    let op = InstOp::ArrayGetProven {
        array: outer,
        index: zero,
    };
    let view = b.alloc("view", extraction_result_facts(&op, extraction_ownership));
    b.emit(entry, Some(view), op);
    let _len = b.array_len(entry, view);
    add_region_reset(&mut b, entry, region);
    b.ret(entry, shared);
    b.f
}

#[test]
fn independent_shared_owner_survives_scoped_region_reset() {
    for ownership in [Ownership::Shared, Ownership::Owned, Ownership::Unique] {
        let f = independent_owner_region_fixture(Some(ownership));
        verify(&f).unwrap_or_else(|errors| {
            panic!("{ownership:?} independent owner should verify: {errors:?}")
        });
        let evaluated = eval_with_limit(&f, &[], 1000);
        assert_eq!(
            evaluated.outcome,
            Outcome::Returned(EvalValue::Array(vec![EvalValue::Int(0)])),
            "{ownership:?} independent owner should remain live"
        );
    }
}

#[test]
fn non_owning_extraction_with_independent_shared_owner_is_rejected() {
    for ownership in [Some(Ownership::Borrowed), None] {
        let f = independent_owner_region_fixture(ownership);
        let errors = verify(&f).unwrap_err();
        assert!(
            errors.iter().any(|error| {
                error.kind == ErrorKind::InvalidRegionReset
                    && error.message.contains("non-owning heap extraction result")
            }),
            "{ownership:?}: {errors:?}"
        );
    }
}

fn two_region_shared_element_fixture(extraction_ownership: Option<Ownership>) -> Function {
    let layout = ArrayElementLayout::Word;
    let name = format!("two_regions_{}", ownership_label(extraction_ownership));
    let mut b = B::new(&name, Type::Array(Box::new(Type::Int)));
    let r1 = b.f.add_region("r1", RegionKind::Function);
    let r2 = b.f.add_region("r2", RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let inner = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let a1 = b.array_from_list(
        entry,
        vec![inner],
        Type::Array(Box::new(Type::Int)),
        layout.clone(),
    );
    b.f.values[a1].facts.repr = Repr::Region;
    b.f.values[a1].facts.region = Some(r1);
    let a2 = b.array_from_list(entry, vec![inner], Type::Array(Box::new(Type::Int)), layout);
    b.f.values[a2].facts.repr = Repr::Region;
    b.f.values[a2].facts.region = Some(r2);
    b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
    let op1 = InstOp::ArrayGetProven {
        array: a1,
        index: zero,
    };
    let y1 = b.alloc("y1", extraction_result_facts(&op1, extraction_ownership));
    b.emit(entry, Some(y1), op1);
    let l1 = b.array_len(entry, y1);
    let op2 = InstOp::ArrayGetProven {
        array: a2,
        index: zero,
    };
    let y2 = b.alloc("y2", extraction_result_facts(&op2, extraction_ownership));
    b.emit(entry, Some(y2), op2);
    let l2 = b.array_len(entry, y2);
    let sum = b.bin(entry, BinaryOp::Add, l1, l2);
    let _ = sum;
    add_region_reset(&mut b, entry, r1);
    add_region_reset(&mut b, entry, r2);
    b.ret(entry, y1);
    b.f
}

#[test]
fn two_regions_sharing_element_reject_non_owning_extraction() {
    for ownership in [Some(Ownership::Borrowed), None] {
        let f = two_region_shared_element_fixture(ownership);
        let errors = verify(&f).unwrap_err();
        let non_owning_errors = errors
            .iter()
            .filter(|error| {
                error.kind == ErrorKind::InvalidRegionReset
                    && error.message.contains("non-owning heap extraction result")
            })
            .count();
        assert!(
            non_owning_errors >= 2,
            "{ownership:?} both region containers should reject non-owning views: {errors:?}"
        );
    }
}

#[test]
fn two_regions_sharing_element_keep_owning_extraction_live() {
    for ownership in [Ownership::Shared, Ownership::Owned, Ownership::Unique] {
        let f = two_region_shared_element_fixture(Some(ownership));
        verify(&f).unwrap_or_else(|errors| {
            panic!("{ownership:?} owning extraction from two regions should verify: {errors:?}")
        });
        let evaluated = eval_with_limit(&f, &[], 1000);
        assert_eq!(
            evaluated.outcome,
            Outcome::Returned(EvalValue::Array(vec![EvalValue::Int(0)])),
            "{ownership:?} owning extraction should remain live after both resets"
        );
    }
}

#[test]
fn branch_forwarded_non_owning_extraction_from_region_is_rejected() {
    let layout = ArrayElementLayout::Word;
    for ownership in [Some(Ownership::Borrowed), None] {
        let name = format!("branch_region_{}", ownership_label(ownership));
        let mut b = B::new(&name, Type::Int);
        let region = b.f.add_region("frame", RegionKind::Function);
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
        b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
        let op = InstOp::ArrayGetProven {
            array: outer,
            index: zero,
        };
        let view = b.alloc("view", extraction_result_facts(&op, ownership));
        b.emit(entry, Some(view), op);
        let target = b.block("target");
        let mut param_facts = b.f.values[view].facts.clone();
        param_facts.provenance = Provenance::Parameter;
        let param = b.block_param(target, "param", param_facts);
        b.br(entry, target, vec![view]);
        let len = b.array_len(target, param);
        let exit = b.block("exit");
        b.br(target, exit, Vec::new());
        add_region_reset(&mut b, exit, region);
        b.ret(exit, len);
        let errors = verify(&b.f).unwrap_err();
        assert!(
            errors.iter().any(|error| {
                error.kind == ErrorKind::InvalidRegionReset
                    && error.message.contains("non-owning heap extraction result")
            }),
            "{ownership:?}: {errors:?}"
        );
    }
}

#[test]
fn non_owning_extraction_does_not_retain_nested_reference() {
    let layout = ArrayElementLayout::Word;
    for kind in [
        ExtractKind::ArrayGet,
        ExtractKind::ArrayGetProven,
        ExtractKind::RecordGet,
        ExtractKind::EnumField,
    ] {
        for ownership in [Some(Ownership::Borrowed), None, Some(Ownership::Shared)] {
            let name = format!(
                "retain_probe_{}_{}",
                kind.label(),
                ownership_label(ownership)
            );
            let mut b = B::new(&name, Type::Bool);
            let entry = b.f.entry;
            let zero = b.c_int(entry, 0);
            b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
            let (container, index, work, guard) = match kind {
                ExtractKind::ArrayGet | ExtractKind::ArrayGetProven => {
                    let container = b.param(
                        "outer",
                        array_facts(
                            Type::Array(Box::new(Type::Int)),
                            Some(Ownership::Shared),
                            layout.clone(),
                            vec![SizeFact {
                                relation: SizeRelation::Equal,
                                other: SizeTerm::Const(1),
                            }],
                        ),
                    );
                    if kind.is_array_get() {
                        let outer_len = b.array_len(entry, container);
                        let bounds = b.bin(entry, BinaryOp::Lt, zero, outer_len);
                        let pass = b.block("pass");
                        let fail = b.block("fail");
                        let order = b.token();
                        b.term(
                            fail,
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
                                fail: Some(Branch::new(fail, Vec::new())),
                            },
                        );
                        (container, zero, pass, Some(bounds))
                    } else {
                        (container, zero, entry, None)
                    }
                }
                ExtractKind::RecordGet => {
                    let record_ty = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
                    let record = b.param("record", base_facts(record_ty, Repr::InlineAggregate));
                    (record, zero, entry, None)
                }
                ExtractKind::EnumField => {
                    let sum_ty = Type::Sum(vec![vec![Type::Array(Box::new(Type::Int))], vec![]]);
                    let sum = b.param("sum", base_facts(sum_ty, Repr::Ref));
                    (sum, zero, entry, None)
                }
            };
            let op = extraction_op(kind, container, index, guard);
            let view = b.alloc("view", extraction_result_facts(&op, ownership));
            b.emit(work, Some(view), op);
            let own_op = InstOp::OwnershipUnique { value: view };
            let unique = b.alloc(
                "unique",
                result_facts(
                    &own_op,
                    Type::Bool,
                    Repr::Scalar(Scalar::I32),
                    None,
                    None,
                    Vec::new(),
                ),
            );
            b.emit(work, Some(unique), own_op);
            b.ret(work, unique);
            verify(&b.f).expect("retain probe verifies");
            let arg = match kind {
                ExtractKind::ArrayGet | ExtractKind::ArrayGetProven => {
                    EvalValue::Array(vec![EvalValue::Array(vec![EvalValue::Int(7)])])
                }
                ExtractKind::RecordGet => {
                    EvalValue::Record(vec![EvalValue::Array(vec![EvalValue::Int(7)])])
                }
                ExtractKind::EnumField => EvalValue::Sum {
                    variant: 0,
                    fields: vec![EvalValue::Array(vec![EvalValue::Int(7)])],
                },
            };
            let evaluated = eval_with_limit(&b.f, &[arg], 10_000);
            let expected = evaluate_unique_expectation(ownership);
            assert_eq!(
                evaluated.outcome,
                Outcome::Returned(EvalValue::Bool(expected)),
                "{kind:?} {ownership:?}"
            );
        }
    }
}

fn evaluate_unique_expectation(ownership: Option<Ownership>) -> bool {
    // Non-owning extraction leaves the nested array owner count at one; an owning extraction
    // retains a second reference.
    !matches!(
        ownership,
        Some(Ownership::Owned | Ownership::Unique | Ownership::Shared)
    )
}

#[test]
fn repr_convert_cannot_change_one_scoped_region_to_another() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("region_two_regions", Type::Int);
    let r1 = b.f.add_region("r1", RegionKind::Function);
    let r2 = b.f.add_region("r2", RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    b.f.values[arr].facts.region = Some(r1);
    let mut converted_facts = b.f.values[arr].facts.clone();
    converted_facts.repr = Repr::Region;
    converted_facts.region = Some(r2);
    converted_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("region retag"),
        sources: vec![arr],
    };
    let converted = b.alloc("converted", converted_facts);
    b.emit(
        entry,
        Some(converted),
        InstOp::ReprConvert {
            value: arr,
            to: Repr::Region,
            kind: ConversionKind::ToRegion,
        },
    );
    add_region_reset(&mut b, entry, r1);
    add_region_reset(&mut b, entry, r2);
    b.ret(entry, zero);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors.iter().any(|error| {
            error.kind == ErrorKind::InvalidRegionReset
                && (error.message.contains("changes region")
                    || error.message.contains("multiple scoped regions"))
        }),
        "{errors:?}"
    );
    let evaluated = eval_with_limit(&b.f, &[], 1000);
    assert!(
        matches!(
            evaluated.outcome,
            Outcome::Defect {
                kind: DefectKind::OwnershipViolation,
                ..
            }
        ),
        "{:?}",
        evaluated.outcome
    );
}

#[derive(Clone, Copy, Debug)]
enum ExtractionConversionSource {
    Direct,
    Alias,
    BoxConvert,
    Share,
}

fn owning_extraction_conversion_function(
    name: &str,
    container_region: bool,
    independent_share: bool,
    source: ExtractionConversionSource,
) -> Function {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new(name, Type::Array(Box::new(Type::Int)));
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let inner = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let stored = if independent_share {
        b.share(entry, inner, layout.clone())
    } else {
        inner
    };
    let outer = b.array_from_list(
        entry,
        vec![stored],
        Type::Array(Box::new(Type::Int)),
        layout.clone(),
    );
    if container_region {
        b.f.values[outer].facts.repr = Repr::Region;
        b.f.values[outer].facts.region = Some(region);
    }
    b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
    let op = InstOp::ArrayGetProven {
        array: outer,
        index: zero,
    };
    let y = b.alloc("y", extraction_result_facts(&op, Some(Ownership::Unique)));
    b.emit(entry, Some(y), op);
    let conversion_input = match source {
        ExtractionConversionSource::Direct => y,
        ExtractionConversionSource::Alias => {
            let mut facts = b.f.values[y].facts.clone();
            facts.ownership = Some(Ownership::Borrowed);
            facts.provenance = Provenance::Derived {
                rule: SmolStr::from("alias extraction"),
                sources: vec![y],
            };
            let alias = b.alloc("alias", facts);
            b.emit(entry, Some(alias), InstOp::Alias { value: y });
            alias
        }
        ExtractionConversionSource::BoxConvert => {
            let mut facts = b.f.values[y].facts.clone();
            facts.repr = Repr::Box;
            facts.provenance = Provenance::Derived {
                rule: SmolStr::from("box extraction"),
                sources: vec![y],
            };
            let boxed = b.alloc("boxed", facts);
            b.emit(
                entry,
                Some(boxed),
                InstOp::ReprConvert {
                    value: y,
                    to: Repr::Box,
                    kind: ConversionKind::Box,
                },
            );
            boxed
        }
        ExtractionConversionSource::Share => b.share(entry, y, layout.clone()),
    };
    let mut converted_facts = b.f.values[conversion_input].facts.clone();
    converted_facts.repr = Repr::Region;
    converted_facts.region = Some(region);
    converted_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("to region"),
        sources: vec![conversion_input],
    };
    let converted = b.alloc("converted", converted_facts);
    b.emit(
        entry,
        Some(converted),
        InstOp::ReprConvert {
            value: conversion_input,
            to: Repr::Region,
            kind: ConversionKind::ToRegion,
        },
    );
    let len = b.array_len(entry, converted);
    let _ = len;
    add_region_reset(&mut b, entry, region);
    let returned = if independent_share { stored } else { inner };
    b.ret(entry, returned);
    b.f
}

#[test]
fn owning_extraction_scoped_region_conversion_is_rejected() {
    for (name, container_region, independent_share, source) in [
        (
            "extraction_retag_shared_owner",
            true,
            true,
            ExtractionConversionSource::Direct,
        ),
        (
            "extraction_retag_no_explicit_share",
            true,
            false,
            ExtractionConversionSource::Direct,
        ),
        (
            "extraction_retag_new_region",
            false,
            true,
            ExtractionConversionSource::Direct,
        ),
        (
            "extraction_retag_new_region_no_share",
            false,
            false,
            ExtractionConversionSource::Direct,
        ),
        (
            "extraction_retag_alias_source",
            false,
            true,
            ExtractionConversionSource::Alias,
        ),
        (
            "extraction_retag_conversion_source",
            false,
            true,
            ExtractionConversionSource::BoxConvert,
        ),
        (
            "extraction_retag_share_source",
            false,
            true,
            ExtractionConversionSource::Share,
        ),
    ] {
        let f = owning_extraction_conversion_function(
            name,
            container_region,
            independent_share,
            source,
        );
        let errors = verify(&f).expect_err(name);
        assert!(
            errors
                .iter()
                .any(|error| error.kind == ErrorKind::InvalidRegionReset
                    && error.message.contains("fresh allocation result")),
            "{name}: {errors:?}"
        );
        let evaluated = eval_with_limit(&f, &[], 10_000);
        assert!(
            matches!(
                evaluated.outcome,
                Outcome::Defect {
                    kind: DefectKind::OwnershipViolation,
                    ..
                }
            ),
            "{name}: {:?}",
            evaluated.outcome
        );
    }

    // The exact reclamation hazard: converting an owning extraction from a region container
    // must not let the reset free the shared underlying array.
    let repro = owning_extraction_conversion_function(
        "extraction_retag_repro",
        true,
        true,
        ExtractionConversionSource::Direct,
    );
    assert!(
        verify(&repro)
            .unwrap_err()
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidRegionReset),
        "owning extraction retag must be rejected"
    );
}

#[test]
fn loop_region_conversion_on_owning_extraction_is_rejected() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("loop_extraction_retag", Type::Int);
    let region = b.f.add_region("iteration", RegionKind::LoopIteration);
    let n = b.param("n", int_facts());
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    let mut int_block_facts = int_facts();
    int_block_facts.effects = None;
    int_block_facts.defects = None;
    let i = b.block_param(header, "i", int_block_facts);
    b.br(entry, header, vec![zero]);
    b.emit(header, None, InstOp::RegionReset { region });
    let cond = b.bin(header, BinaryOp::Lt, i, n);
    b.term(
        header,
        Terminator::CondBr {
            cond,
            then_branch: Branch::new(body, Vec::new()),
            else_branch: Branch::new(exit, Vec::new()),
        },
    );
    let inner = b.array_repeat(body, zero, one, Type::Int, layout.clone());
    let shared = b.share(body, inner, layout.clone());
    let outer = b.array_from_list(
        body,
        vec![shared],
        Type::Array(Box::new(Type::Int)),
        layout.clone(),
    );
    b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
    let op = InstOp::ArrayGetProven {
        array: outer,
        index: zero,
    };
    let y = b.alloc("y", extraction_result_facts(&op, Some(Ownership::Unique)));
    b.emit(body, Some(y), op);
    let mut converted_facts = b.f.values[y].facts.clone();
    converted_facts.repr = Repr::Region;
    converted_facts.region = Some(region);
    converted_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("to region"),
        sources: vec![y],
    };
    let converted = b.alloc("converted", converted_facts);
    b.emit(
        body,
        Some(converted),
        InstOp::ReprConvert {
            value: y,
            to: Repr::Region,
            kind: ConversionKind::ToRegion,
        },
    );
    let len = b.array_len(body, converted);
    let _ = len;
    let one_body = b.c_int(body, 1);
    let i2 = b.bin(body, BinaryOp::Add, i, one_body);
    b.br(body, header, vec![i2]);
    let out = b.c_int(exit, 0);
    b.ret(exit, out);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidRegionReset
                && error.message.contains("fresh allocation result")),
        "{errors:?}"
    );
}

#[test]
fn owning_extraction_array_store_region_fact_is_rejected() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("extraction_store_retag", Type::Int);
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let inner = b.array_repeat(entry, zero, one, Type::Int, layout.clone());
    let shared = b.share(entry, inner, layout.clone());
    let outer = b.array_from_list(
        entry,
        vec![shared],
        Type::Array(Box::new(Type::Int)),
        layout.clone(),
    );
    b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
    let get_op = InstOp::ArrayGetProven {
        array: outer,
        index: zero,
    };
    let y = b.alloc(
        "y",
        extraction_result_facts(&get_op, Some(Ownership::Unique)),
    );
    b.emit(entry, Some(y), get_op);
    let len_y = b.array_len(entry, y);
    let bounds = b.bin(entry, BinaryOp::Lt, zero, len_y);
    let pass = b.block("pass");
    let defect = b.block("defect");
    let exit = b.block("exit");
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
    let set_op = InstOp::ArraySetUnique {
        array: y,
        index: zero,
        value: one,
        bounds_guard: bounds,
        unique_guard: None,
    };
    let mut set_facts = result_facts(
        &set_op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(layout),
        b.f.values[y].facts.sizes.clone(),
    );
    set_facts.region = Some(region);
    let set_result = b.alloc("set_result", set_facts);
    b.emit(pass, Some(set_result), set_op);
    let len = b.array_len(pass, set_result);
    let _ = len;
    b.br(pass, exit, Vec::new());
    add_region_reset(&mut b, exit, region);
    let out = b.c_int(exit, 0);
    b.ret(exit, out);
    add_region_reset(&mut b, defect, region);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|error| error.kind == ErrorKind::InvalidRegionReset
                && error.message.contains("array store result")),
        "{errors:?}"
    );
}

#[test]
fn fresh_allocation_scoped_region_conversion_still_verifies() {
    let layout = ArrayElementLayout::Word;
    let mut b = B::new("fresh_region_conversion", Type::Int);
    let region = b.f.add_region("frame", RegionKind::Function);
    let entry = b.f.entry;
    let zero = b.c_int(entry, 0);
    let one = b.c_int(entry, 1);
    let arr = b.array_repeat(entry, zero, one, Type::Int, layout);
    let mut converted_facts = b.f.values[arr].facts.clone();
    converted_facts.repr = Repr::Region;
    converted_facts.region = Some(region);
    converted_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("to region"),
        sources: vec![arr],
    };
    let converted = b.alloc("converted", converted_facts);
    b.emit(
        entry,
        Some(converted),
        InstOp::ReprConvert {
            value: arr,
            to: Repr::Region,
            kind: ConversionKind::ToRegion,
        },
    );
    let len = b.array_len(entry, converted);
    add_region_reset(&mut b, entry, region);
    b.ret(entry, len);
    verify(&b.f).expect("fresh allocation region conversion verifies");
    let evaluated = eval_with_limit(&b.f, &[], 1000);
    assert_eq!(evaluated.outcome, Outcome::Returned(EvalValue::Int(1)));
    assert_eq!(evaluated.counts.region_resets, 1);
}

#[test]
fn non_region_non_owning_view_stored_in_container_retains_slot_reference() {
    let layout = ArrayElementLayout::Word;
    for store_in_record in [true, false] {
        for ownership in [Some(Ownership::Borrowed), None] {
            let name = format!(
                "view_slot_{}_{}",
                if store_in_record { "record" } else { "array" },
                ownership_label(ownership)
            );
            let mut b = B::new(&name, Type::Int);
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
            b.f.values[zero].facts.range = Some(IntRange { lo: 0, hi: 0 });
            let op = InstOp::ArrayGetProven {
                array: outer,
                index: zero,
            };
            let view = b.alloc("view", extraction_result_facts(&op, ownership));
            b.emit(entry, Some(view), op);
            let container = if store_in_record {
                let record_ty = Type::Record(vec![Type::Array(Box::new(Type::Int))]);
                let mut record_facts = base_facts(record_ty, Repr::InlineAggregate);
                record_facts.ownership = Some(Ownership::Unique);
                let record = b.alloc("record", record_facts);
                b.emit(
                    entry,
                    Some(record),
                    InstOp::RecordNew { fields: vec![view] },
                );
                record
            } else {
                b.array_from_list(
                    entry,
                    vec![view],
                    Type::Array(Box::new(Type::Int)),
                    layout.clone(),
                )
            };
            // Drop the original inner token and overwrite the outer slot so only the stored
            // container slot can keep the inner array live.
            b.emit(entry, None, InstOp::Drop { value: inner });
            let outer_len = b.array_len(entry, outer);
            let bounds = b.bin(entry, BinaryOp::Lt, zero, outer_len);
            let pass = b.block("pass");
            let fail = b.block("fail");
            let order = b.token();
            b.term(
                fail,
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
                    fail: Some(Branch::new(fail, Vec::new())),
                },
            );
            let replacement = b.array_repeat(pass, zero, one, Type::Int, layout.clone());
            let set_op = InstOp::ArraySetUnique {
                array: outer,
                index: zero,
                value: replacement,
                bounds_guard: bounds,
                unique_guard: None,
            };
            let set_facts = result_facts(
                &set_op,
                Type::Array(Box::new(Type::Array(Box::new(Type::Int)))),
                Repr::Ref,
                Some(Ownership::Unique),
                Some(layout.clone()),
                b.f.values[outer].facts.sizes.clone(),
            );
            let set_result = b.alloc("set", set_facts);
            b.emit(pass, Some(set_result), set_op);
            let get_op = if store_in_record {
                InstOp::RecordGet {
                    base: container,
                    index: 0,
                }
            } else {
                InstOp::ArrayGetProven {
                    array: container,
                    index: zero,
                }
            };
            let got = b.alloc("got", extraction_result_facts(&get_op, ownership));
            b.emit(pass, Some(got), get_op);
            let len = b.array_len(pass, got);
            b.ret(pass, len);
            verify(&b.f).unwrap_or_else(|errors| panic!("{name}: {errors:?}"));
            let evaluated = eval_with_limit(&b.f, &[], 10_000);
            assert_eq!(
                evaluated.outcome,
                Outcome::Returned(EvalValue::Int(1)),
                "{name}: stored view slot keeps the underlying array live"
            );
            assert_eq!(
                evaluated.counts.defects_raised, 0,
                "{name}: stored view slot access raises no defect"
            );
        }
    }
}
