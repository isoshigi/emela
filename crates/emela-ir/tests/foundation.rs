//! Tests of the fact-preserving SSA foundation: accepted programs, every rejection rule,
//! guard/defect/event/conversion checks and keep/kill/derive rewrite records.

use emela_ir::*;
use smol_str::SmolStr;

struct Fixture {
    f: Function,
    a: ValueId,
    i: ValueId,
    in_bounds: ValueId,
    body: BlockId,
    defect_block: BlockId,
    x: ValueId,
    boxed: ValueId,
}

fn int_facts() -> Facts {
    Facts {
        ty: Type::Int,
        repr: Repr::Scalar(Scalar::I32),
        ownership: None,
        region: None,
        range: None,
        sizes: Vec::new(),
        element_layout: None,
        effects: Some(Row::pure()),
        defects: Some(Row::pure()),
        provenance: Provenance::Instruction,
    }
}

fn fixture() -> Fixture {
    let mut f = Function::new("guarded", Type::Int);
    let region = f.add_region("frame", RegionKind::Static);

    let a_facts = Facts {
        ty: Type::Array(Box::new(Type::Int)),
        repr: Repr::Ref,
        ownership: Some(Ownership::Shared),
        region: Some(region),
        range: None,
        sizes: vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(10),
        }],
        element_layout: None,
        effects: Some(Row::effects([EffectAtom::ReadMemory])),
        defects: Some(Row::defects([DefectKind::IndexOutOfBounds])),
        provenance: Provenance::Parameter,
    };
    let a = f.alloc_value("a", a_facts);

    let i_facts = Facts {
        ty: Type::Int,
        repr: Repr::Scalar(Scalar::I32),
        ownership: None,
        region: None,
        range: Some(IntRange::new(0, 9).unwrap()),
        sizes: Vec::new(),
        element_layout: None,
        effects: Some(Row::pure()),
        defects: Some(Row::pure()),
        provenance: Provenance::Parameter,
    };
    let i = f.alloc_value("i", i_facts);
    f.params = vec![a, i];

    let len = f.alloc_value(
        "len",
        Facts {
            range: Some(IntRange::new(0, 10).unwrap()),
            provenance: Provenance::Instruction,
            ..int_facts()
        },
    );
    let in_bounds_facts = Facts {
        ty: Type::Bool,
        repr: Repr::Scalar(Scalar::I32),
        ownership: None,
        region: None,
        range: None,
        sizes: Vec::new(),
        element_layout: None,
        effects: Some(Row::pure()),
        defects: Some(Row::pure()),
        provenance: Provenance::Instruction,
    };
    let in_bounds = f.alloc_value("in_bounds", in_bounds_facts);

    let body = f.blocks.alloc(Block::new("body"));
    let defect_block = f.blocks.alloc(Block::new("defect"));

    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(len), InstOp::ArrayLen { array: a }));
    f.blocks[f.entry].insts.push(Instruction::new(
        Some(in_bounds),
        InstOp::Binary {
            op: BinaryOp::Lt,
            lhs: i,
            rhs: len,
        },
    ));
    f.blocks[f.entry].insts.push(Instruction::new(
        None,
        InstOp::Observe(Event {
            kind: EventKind::Effect(EffectAtom::ReadMemory),
            order: OrderToken(3),
            detail: Some(SmolStr::from("entry event")),
        }),
    ));
    f.blocks[f.entry].term = Some(Terminator::Guard {
        cond: in_bounds,
        pass: Some(Branch::new(body, Vec::new())),
        fail: Some(Branch::new(defect_block, Vec::new())),
    });

    let x = f.alloc_value(
        "x",
        Facts {
            ty: Type::Int,
            repr: Repr::Scalar(Scalar::I32),
            ownership: Some(Ownership::Owned),
            region: Some(region),
            range: Some(IntRange::new(0, 9).unwrap()),
            sizes: Vec::new(),
            element_layout: None,
            effects: Some(Row::effects([EffectAtom::ReadMemory])),
            defects: Some(Row::pure()),
            provenance: Provenance::Instruction,
        },
    );
    let boxed = f.alloc_value(
        "boxed",
        Facts {
            ty: Type::Int,
            repr: Repr::Box,
            ownership: Some(Ownership::Owned),
            region: Some(region),
            range: Some(IntRange::new(0, 9).unwrap()),
            sizes: Vec::new(),
            element_layout: None,
            effects: Some(Row::effects([EffectAtom::ReadMemory])),
            defects: Some(Row::pure()),
            provenance: Provenance::Derived {
                rule: SmolStr::from("box"),
                sources: vec![x],
            },
        },
    );
    let unboxed = f.alloc_value(
        "unboxed",
        Facts {
            ty: Type::Int,
            repr: Repr::Scalar(Scalar::I32),
            ownership: Some(Ownership::Owned),
            region: None,
            range: Some(IntRange::new(0, 9).unwrap()),
            sizes: Vec::new(),
            element_layout: None,
            effects: Some(Row::effects([EffectAtom::ReadMemory])),
            defects: Some(Row::pure()),
            provenance: Provenance::Derived {
                rule: SmolStr::from("unbox"),
                sources: vec![boxed],
            },
        },
    );

    f.blocks[body].insts.push(Instruction::new(
        Some(x),
        InstOp::ArrayGet {
            array: a,
            index: i,
            guard: in_bounds,
        },
    ));
    f.blocks[body].insts.push(Instruction::new(
        Some(boxed),
        InstOp::ReprConvert {
            value: x,
            to: Repr::Box,
            kind: ConversionKind::Box,
        },
    ));
    f.blocks[body].insts.push(Instruction::new(
        Some(unboxed),
        InstOp::ReprConvert {
            value: boxed,
            to: Repr::Scalar(Scalar::I32),
            kind: ConversionKind::Unbox,
        },
    ));
    f.blocks[body].insts.push(Instruction::new(
        None,
        InstOp::Observe(Event {
            kind: EventKind::WithRelease,
            order: OrderToken(5),
            detail: Some(SmolStr::from("with State")),
        }),
    ));
    f.blocks[body].insts.push(Instruction::new(
        None,
        InstOp::Observe(Event {
            kind: EventKind::HostCall,
            order: OrderToken(6),
            detail: Some(SmolStr::from("host")),
        }),
    ));
    f.blocks[body].term = Some(Terminator::Return { value: unboxed });
    f.blocks[defect_block].term = Some(Terminator::Defect(Defect {
        kind: DefectKind::IndexOutOfBounds,
        order: OrderToken(9),
        message: DefectMessage::Static(SmolStr::from("index outside array")),
    }));

    Fixture {
        f,
        a,
        i,
        in_bounds,
        body,
        defect_block,
        x,
        boxed,
    }
}

#[test]
fn accepts_fact_preserving_function() {
    let fx = fixture();
    verify(&fx.f).unwrap();
}

#[test]
fn accepts_total_boolean_operations() {
    let mut f = Function::new("bool_ops", Type::Bool);
    let bool_facts = Facts {
        ty: Type::Bool,
        repr: Repr::Scalar(Scalar::I32),
        ownership: None,
        region: None,
        range: None,
        sizes: Vec::new(),
        element_layout: None,
        effects: Some(Row::pure()),
        defects: Some(Row::pure()),
        provenance: Provenance::Instruction,
    };
    let t = f.alloc_value("t", bool_facts.clone());
    let f_value = f.alloc_value("f", bool_facts.clone());
    let and = f.alloc_value("and", bool_facts.clone());
    let or = f.alloc_value("or", bool_facts);
    f.blocks[f.entry].insts.extend([
        Instruction::new(Some(t), InstOp::Const(Const::Bool(true))),
        Instruction::new(Some(f_value), InstOp::Const(Const::Bool(false))),
        Instruction::new(
            Some(and),
            InstOp::Binary {
                op: BinaryOp::And,
                lhs: t,
                rhs: f_value,
            },
        ),
        Instruction::new(
            Some(or),
            InstOp::Binary {
                op: BinaryOp::Or,
                lhs: t,
                rhs: f_value,
            },
        ),
    ]);
    f.blocks[f.entry].term = Some(Terminator::Return { value: or });
    verify(&f).unwrap();
    assert!(and != or);
}

#[test]
fn reports_all_errors_instead_of_stopping_at_the_first() {
    let mut fx = fixture();
    fx.f.blocks[fx.body].term = None;
    fx.f.values[fx.x].facts.repr = Repr::Scalar(Scalar::F64);
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::MissingTerminator),
        "{errors:?}"
    );
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::FactIntegrity),
        "{errors:?}"
    );
    for error in &errors {
        assert_eq!(error.function, "guarded");
        assert!(!error.message.is_empty());
    }
}

#[test]
fn rejects_missing_terminator() {
    let mut fx = fixture();
    fx.f.blocks[fx.body].term = None;
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::MissingTerminator),
        "{errors:?}"
    );
}

#[test]
fn rejects_unreachable_block() {
    let mut fx = fixture();
    let dead = fx.f.blocks.alloc(Block::new("dead"));
    fx.f.blocks[dead].term = Some(Terminator::Unreachable);
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UnreachableBlock),
        "{errors:?}"
    );
}

#[test]
fn rejects_undefined_value() {
    let mut fx = fixture();
    let ghost = fx.f.alloc_value("ghost", int_facts());
    fx.f.blocks[fx.body].term = Some(Terminator::Return { value: ghost });
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UndefinedValue),
        "{errors:?}"
    );
}

#[test]
fn rejects_duplicate_definition() {
    let mut fx = fixture();
    fx.f.blocks[fx.body].insts[1].result = Some(fx.x);
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::DuplicateDefinition),
        "{errors:?}"
    );
}

#[test]
fn rejects_use_before_definition() {
    let mut fx = fixture();
    let late = fx.f.alloc_value(
        "late",
        Facts {
            range: Some(IntRange::new(0, 9).unwrap()),
            provenance: Provenance::Instruction,
            ..int_facts()
        },
    );
    fx.f.blocks[fx.body].insts.push(Instruction::new(
        Some(late),
        InstOp::Binary {
            op: BinaryOp::Add,
            lhs: fx.i,
            rhs: fx.i,
        },
    ));
    if let InstOp::ArrayGet { index, .. } = &mut fx.f.blocks[fx.body].insts[0].op {
        *index = late;
    }
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UseNotDominated),
        "{errors:?}"
    );
}

#[test]
fn rejects_branch_arity_and_argument_type_mismatches() {
    let mut fx = fixture();
    fx.f.blocks[fx.f.entry].term = Some(Terminator::Guard {
        cond: fx.in_bounds,
        pass: Some(Branch::new(fx.body, vec![fx.i])),
        fail: Some(Branch::new(fx.defect_block, Vec::new())),
    });
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::BranchArity),
        "{errors:?}"
    );

    let mut fx = fixture();
    let param = fx.f.alloc_value(
        "p",
        Facts {
            ty: Type::Float,
            repr: Repr::Scalar(Scalar::F64),
            ownership: None,
            region: None,
            range: None,
            sizes: Vec::new(),
            element_layout: None,
            effects: None,
            defects: None,
            provenance: Provenance::Parameter,
        },
    );
    fx.f.blocks[fx.body].params.push(param);
    fx.f.blocks[fx.f.entry].term = Some(Terminator::Guard {
        cond: fx.in_bounds,
        pass: Some(Branch::new(fx.body, vec![fx.i])),
        fail: Some(Branch::new(fx.defect_block, Vec::new())),
    });
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::TypeMismatch),
        "{errors:?}"
    );
}

#[test]
fn rejects_wrong_guard_condition_type() {
    let mut fx = fixture();
    fx.f.blocks[fx.f.entry].term = Some(Terminator::Guard {
        cond: fx.i,
        pass: Some(Branch::new(fx.body, Vec::new())),
        fail: Some(Branch::new(fx.defect_block, Vec::new())),
    });
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::TypeMismatch),
        "{errors:?}"
    );
}

#[test]
fn rejects_missing_guard_branch() {
    let mut fx = fixture();
    fx.f.blocks[fx.f.entry].term = Some(Terminator::Guard {
        cond: fx.in_bounds,
        pass: Some(Branch::new(fx.body, Vec::new())),
        fail: None,
    });
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::MissingGuardBranch),
        "{errors:?}"
    );
}

#[test]
fn rejects_array_get_without_a_dominating_guard() {
    let mut fx = fixture();
    let other_guard = fx.f.alloc_value(
        "other_guard",
        Facts {
            ty: Type::Bool,
            repr: Repr::Scalar(Scalar::I32),
            ownership: None,
            region: None,
            range: None,
            sizes: Vec::new(),
            element_layout: None,
            effects: Some(Row::pure()),
            defects: Some(Row::pure()),
            provenance: Provenance::Instruction,
        },
    );
    fx.f.blocks[fx.f.entry].insts.push(Instruction::new(
        Some(other_guard),
        InstOp::Const(Const::Bool(true)),
    ));
    if let InstOp::ArrayGet { guard, .. } = &mut fx.f.blocks[fx.body].insts[0].op {
        *guard = other_guard;
    }
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidGuardProof),
        "{errors:?}"
    );
}

#[test]
fn rejects_wrong_provenance() {
    let mut fx = fixture();
    fx.f.values[fx.a].facts.provenance = Provenance::Instruction;
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidProvenance),
        "{errors:?}"
    );

    let mut fx = fixture();
    fx.f.values[fx.x].facts.provenance = Provenance::Derived {
        rule: SmolStr::from("bad order"),
        sources: vec![fx.boxed],
    };
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidProvenance),
        "{errors:?}"
    );

    let mut fx = fixture();
    fx.f.values[fx.boxed].facts.provenance = Provenance::Instruction;
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidProvenance),
        "{errors:?}"
    );
}

#[test]
fn rejects_fact_integrity_violations() {
    let mut fx = fixture();
    fx.f.values[fx.x].facts.repr = Repr::Scalar(Scalar::F64);
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::FactIntegrity),
        "{errors:?}"
    );

    let mut fx = fixture();
    fx.f.values[fx.i].facts.range = Some(IntRange { lo: 5, hi: 2 });
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::InvalidRange),
        "{errors:?}"
    );

    let mut fx = fixture();
    fx.f.values[fx.a].facts.sizes = vec![SizeFact {
        relation: SizeRelation::Equal,
        other: SizeTerm::Length(fx.a),
    }];
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::InvalidSizeFact),
        "{errors:?}"
    );
}

#[test]
fn rejects_unknown_region() {
    let mut fx = fixture();
    let mut other = Function::new("other", Type::Int);
    other.add_region("r0", RegionKind::Function);
    let bad_region = other.add_region("r1", RegionKind::Heap);
    fx.f.values[fx.a].facts.region = Some(bad_region);
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UnknownRegion),
        "{errors:?}"
    );
}

#[test]
fn rejects_mixing_defects_into_effects() {
    let mut fx = fixture();
    fx.f.values[fx.a].facts.effects = Some(Row::from_atoms([RowAtom::Defect(
        DefectKind::IndexOutOfBounds,
    )]));
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::MixedFactRow),
        "{errors:?}"
    );

    let mut fx = fixture();
    fx.f.values[fx.i].facts.defects =
        Some(Row::from_atoms([RowAtom::Effect(EffectAtom::ReadMemory)]));
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::MixedFactRow),
        "{errors:?}"
    );
}

#[test]
fn rejects_observation_order_violations() {
    let mut fx = fixture();
    if let Some(Terminator::Defect(defect)) = &mut fx.f.blocks[fx.defect_block].term {
        defect.order = OrderToken(5);
    }
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::DuplicateOrderToken),
        "{errors:?}"
    );

    let mut fx = fixture();
    if let InstOp::Observe(event) = &mut fx.f.blocks[fx.body].insts[4].op {
        event.order = OrderToken(4);
    }
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::OrderTokenOrder),
        "{errors:?}"
    );
}

#[test]
fn rejects_observation_event_with_a_result() {
    let mut fx = fixture();
    let ghost = fx.f.alloc_value("ghost", int_facts());
    fx.f.blocks[fx.body].insts[3].result = Some(ghost);
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidInstruction),
        "{errors:?}"
    );
}

#[test]
fn rejects_representation_conversion_kind_mismatch() {
    let mut fx = fixture();
    if let InstOp::ReprConvert { kind, .. } = &mut fx.f.blocks[fx.body].insts[1].op {
        *kind = ConversionKind::Unbox;
    }
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::ReprMismatch),
        "{errors:?}"
    );
}

struct RewriteFixture {
    f: Function,
    old_box: ValueId,
    new_box: ValueId,
    x: ValueId,
}

fn rewrite_fixture() -> RewriteFixture {
    let mut f = Function::new("rewrite", Type::Int);
    let region = f.add_region("frame", RegionKind::Static);
    let x = f.alloc_value(
        "x",
        Facts {
            range: Some(IntRange::new(0, 10).unwrap()),
            provenance: Provenance::Parameter,
            ..int_facts()
        },
    );
    f.params = vec![x];

    let one = f.alloc_value(
        "one",
        Facts {
            range: Some(IntRange::new(1, 1).unwrap()),
            provenance: Provenance::Instruction,
            ..int_facts()
        },
    );
    let old_s = f.alloc_value(
        "old_s",
        Facts {
            ownership: Some(Ownership::Owned),
            region: Some(region),
            range: Some(IntRange::new(1, 11).unwrap()),
            effects: Some(Row::effects([EffectAtom::Allocate])),
            defects: Some(Row::pure()),
            provenance: Provenance::Instruction,
            ..int_facts()
        },
    );
    let new_s = f.alloc_value(
        "new_s",
        Facts {
            ownership: Some(Ownership::Owned),
            range: Some(IntRange::new(1, 10).unwrap()),
            effects: Some(Row::effects([EffectAtom::Allocate])),
            defects: Some(Row::pure()),
            provenance: Provenance::Instruction,
            ..int_facts()
        },
    );
    let old_box = f.alloc_value(
        "old_box",
        Facts {
            ty: Type::Int,
            repr: Repr::Box,
            ownership: Some(Ownership::Owned),
            region: Some(region),
            range: Some(IntRange::new(1, 11).unwrap()),
            sizes: Vec::new(),
            element_layout: None,
            effects: Some(Row::effects([EffectAtom::Allocate])),
            defects: Some(Row::pure()),
            provenance: Provenance::Derived {
                rule: SmolStr::from("box"),
                sources: vec![old_s],
            },
        },
    );
    let new_box = f.alloc_value(
        "new_box",
        Facts {
            ty: Type::Int,
            repr: Repr::Box,
            ownership: Some(Ownership::Owned),
            region: None,
            range: Some(IntRange::new(1, 10).unwrap()),
            sizes: Vec::new(),
            element_layout: None,
            effects: Some(Row::effects([EffectAtom::Allocate])),
            defects: Some(Row::pure()),
            provenance: Provenance::Derived {
                rule: SmolStr::from("box"),
                sources: vec![new_s],
            },
        },
    );

    f.blocks[f.entry].insts.extend([
        Instruction::new(Some(one), InstOp::Const(Const::Int(1))),
        Instruction::new(
            Some(old_s),
            InstOp::Binary {
                op: BinaryOp::Add,
                lhs: x,
                rhs: one,
            },
        ),
        Instruction::new(
            Some(new_s),
            InstOp::Binary {
                op: BinaryOp::Add,
                lhs: x,
                rhs: one,
            },
        ),
        Instruction::new(
            Some(old_box),
            InstOp::ReprConvert {
                value: old_s,
                to: Repr::Box,
                kind: ConversionKind::Box,
            },
        ),
        Instruction::new(
            Some(new_box),
            InstOp::ReprConvert {
                value: new_s,
                to: Repr::Box,
                kind: ConversionKind::Box,
            },
        ),
    ]);
    f.blocks[f.entry].term = Some(Terminator::Return { value: old_box });
    verify(&f).unwrap();

    RewriteFixture {
        f,
        old_box,
        new_box,
        x,
    }
}

fn valid_contract(rf: &RewriteFixture) -> RewriteContract {
    let new_facts = &rf.f.values[rf.new_box].facts;
    RewriteContract {
        rule: SmolStr::from("narrow-box"),
        preserves: PreservedSemantics::ALL,
        fallback: Some(Fallback::KeepOriginal),
        facts: vec![
            FactTransition {
                kind: FactKind::Type,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Representation,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Ownership,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Region,
                action: FactAction::Kill {
                    reason: SmolStr::from("the replacement does not claim a storage region"),
                },
            },
            FactTransition {
                kind: FactKind::Range,
                action: FactAction::Derive {
                    fact: Fact::Range(new_facts.range.unwrap()),
                    sources: vec![rf.old_box, rf.x],
                    rule: SmolStr::from("range narrowing"),
                },
            },
            FactTransition {
                kind: FactKind::Effects,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Defects,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Provenance,
                action: FactAction::Derive {
                    fact: Fact::Provenance(new_facts.provenance.clone()),
                    sources: vec![rf.old_box, rf.x],
                    rule: SmolStr::from("replacement provenance"),
                },
            },
        ],
    }
}

fn rewritten() -> (Function, ValueId, ValueId) {
    let mut rf = rewrite_fixture();
    let contract = valid_contract(&rf);
    replace_value(&mut rf.f, rf.old_box, rf.new_box, contract).unwrap();
    (rf.f, rf.old_box, rf.new_box)
}

#[test]
fn accepts_value_replacement_with_keep_kill_derive() {
    let (f, old_box, new_box) = rewritten();
    verify(&f).unwrap();
    assert_eq!(f.rewrites.len(), 1);
    assert!(
        matches!(
            f.blocks[f.entry].term,
            Some(Terminator::Return { value }) if value == new_box
        ),
        "the return use should point at the replacement"
    );
    assert_ne!(old_box, new_box);
    // The replacement keeps the old value's dead instruction in the arena.
    assert!(f.value_exists(old_box));
}

#[test]
fn rejects_silent_fact_loss() {
    let (mut f, _, _) = rewritten();
    f.rewrites[0]
        .contract
        .facts
        .retain(|t| t.kind != FactKind::Range);
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::SilentFactLoss),
        "{errors:?}"
    );
}

#[test]
fn replace_value_checks_contract_before_mutating() {
    let mut rf = rewrite_fixture();
    let mut contract = valid_contract(&rf);
    contract.facts.retain(|t| t.kind != FactKind::Range);
    let errors = replace_value(&mut rf.f, rf.old_box, rf.new_box, contract).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::SilentFactLoss),
        "{errors:?}"
    );
    assert!(rf.f.rewrites.is_empty());
    assert!(matches!(
        rf.f.blocks[rf.f.entry].term,
        Some(Terminator::Return { value }) if value == rf.old_box
    ));
}

#[test]
fn rejects_wrong_keep_kill_derive_transitions() {
    let (mut f, _, _) = rewritten();
    for t in &mut f.rewrites[0].contract.facts {
        if t.kind == FactKind::Range {
            t.action = FactAction::Keep;
        }
    }
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::FactKeepMismatch),
        "{errors:?}"
    );

    let (mut f, _, _) = rewritten();
    for t in &mut f.rewrites[0].contract.facts {
        if t.kind == FactKind::Region {
            t.action = FactAction::Kill {
                reason: SmolStr::from(""),
            };
        }
    }
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::FactKillWithoutReason),
        "{errors:?}"
    );

    let (mut f, _, _) = rewritten();
    for t in &mut f.rewrites[0].contract.facts {
        if t.kind == FactKind::Range
            && let FactAction::Derive { fact, .. } = &mut t.action
        {
            *fact = Fact::Range(IntRange::new(0, 10).unwrap());
        }
    }
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::FactDeriveInvalid),
        "{errors:?}"
    );

    let (mut f, _, _) = rewritten();
    f.rewrites[0].contract.facts.push(FactTransition {
        kind: FactKind::Size,
        action: FactAction::Keep,
    });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::FactActionWithoutFact),
        "{errors:?}"
    );

    let (mut f, _, _) = rewritten();
    for t in &mut f.rewrites[0].contract.facts {
        if t.kind == FactKind::Type {
            t.action = FactAction::Kill {
                reason: SmolStr::from("not allowed for a value replacement"),
            };
        }
    }
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::FactKeepRequired),
        "{errors:?}"
    );
}

#[test]
fn rejects_incomplete_or_inconsistent_rewrite_contracts() {
    let (mut f, _, _) = rewritten();
    f.rewrites[0].contract.facts.push(FactTransition {
        kind: FactKind::Type,
        action: FactAction::Keep,
    });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::DuplicateFactTransition),
        "{errors:?}"
    );

    let (mut f, _, _) = rewritten();
    f.rewrites[0].contract.fallback = None;
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::MissingFallback),
        "{errors:?}"
    );

    let (mut f, _, _) = rewritten();
    f.rewrites[0].contract.preserves.float_bits = false;
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UnsoundSemantics),
        "{errors:?}"
    );

    let (mut f, _, _) = rewritten();
    f.rewrites[0].contract.rule = SmolStr::from("");
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::EmptyRuleName),
        "{errors:?}"
    );

    let (mut f, _, _) = rewritten();
    f.rewrites[0].old_facts.range = Some(IntRange::new(0, 5).unwrap());
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::StaleRewrite),
        "{errors:?}"
    );
}

#[test]
fn rejects_derive_with_missing_source() {
    let (mut f, _, _) = rewritten();
    for t in &mut f.rewrites[0].contract.facts {
        if t.kind == FactKind::Range
            && let FactAction::Derive { sources, .. } = &mut t.action
        {
            *sources = Vec::new();
        }
    }
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::FactDeriveInvalid),
        "{errors:?}"
    );
}

fn base_param_facts(ty: Type, repr: Repr) -> Facts {
    Facts {
        ty,
        repr,
        ownership: None,
        region: None,
        range: None,
        sizes: Vec::new(),
        element_layout: None,
        effects: None,
        defects: None,
        provenance: Provenance::Parameter,
    }
}

fn flow_function(
    ty: Type,
    _repr: Repr,
    region_count: usize,
    arg_facts: impl FnOnce(&[RegionId]) -> Facts,
    param_facts: impl FnOnce(&[RegionId]) -> Facts,
) -> Function {
    let mut f = Function::new("flow", ty);
    let regions: Vec<RegionId> = (0..region_count)
        .map(|i| f.add_region(SmolStr::from(format!("r{i}")), RegionKind::Static))
        .collect();
    let af = arg_facts(&regions);
    let pf = param_facts(&regions);
    let arg = f.alloc_value("arg", af);
    f.params = vec![arg];
    let p = f.alloc_value("p", pf);
    let target = f.blocks.alloc(Block::new("target"));
    f.blocks[target].params.push(p);
    f.blocks[f.entry].term = Some(Terminator::Br(Branch::new(target, vec![arg])));
    f.blocks[target].term = Some(Terminator::Return { value: p });
    f
}

fn assert_fact_flow(f: &Function) {
    let errors = verify(f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::FactFlow),
        "{errors:?}"
    );
}

#[test]
fn accepts_branch_fact_weakening() {
    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        1,
        |r| Facts {
            ownership: Some(Ownership::Unique),
            region: Some(r[0]),
            range: Some(IntRange::new(0, 9).unwrap()),
            effects: Some(Row::effects([EffectAtom::ReadMemory])),
            defects: Some(Row::defects([DefectKind::DivideByZero])),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
        |_| Facts {
            ownership: Some(Ownership::Owned),
            region: None,
            range: Some(IntRange::new(0, 10).unwrap()),
            effects: Some(Row::effects([
                EffectAtom::ReadMemory,
                EffectAtom::WriteMemory,
            ])),
            defects: Some(Row::defects([
                DefectKind::DivideByZero,
                DefectKind::AssertFailed,
            ])),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    verify(&f).unwrap();

    let array_ty = Type::Array(Box::new(Type::Int));
    let size = SizeFact {
        relation: SizeRelation::Equal,
        other: SizeTerm::Const(10),
    };
    let dropped = flow_function(
        array_ty.clone(),
        Repr::Ref,
        0,
        |_| Facts {
            sizes: vec![size.clone()],
            ..base_param_facts(array_ty.clone(), Repr::Ref)
        },
        |_| base_param_facts(array_ty.clone(), Repr::Ref),
    );
    verify(&dropped).unwrap();
    let kept = flow_function(
        array_ty.clone(),
        Repr::Ref,
        0,
        |_| Facts {
            sizes: vec![size.clone()],
            ..base_param_facts(array_ty.clone(), Repr::Ref)
        },
        |_| Facts {
            sizes: vec![size.clone()],
            ..base_param_facts(array_ty.clone(), Repr::Ref)
        },
    );
    verify(&kept).unwrap();
}

#[test]
fn rejects_branch_fact_strengthening() {
    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        0,
        |_| Facts {
            range: Some(IntRange::new(0, 9).unwrap()),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
        |_| Facts {
            range: Some(IntRange::new(0, 8).unwrap()),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    assert_fact_flow(&f);

    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        0,
        |_| base_param_facts(Type::Int, Repr::Scalar(Scalar::I32)),
        |_| Facts {
            range: Some(IntRange::new(0, 9).unwrap()),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    assert_fact_flow(&f);

    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        0,
        |_| Facts {
            ownership: Some(Ownership::Unique),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
        |_| Facts {
            ownership: Some(Ownership::Shared),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    assert_fact_flow(&f);

    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        0,
        |_| base_param_facts(Type::Int, Repr::Scalar(Scalar::I32)),
        |_| Facts {
            ownership: Some(Ownership::Owned),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    assert_fact_flow(&f);

    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        2,
        |r| Facts {
            region: Some(r[0]),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
        |r| Facts {
            region: Some(r[1]),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    assert_fact_flow(&f);

    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        1,
        |_| base_param_facts(Type::Int, Repr::Scalar(Scalar::I32)),
        |r| Facts {
            region: Some(r[0]),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    assert_fact_flow(&f);

    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        0,
        |_| Facts {
            effects: Some(Row::effects([EffectAtom::ReadMemory])),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
        |_| Facts {
            effects: Some(Row::pure()),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    assert_fact_flow(&f);

    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        0,
        |_| base_param_facts(Type::Int, Repr::Scalar(Scalar::I32)),
        |_| Facts {
            effects: Some(Row::pure()),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    assert_fact_flow(&f);

    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        0,
        |_| Facts {
            defects: Some(Row::defects([DefectKind::DivideByZero])),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
        |_| Facts {
            defects: Some(Row::pure()),
            ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
        },
    );
    assert_fact_flow(&f);

    let array_ty = Type::Array(Box::new(Type::Int));
    let f = flow_function(
        array_ty.clone(),
        Repr::Ref,
        0,
        |_| Facts {
            sizes: vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(10),
            }],
            ..base_param_facts(array_ty.clone(), Repr::Ref)
        },
        |_| Facts {
            sizes: vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(20),
            }],
            ..base_param_facts(array_ty.clone(), Repr::Ref)
        },
    );
    assert_fact_flow(&f);

    let f = flow_function(
        array_ty.clone(),
        Repr::Ref,
        0,
        |_| base_param_facts(array_ty.clone(), Repr::Ref),
        |_| Facts {
            sizes: vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(10),
            }],
            ..base_param_facts(array_ty.clone(), Repr::Ref)
        },
    );
    assert_fact_flow(&f);
}

#[test]
fn rejects_branch_representation_mismatch() {
    let f = flow_function(
        Type::Int,
        Repr::Scalar(Scalar::I32),
        0,
        |_| base_param_facts(Type::Int, Repr::Scalar(Scalar::I32)),
        |_| base_param_facts(Type::Int, Repr::Box),
    );
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::ReprMismatch),
        "{errors:?}"
    );
}

#[test]
fn checks_branch_fact_flow_on_every_incoming_edge() {
    let build = |other_range: IntRange| {
        let mut f = Function::new("join", Type::Int);
        let cond = f.alloc_value(
            "cond",
            base_param_facts(Type::Bool, Repr::Scalar(Scalar::I32)),
        );
        let v_ok = f.alloc_value(
            "v_ok",
            Facts {
                range: Some(IntRange::new(0, 5).unwrap()),
                ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
            },
        );
        let v_other = f.alloc_value(
            "v_other",
            Facts {
                range: Some(other_range),
                ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
            },
        );
        f.params = vec![cond, v_ok, v_other];
        let left = f.blocks.alloc(Block::new("left"));
        let right = f.blocks.alloc(Block::new("right"));
        let join = f.blocks.alloc(Block::new("join"));
        let p = f.alloc_value(
            "p",
            Facts {
                range: Some(IntRange::new(0, 10).unwrap()),
                ..base_param_facts(Type::Int, Repr::Scalar(Scalar::I32))
            },
        );
        f.blocks[join].params.push(p);
        f.blocks[f.entry].term = Some(Terminator::CondBr {
            cond,
            then_branch: Branch::new(left, Vec::new()),
            else_branch: Branch::new(right, Vec::new()),
        });
        f.blocks[left].term = Some(Terminator::Br(Branch::new(join, vec![v_ok])));
        f.blocks[right].term = Some(Terminator::Br(Branch::new(join, vec![v_other])));
        f.blocks[join].term = Some(Terminator::Return { value: p });
        f
    };
    verify(&build(IntRange::new(5, 9).unwrap())).unwrap();
    assert_fact_flow(&build(IntRange::new(5, 20).unwrap()));
}

#[test]
fn maps_block_params_in_size_facts_on_branch_edges() {
    let array_ty = Type::Array(Box::new(Type::Int));
    let build = |a_has_fact: bool| {
        let mut f = Function::new("size_flow", array_ty.clone());
        let b = f.alloc_value("b", base_param_facts(array_ty.clone(), Repr::Ref));
        let a_sizes = if a_has_fact {
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Length(b),
            }]
        } else {
            Vec::new()
        };
        let a = f.alloc_value(
            "a",
            Facts {
                sizes: a_sizes,
                ..base_param_facts(array_ty.clone(), Repr::Ref)
            },
        );
        f.params = vec![a, b];
        let join = f.blocks.alloc(Block::new("join"));
        let q = f.alloc_value("q", base_param_facts(array_ty.clone(), Repr::Ref));
        let p = f.alloc_value(
            "p",
            Facts {
                sizes: vec![SizeFact {
                    relation: SizeRelation::Equal,
                    other: SizeTerm::Length(q),
                }],
                ..base_param_facts(array_ty.clone(), Repr::Ref)
            },
        );
        f.blocks[join].params.extend([p, q]);
        f.blocks[f.entry].term = Some(Terminator::Br(Branch::new(join, vec![a, b])));
        f.blocks[join].term = Some(Terminator::Return { value: p });
        f
    };
    verify(&build(true)).unwrap();
    assert_fact_flow(&build(false));
}

#[test]
fn rejects_guard_that_fail_path_rejoins_pass_target() {
    let mut fx = fixture();
    let reroute = fx.f.blocks.alloc(Block::new("reroute"));
    fx.f.blocks[reroute].term = Some(Terminator::Br(Branch::new(fx.body, Vec::new())));
    fx.f.blocks[fx.f.entry].term = Some(Terminator::Guard {
        cond: fx.in_bounds,
        pass: Some(Branch::new(fx.body, Vec::new())),
        fail: Some(Branch::new(reroute, Vec::new())),
    });
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidGuardProof),
        "{errors:?}"
    );
}

#[test]
fn checks_cross_block_order_tokens() {
    let mut fx = fixture();
    if let InstOp::Observe(event) = &mut fx.f.blocks[fx.f.entry].insts[2].op {
        event.order = OrderToken(7);
    }
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::OrderTokenOrder),
        "{errors:?}"
    );
}

#[test]
fn accepts_back_edge_order_reset_in_loop() {
    let mut f = Function::new("loop_order", Type::Int);
    let bool_facts = Facts {
        ty: Type::Bool,
        repr: Repr::Scalar(Scalar::I32),
        ownership: None,
        region: None,
        range: None,
        sizes: Vec::new(),
        element_layout: None,
        effects: None,
        defects: None,
        provenance: Provenance::Instruction,
    };
    let cond = f.alloc_value("cond", bool_facts);
    let ret = f.alloc_value("ret", int_facts());
    let body = f.blocks.alloc(Block::new("body"));
    let exit = f.blocks.alloc(Block::new("exit"));
    f.blocks[f.entry].insts.extend([
        Instruction::new(Some(cond), InstOp::Const(Const::Bool(true))),
        Instruction::new(Some(ret), InstOp::Const(Const::Int(0))),
        Instruction::new(
            None,
            InstOp::Observe(Event {
                kind: EventKind::Suspend,
                order: OrderToken(10),
                detail: None,
            }),
        ),
    ]);
    f.blocks[f.entry].term = Some(Terminator::CondBr {
        cond,
        then_branch: Branch::new(body, Vec::new()),
        else_branch: Branch::new(exit, Vec::new()),
    });
    f.blocks[body].insts.push(Instruction::new(
        None,
        InstOp::Observe(Event {
            kind: EventKind::Suspend,
            order: OrderToken(20),
            detail: None,
        }),
    ));
    f.blocks[body].term = Some(Terminator::Br(Branch::new(f.entry, Vec::new())));
    f.blocks[exit].insts.push(Instruction::new(
        None,
        InstOp::Observe(Event {
            kind: EventKind::Suspend,
            order: OrderToken(30),
            detail: None,
        }),
    ));
    f.blocks[exit].term = Some(Terminator::Return { value: ret });
    verify(&f).unwrap();
}

#[test]
fn rejects_boxed_scalar_and_array_operands() {
    let mut f = Function::new("boxed_ops", Type::Int);
    let boxed = f.alloc_value("boxed", base_param_facts(Type::Int, Repr::Box));
    f.params.push(boxed);
    let one = f.alloc_value("one", int_facts());
    let sum = f.alloc_value("sum", int_facts());
    let neg = f.alloc_value("neg", int_facts());
    f.blocks[f.entry].insts.extend([
        Instruction::new(Some(one), InstOp::Const(Const::Int(1))),
        Instruction::new(
            Some(sum),
            InstOp::Binary {
                op: BinaryOp::Add,
                lhs: boxed,
                rhs: one,
            },
        ),
        Instruction::new(
            Some(neg),
            InstOp::Unary {
                op: UnaryOp::Neg,
                operand: boxed,
            },
        ),
    ]);
    f.blocks[f.entry].term = Some(Terminator::Return { value: sum });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .filter(|e| e.kind == ErrorKind::ReprMismatch)
            .count()
            >= 2,
        "{errors:?}"
    );

    let mut fx = fixture();
    let boxed_i =
        fx.f.alloc_value("boxed_i", base_param_facts(Type::Int, Repr::Box));
    fx.f.params.push(boxed_i);
    if let InstOp::ArrayGet { index, .. } = &mut fx.f.blocks[fx.body].insts[0].op {
        *index = boxed_i;
    }
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::ReprMismatch),
        "{errors:?}"
    );

    let mut fx = fixture();
    fx.f.values[fx.a].facts.repr = Repr::Box;
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::ReprMismatch),
        "{errors:?}"
    );
}

#[test]
fn array_len_accepts_strings_and_checks_operands() {
    let mut f = Function::new("str_len", Type::Int);
    let s = f.alloc_value("s", base_param_facts(Type::String, Repr::Ref));
    f.params.push(s);
    let len = f.alloc_value("len", int_facts());
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(len), InstOp::ArrayLen { array: s }));
    f.blocks[f.entry].term = Some(Terminator::Return { value: len });
    verify(&f).unwrap();

    let mut f = Function::new("int_len", Type::Int);
    let n = f.alloc_value("n", base_param_facts(Type::Int, Repr::Scalar(Scalar::I32)));
    f.params.push(n);
    let len = f.alloc_value("len", int_facts());
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(len), InstOp::ArrayLen { array: n }));
    f.blocks[f.entry].term = Some(Terminator::Return { value: len });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::TypeMismatch),
        "{errors:?}"
    );

    let array_ty = Type::Array(Box::new(Type::Int));
    let mut f = Function::new("boxed_array_len", Type::Int);
    let a = f.alloc_value("a", base_param_facts(array_ty, Repr::Box));
    f.params.push(a);
    let len = f.alloc_value("len", int_facts());
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(len), InstOp::ArrayLen { array: a }));
    f.blocks[f.entry].term = Some(Terminator::Return { value: len });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::ReprMismatch),
        "{errors:?}"
    );
}

#[test]
fn rejects_cross_block_dominance_violation() {
    let mut f = Function::new("lateral", Type::Int);
    let cond = f.alloc_value(
        "cond",
        base_param_facts(Type::Bool, Repr::Scalar(Scalar::I32)),
    );
    f.params.push(cond);
    let v = f.alloc_value("v", int_facts());
    let left = f.blocks.alloc(Block::new("left"));
    let right = f.blocks.alloc(Block::new("right"));
    f.blocks[f.entry].term = Some(Terminator::CondBr {
        cond,
        then_branch: Branch::new(left, Vec::new()),
        else_branch: Branch::new(right, Vec::new()),
    });
    f.blocks[left]
        .insts
        .push(Instruction::new(Some(v), InstOp::Const(Const::Int(0))));
    f.blocks[left].term = Some(Terminator::Return { value: v });
    f.blocks[right].term = Some(Terminator::Return { value: v });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UseNotDominated),
        "{errors:?}"
    );
}

#[test]
fn accepts_fail_and_checks_return_and_fail_types() {
    let mut f = Function::new("fail_ok", Type::Int);
    let err = f.alloc_value("err", base_param_facts(Type::Error, Repr::Ref));
    f.params.push(err);
    f.blocks[f.entry].term = Some(Terminator::Fail {
        error: err,
        order: OrderToken(1),
    });
    verify(&f).unwrap();

    let mut fx = fixture();
    fx.f.blocks[fx.body].term = Some(Terminator::Return {
        value: fx.in_bounds,
    });
    let errors = verify(&fx.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::TypeMismatch),
        "{errors:?}"
    );

    let mut f = Function::new("bad_fail", Type::Int);
    let x = f.alloc_value("x", base_param_facts(Type::Int, Repr::Scalar(Scalar::I32)));
    f.params.push(x);
    f.blocks[f.entry].term = Some(Terminator::Fail {
        error: x,
        order: OrderToken(1),
    });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::TypeMismatch),
        "{errors:?}"
    );
}

#[test]
fn rejects_size_term_type_and_availability_failures() {
    let array_ty = Type::Array(Box::new(Type::Int));
    let mut f = Function::new("bad_size_length_type", array_ty.clone());
    let a = f.alloc_value("a", base_param_facts(array_ty.clone(), Repr::Ref));
    let n = f.alloc_value("n", base_param_facts(Type::Int, Repr::Scalar(Scalar::I32)));
    f.params = vec![a, n];
    f.values[a].facts.sizes = vec![SizeFact {
        relation: SizeRelation::Equal,
        other: SizeTerm::Length(n),
    }];
    f.blocks[f.entry].term = Some(Terminator::Return { value: a });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::InvalidSizeFact),
        "{errors:?}"
    );

    let mut f = Function::new("bad_size_int_type", array_ty.clone());
    let a = f.alloc_value("a", base_param_facts(array_ty.clone(), Repr::Ref));
    let b = f.alloc_value("b", base_param_facts(Type::Bool, Repr::Scalar(Scalar::I32)));
    f.params = vec![a, b];
    f.values[a].facts.sizes = vec![SizeFact {
        relation: SizeRelation::Equal,
        other: SizeTerm::Int(b),
    }];
    f.blocks[f.entry].term = Some(Terminator::Return { value: a });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::InvalidSizeFact),
        "{errors:?}"
    );

    let mut f = Function::new("bad_size_unavailable", array_ty.clone());
    let a = f.alloc_value("a", base_param_facts(array_ty.clone(), Repr::Ref));
    f.params.push(a);
    let boxed = f.alloc_value(
        "boxed",
        Facts {
            ty: array_ty.clone(),
            repr: Repr::Box,
            ownership: None,
            region: None,
            range: None,
            sizes: Vec::new(),
            element_layout: None,
            effects: None,
            defects: None,
            provenance: Provenance::Derived {
                rule: SmolStr::from("box"),
                sources: vec![a],
            },
        },
    );
    let late = f.alloc_value("late", int_facts());
    f.values[boxed].facts.sizes = vec![SizeFact {
        relation: SizeRelation::AtMost,
        other: SizeTerm::Int(late),
    }];
    f.blocks[f.entry].insts.extend([
        Instruction::new(
            Some(boxed),
            InstOp::ReprConvert {
                value: a,
                to: Repr::Box,
                kind: ConversionKind::Box,
            },
        ),
        Instruction::new(Some(late), InstOp::Const(Const::Int(0))),
    ]);
    f.blocks[f.entry].term = Some(Terminator::Return { value: boxed });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::InvalidSizeFact),
        "{errors:?}"
    );
}

#[test]
fn rejects_entry_block_parameters() {
    let mut f = Function::new("entry_param", Type::Int);
    let p = f.alloc_value("p", base_param_facts(Type::Int, Repr::Scalar(Scalar::I32)));
    f.blocks[f.entry].params.push(p);
    f.blocks[f.entry].term = Some(Terminator::Return { value: p });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::EntryBlockParameter),
        "{errors:?}"
    );
}

fn keep_all_contract(rule: &str) -> RewriteContract {
    RewriteContract {
        rule: SmolStr::from(rule),
        preserves: PreservedSemantics::ALL,
        fallback: Some(Fallback::KeepOriginal),
        facts: vec![
            FactTransition {
                kind: FactKind::Type,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Representation,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Effects,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Defects,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Provenance,
                action: FactAction::Keep,
            },
        ],
    }
}

#[test]
fn chained_rewrites_preserve_snapshots_and_replace_fact_references() {
    let mut f = Function::new("chain", Type::Int);
    let v1 = f.alloc_value("v1", int_facts());
    let v2 = f.alloc_value("v2", int_facts());
    let v3 = f.alloc_value("v3", int_facts());
    let mut c_facts = int_facts();
    c_facts.provenance = Provenance::Derived {
        rule: SmolStr::from("consumer"),
        sources: vec![v1],
    };
    let c = f.alloc_value("c", c_facts);
    f.blocks[f.entry].insts.extend([
        Instruction::new(Some(v1), InstOp::Const(Const::Int(0))),
        Instruction::new(Some(v2), InstOp::Const(Const::Int(0))),
        Instruction::new(Some(v3), InstOp::Const(Const::Int(0))),
        Instruction::new(
            Some(c),
            InstOp::Binary {
                op: BinaryOp::Add,
                lhs: v1,
                rhs: v1,
            },
        ),
    ]);
    f.blocks[f.entry].term = Some(Terminator::Return { value: c });
    verify(&f).unwrap();

    replace_value(&mut f, v1, v2, keep_all_contract("first")).unwrap();
    verify(&f).unwrap();
    assert!(matches!(
        &f.values[c].facts.provenance,
        Provenance::Derived { sources, .. } if sources == &vec![v2]
    ));
    assert!(matches!(
        &f.blocks[f.entry].insts[3].op,
        InstOp::Binary { lhs, rhs, .. } if *lhs == v2 && *rhs == v2
    ));

    replace_value(&mut f, v2, v3, keep_all_contract("second")).unwrap();
    verify(&f).unwrap();
    assert_eq!(f.rewrites.len(), 2);
    assert!(matches!(
        &f.values[c].facts.provenance,
        Provenance::Derived { sources, .. } if sources == &vec![v3]
    ));
    assert!(matches!(
        &f.blocks[f.entry].insts[3].op,
        InstOp::Binary { lhs, rhs, .. } if *lhs == v3 && *rhs == v3
    ));
}

#[test]
fn rewrite_replaces_size_term_references() {
    let array_ty = Type::Array(Box::new(Type::Int));
    let mut f = Function::new("size_ref", array_ty.clone());
    let param_int_facts = || {
        let mut facts = int_facts();
        facts.provenance = Provenance::Parameter;
        facts
    };
    let v1 = f.alloc_value("v1", param_int_facts());
    let v2 = f.alloc_value("v2", param_int_facts());
    let sizes = vec![SizeFact {
        relation: SizeRelation::AtMost,
        other: SizeTerm::Int(v1),
    }];
    let a = f.alloc_value(
        "a",
        Facts {
            sizes: sizes.clone(),
            effects: Some(Row::pure()),
            defects: Some(Row::pure()),
            ..base_param_facts(array_ty.clone(), Repr::Ref)
        },
    );
    f.params = vec![a, v1, v2];
    let arr = f.alloc_value(
        "arr",
        Facts {
            ty: array_ty,
            repr: Repr::Box,
            ownership: None,
            region: None,
            range: None,
            sizes,
            element_layout: None,
            effects: Some(Row::pure()),
            defects: Some(Row::pure()),
            provenance: Provenance::Derived {
                rule: SmolStr::from("box"),
                sources: vec![a],
            },
        },
    );
    f.blocks[f.entry].insts.push(Instruction::new(
        Some(arr),
        InstOp::ReprConvert {
            value: a,
            to: Repr::Box,
            kind: ConversionKind::Box,
        },
    ));
    f.blocks[f.entry].term = Some(Terminator::Return { value: arr });
    verify(&f).unwrap();

    replace_value(&mut f, v1, v2, keep_all_contract("size-ref")).unwrap();
    verify(&f).unwrap();
    assert_eq!(f.values[arr].facts.sizes[0].other, SizeTerm::Int(v2));
}

#[test]
fn rewrite_replaces_defect_message_references() {
    let mut f = Function::new("defect_msg", Type::Record(Vec::new()));
    let string_facts = || Facts {
        ty: Type::String,
        repr: Repr::Ref,
        ownership: None,
        region: None,
        range: None,
        sizes: Vec::new(),
        element_layout: None,
        effects: Some(Row::pure()),
        defects: Some(Row::pure()),
        provenance: Provenance::Parameter,
    };
    let a = f.alloc_value("a", string_facts());
    let b = f.alloc_value("b", string_facts());
    f.params = vec![a, b];
    f.blocks[f.entry].term = Some(Terminator::Defect(Defect {
        kind: DefectKind::Panic,
        order: OrderToken(0),
        message: DefectMessage::Value(a),
    }));
    verify(&f).unwrap();
    replace_value(&mut f, a, b, keep_all_contract("defect-message")).unwrap();
    verify(&f).unwrap();
    assert!(matches!(
        &f.blocks[f.entry].term,
        Some(Terminator::Defect(defect))
            if defect.message == DefectMessage::Value(b)
    ));

    let mut f = Function::new("oob_msg", Type::Record(Vec::new()));
    let int_param = |f: &mut Function, hint: &str| {
        let mut facts = int_facts();
        facts.provenance = Provenance::Parameter;
        f.alloc_value(hint, facts)
    };
    let index = int_param(&mut f, "index");
    let old_size = int_param(&mut f, "old_size");
    let new_size = int_param(&mut f, "new_size");
    f.params = vec![index, old_size, new_size];
    f.blocks[f.entry].term = Some(Terminator::Defect(Defect {
        kind: DefectKind::IndexOutOfBounds,
        order: OrderToken(0),
        message: DefectMessage::ArraySetOutOfRange {
            index,
            size: old_size,
        },
    }));
    verify(&f).unwrap();
    replace_value(&mut f, old_size, new_size, keep_all_contract("oob-message")).unwrap();
    verify(&f).unwrap();
    assert!(matches!(
        &f.blocks[f.entry].term,
        Some(Terminator::Defect(defect))
            if defect.message
                == DefectMessage::ArraySetOutOfRange {
                    index,
                    size: new_size,
                }
    ));
}

#[test]
fn rejects_rewrite_when_replacement_does_not_dominate_use() {
    let mut f = Function::new("lateral_rewrite", Type::Int);
    let cond = f.alloc_value(
        "cond",
        base_param_facts(Type::Bool, Repr::Scalar(Scalar::I32)),
    );
    f.params.push(cond);
    let from = f.alloc_value("from", int_facts());
    let to = f.alloc_value("to", int_facts());
    let left = f.blocks.alloc(Block::new("left"));
    let right = f.blocks.alloc(Block::new("right"));
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(from), InstOp::Const(Const::Int(0))));
    f.blocks[f.entry].term = Some(Terminator::CondBr {
        cond,
        then_branch: Branch::new(left, Vec::new()),
        else_branch: Branch::new(right, Vec::new()),
    });
    f.blocks[left].term = Some(Terminator::Return { value: from });
    f.blocks[right]
        .insts
        .push(Instruction::new(Some(to), InstOp::Const(Const::Int(1))));
    f.blocks[right].term = Some(Terminator::Return { value: to });
    verify(&f).unwrap();

    let errors = replace_value(&mut f, from, to, keep_all_contract("lateral")).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UseNotDominated),
        "{errors:?}"
    );
    assert!(f.rewrites.is_empty());
    assert!(matches!(
        f.blocks[left].term,
        Some(Terminator::Return { value }) if value == from
    ));
}

#[test]
fn rejects_rewrite_that_makes_replacement_use_itself() {
    let mut f = Function::new("self_dep", Type::Int);
    let mut x_facts = int_facts();
    x_facts.provenance = Provenance::Parameter;
    let x = f.alloc_value("x", x_facts);
    f.params.push(x);
    let one = f.alloc_value("one", int_facts());
    let to = f.alloc_value("to", int_facts());
    f.blocks[f.entry].insts.extend([
        Instruction::new(Some(one), InstOp::Const(Const::Int(1))),
        Instruction::new(
            Some(to),
            InstOp::Binary {
                op: BinaryOp::Add,
                lhs: x,
                rhs: one,
            },
        ),
    ]);
    f.blocks[f.entry].term = Some(Terminator::Return { value: to });
    verify(&f).unwrap();

    let contract = RewriteContract {
        rule: SmolStr::from("replace-x"),
        preserves: PreservedSemantics::ALL,
        fallback: Some(Fallback::KeepOriginal),
        facts: vec![
            FactTransition {
                kind: FactKind::Type,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Representation,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Effects,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Defects,
                action: FactAction::Keep,
            },
            FactTransition {
                kind: FactKind::Provenance,
                action: FactAction::Derive {
                    fact: Fact::Provenance(Provenance::Instruction),
                    sources: vec![x],
                    rule: SmolStr::from("replacement"),
                },
            },
        ],
    };
    let errors = replace_value(&mut f, x, to, contract).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UseNotDominated),
        "{errors:?}"
    );
    assert!(f.rewrites.is_empty());
    assert!(matches!(
        &f.blocks[f.entry].insts[1].op,
        InstOp::Binary { lhs, .. } if *lhs == x
    ));
}

#[test]
fn rejects_rewrite_to_undefined_value() {
    let mut f = Function::new("undef_to", Type::Int);
    let from = f.alloc_value("from", int_facts());
    let ghost = f.alloc_value("ghost", int_facts());
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(from), InstOp::Const(Const::Int(0))));
    f.blocks[f.entry].term = Some(Terminator::Return { value: from });
    let errors = replace_value(&mut f, from, ghost, keep_all_contract("undefined")).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UndefinedValue),
        "{errors:?}"
    );
    assert!(f.rewrites.is_empty());
    assert!(matches!(
        f.blocks[f.entry].term,
        Some(Terminator::Return { value }) if value == from
    ));
}

#[test]
fn rejects_kill_of_absent_fact() {
    let (mut f, _, _) = rewritten();
    f.rewrites[0].contract.facts.push(FactTransition {
        kind: FactKind::Size,
        action: FactAction::Kill {
            reason: SmolStr::from("absent"),
        },
    });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::FactActionWithoutFact),
        "{errors:?}"
    );
}

#[test]
fn rejects_hand_constructed_rewrite_record_replacing_value_with_itself() {
    let mut f = Function::new("self_replace", Type::Int);
    let v = f.alloc_value("v", int_facts());
    f.blocks[f.entry]
        .insts
        .push(Instruction::new(Some(v), InstOp::Const(Const::Int(0))));
    f.blocks[f.entry].term = Some(Terminator::Return { value: v });
    verify(&f).unwrap();
    f.rewrites.push(RewriteRecord {
        from: v,
        to: v,
        old_facts: f.values[v].facts.clone(),
        contract: keep_all_contract("self"),
    });
    let errors = verify(&f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::StaleRewrite),
        "{errors:?}"
    );
}
