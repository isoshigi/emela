//! Hot-loop vocabulary, contracts, interpreter and model tests.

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

fn bool_facts() -> Facts {
    base_facts(Type::Bool, Repr::Scalar(Scalar::I32))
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

#[allow(dead_code)]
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

    fn region(&mut self, name: &str, kind: RegionKind) -> RegionId {
        self.f.add_region(SmolStr::from(name), kind)
    }

    fn param(&mut self, base: &str, mut facts: Facts) -> ValueId {
        facts.provenance = Provenance::Parameter;
        let name = self.fresh(base);
        let v = self.f.alloc_value(name, facts);
        self.f.params.push(v);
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

    fn c_int_range(&mut self, block: BlockId, value: i32, lo: i128, hi: i128) -> ValueId {
        let mut facts = int_facts();
        facts.range = Some(IntRange::new(lo, hi).unwrap());
        let v = self.alloc("int", facts);
        self.emit(block, Some(v), InstOp::Const(Const::Int(value as i64)));
        v
    }

    fn c_bool(&mut self, block: BlockId, value: bool) -> ValueId {
        let v = self.alloc("bool", bool_facts());
        self.emit(block, Some(v), InstOp::Const(Const::Bool(value)));
        v
    }

    fn c_float(&mut self, block: BlockId, value: f64) -> ValueId {
        let v = self.alloc("float", float_facts());
        self.emit(block, Some(v), InstOp::Const(Const::float(value)));
        v
    }

    fn bin(&mut self, block: BlockId, op: BinaryOp, lhs: ValueId, rhs: ValueId) -> ValueId {
        self.bin_r(block, op, lhs, rhs, None)
    }

    fn bin_r(
        &mut self,
        block: BlockId,
        op: BinaryOp,
        lhs: ValueId,
        rhs: ValueId,
        range: Option<IntRange>,
    ) -> ValueId {
        let result_ty = match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Rem => Type::Int,
            BinaryOp::And
            | BinaryOp::Or
            | BinaryOp::Eq
            | BinaryOp::Ne
            | BinaryOp::Lt
            | BinaryOp::Le
            | BinaryOp::Gt
            | BinaryOp::Ge => Type::Bool,
        };
        let mut facts = base_facts(result_ty.clone(), natural_repr(&result_ty));
        if let Some(r) = range {
            facts.range = Some(r);
        }
        let v = self.alloc("bin", facts);
        self.emit(block, Some(v), InstOp::Binary { op, lhs, rhs });
        v
    }

    fn unary(&mut self, block: BlockId, op: UnaryOp, operand: ValueId) -> ValueId {
        let result_ty = match op {
            UnaryOp::Neg => Type::Int,
            UnaryOp::Not => Type::Bool,
        };
        let v = self.alloc(
            "un",
            base_facts(result_ty.clone(), natural_repr(&result_ty)),
        );
        self.emit(block, Some(v), InstOp::Unary { op, operand });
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
        let v = self.alloc("sqrt", facts);
        self.emit(block, Some(v), op);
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

    fn bounds_cond(&mut self, block: BlockId, len: ValueId, index: ValueId) -> ValueId {
        let zero = self.c_int(block, 0);
        let ge = self.bin(block, BinaryOp::Ge, index, zero);
        let lt = self.bin(block, BinaryOp::Lt, index, len);
        self.bin(block, BinaryOp::And, ge, lt)
    }

    fn array_get_guarded(
        &mut self,
        block: BlockId,
        array: ValueId,
        index: ValueId,
        len: ValueId,
        array_facts: &Facts,
    ) -> (BlockId, ValueId) {
        let in_bounds = self.bounds_cond(block, len, index);
        let defect = self.defect_block("oob_get", DefectKind::IndexOutOfBounds);
        let pass = self.block("get_pass");
        self.guard_br(
            block,
            in_bounds,
            Branch::new(pass, Vec::new()),
            Branch::new(defect, Vec::new()),
        );
        let Type::Array(elem) = &array_facts.ty else {
            panic!("array facts required");
        };
        let op = InstOp::ArrayGet {
            array,
            index,
            guard: in_bounds,
        };
        let facts = result_facts(
            &op,
            (**elem).clone(),
            natural_repr(elem),
            None,
            None,
            Vec::new(),
        );
        let result = self.alloc("get", facts);
        self.emit(pass, Some(result), op);
        (pass, result)
    }

    fn array_get_proven(
        &mut self,
        block: BlockId,
        array: ValueId,
        index: ValueId,
        array_facts: &Facts,
    ) -> ValueId {
        let Type::Array(elem) = &array_facts.ty else {
            panic!("array facts required");
        };
        let op = InstOp::ArrayGetProven { array, index };
        let facts = result_facts(
            &op,
            (**elem).clone(),
            natural_repr(elem),
            None,
            None,
            Vec::new(),
        );
        let result = self.alloc("get_proven", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn array_set_result_facts(&mut self, array_facts: &Facts, allocation: bool) -> Facts {
        let mut f = array_facts.clone();
        f.ownership = Some(Ownership::Unique);
        f.effects = Some(if allocation {
            Row::effects([
                EffectAtom::ReadMemory,
                EffectAtom::WriteMemory,
                EffectAtom::Allocate,
            ])
        } else {
            Row::effects([EffectAtom::ReadMemory, EffectAtom::WriteMemory])
        });
        f.defects = Some(Row::pure());
        f.provenance = Provenance::Instruction;
        f
    }

    fn array_set_unique_guarded(
        &mut self,
        block: BlockId,
        array: ValueId,
        index: ValueId,
        value: ValueId,
        len: ValueId,
        array_facts: &Facts,
    ) -> (BlockId, ValueId) {
        let in_bounds = self.bounds_cond(block, len, index);
        let defect = self.defect_block("oob_set", DefectKind::IndexOutOfBounds);
        let pass = self.block("set_unique_pass");
        self.guard_br(
            block,
            in_bounds,
            Branch::new(pass, Vec::new()),
            Branch::new(defect, Vec::new()),
        );
        let result_facts = self.array_set_result_facts(array_facts, false);
        let result = self.alloc("set_unique", result_facts);
        self.emit(
            pass,
            Some(result),
            InstOp::ArraySetUnique {
                array,
                index,
                value,
                bounds_guard: in_bounds,
                unique_guard: None,
            },
        );
        (pass, result)
    }

    fn array_set_copy_guarded(
        &mut self,
        block: BlockId,
        array: ValueId,
        index: ValueId,
        value: ValueId,
        len: ValueId,
        array_facts: &Facts,
    ) -> (BlockId, ValueId) {
        let in_bounds = self.bounds_cond(block, len, index);
        let defect = self.defect_block("oob_copy_set", DefectKind::IndexOutOfBounds);
        let pass = self.block("set_copy_pass");
        self.guard_br(
            block,
            in_bounds,
            Branch::new(pass, Vec::new()),
            Branch::new(defect, Vec::new()),
        );
        let result_facts = self.array_set_result_facts(array_facts, true);
        let result = self.alloc("set_copy", result_facts);
        self.emit(
            pass,
            Some(result),
            InstOp::ArraySetCopy {
                array,
                index,
                value,
                bounds_guard: in_bounds,
            },
        );
        (pass, result)
    }

    fn array_set_cow(
        &mut self,
        block: BlockId,
        array: ValueId,
        index: ValueId,
        value: ValueId,
        len: ValueId,
        array_facts: &Facts,
    ) -> (BlockId, ValueId) {
        let in_bounds = self.bounds_cond(block, len, index);
        let defect = self.defect_block("oob_cow_set", DefectKind::IndexOutOfBounds);
        let check_unique = self.block("check_unique");
        self.guard_br(
            block,
            in_bounds,
            Branch::new(check_unique, Vec::new()),
            Branch::new(defect, Vec::new()),
        );
        let op = InstOp::OwnershipUnique { value: array };
        let unique_facts = result_facts(
            &op,
            Type::Bool,
            Repr::Scalar(Scalar::I32),
            None,
            None,
            Vec::new(),
        );
        let is_unique = self.alloc("is_unique", unique_facts);
        self.emit(check_unique, Some(is_unique), op);
        let unique_block = self.block("cow_unique");
        let copy_block = self.block("cow_copy");
        self.guard_br(
            check_unique,
            is_unique,
            Branch::new(unique_block, Vec::new()),
            Branch::new(copy_block, Vec::new()),
        );

        let unique_result_facts = self.array_set_result_facts(array_facts, false);
        let unique_result = self.alloc("cow_set_unique", unique_result_facts);
        self.emit(
            unique_block,
            Some(unique_result),
            InstOp::ArraySetUnique {
                array,
                index,
                value,
                bounds_guard: in_bounds,
                unique_guard: Some(is_unique),
            },
        );
        let copy_result_facts = self.array_set_result_facts(array_facts, true);
        let copy_result = self.alloc("cow_set_copy", copy_result_facts);
        self.emit(
            copy_block,
            Some(copy_result),
            InstOp::ArraySetCopy {
                array,
                index,
                value,
                bounds_guard: in_bounds,
            },
        );

        let merge = self.block("cow_merge");
        let mut merge_facts = array_facts.clone();
        merge_facts.ownership = Some(Ownership::Unique);
        merge_facts.effects = Some(Row::effects([
            EffectAtom::ReadMemory,
            EffectAtom::WriteMemory,
            EffectAtom::Allocate,
        ]));
        merge_facts.defects = Some(Row::pure());
        merge_facts.provenance = Provenance::Parameter;
        let merge_param = self.alloc("cow_result", merge_facts);
        self.f.blocks[merge].params.push(merge_param);
        self.br(unique_block, merge, vec![unique_result]);
        self.br(copy_block, merge, vec![copy_result]);
        (merge, merge_param)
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
        let mut facts = result_facts(&op, Type::Record(field_tys), repr, None, None, Vec::new());
        facts.effects = Some(Row::pure());
        facts.defects = Some(Row::pure());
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
        let repr = natural_repr(&field_ty);
        let facts = result_facts(&op, field_ty, repr, None, None, Vec::new());
        let result = self.alloc("record_get", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn ownership_unique(&mut self, block: BlockId, array: ValueId) -> ValueId {
        let op = InstOp::OwnershipUnique { value: array };
        let facts = result_facts(
            &op,
            Type::Bool,
            Repr::Scalar(Scalar::I32),
            None,
            None,
            Vec::new(),
        );
        let result = self.alloc("is_unique", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn string_append(&mut self, block: BlockId, lhs: ValueId, rhs: ValueId) -> ValueId {
        let op = InstOp::StringAppend { lhs, rhs };
        let facts = result_facts(
            &op,
            Type::String,
            Repr::Ref,
            Some(Ownership::Unique),
            None,
            Vec::new(),
        );
        let result = self.alloc("append", facts);
        self.emit(block, Some(result), op);
        result
    }

    fn drop_value(&mut self, block: BlockId, value: ValueId) {
        self.emit(block, None, InstOp::Drop { value });
    }

    fn ret(&mut self, block: BlockId, value: ValueId) {
        self.term(block, Terminator::Return { value });
    }
}

#[test]
fn contract_registry_contains_required_primitives_and_metadata() {
    let ids: std::collections::HashSet<ContractId> = CONTRACTS.iter().map(|c| c.id).collect();
    assert_eq!(ids.len(), CONTRACTS.len());
    for id in [
        ContractId::Alloc,
        ContractId::Drop,
        ContractId::ArraySize,
        ContractId::ArrayGet,
        ContractId::ArraySetUnique,
        ContractId::ArraySetCopy,
        ContractId::StringAppend,
        ContractId::FloatAdd,
        ContractId::FloatSub,
        ContractId::FloatMul,
        ContractId::FloatDiv,
        ContractId::FloatCompare,
        ContractId::FloatSqrt,
    ] {
        let spec = contract(id);
        assert_eq!(spec.id, id);
        assert!(!spec.name.is_empty());
        assert!(!spec.semantics.is_empty());
        assert!(!spec.lowering.is_empty());
    }
    let alloc = contract(ContractId::Alloc);
    assert!(alloc.effects.contains(&EffectAtom::Allocate));
    assert!(alloc.effects.contains(&EffectAtom::WriteMemory));
    assert_eq!(alloc.ownership.result_ownership, Some(Ownership::Unique));

    let drop = contract(ContractId::Drop);
    assert!(drop.effects.contains(&EffectAtom::Free));
    assert_eq!(drop.ownership.consumes, &[0]);
    assert!(drop.defects.contains(&DefectKind::OwnershipViolation));

    let get = contract(ContractId::ArrayGet);
    assert!(get.effects.contains(&EffectAtom::ReadMemory));
    assert!(get.defects.contains(&DefectKind::IndexOutOfBounds));
    assert!(get.guards.contains(&GuardKind::Bounds));

    let set_u = contract(ContractId::ArraySetUnique);
    assert!(set_u.effects.contains(&EffectAtom::WriteMemory));
    assert!(!set_u.effects.contains(&EffectAtom::Allocate));
    assert!(set_u.guards.contains(&GuardKind::Bounds));
    assert!(set_u.guards.contains(&GuardKind::UniqueOwnership));
    assert_eq!(set_u.ownership.consumes, &[0]);
    assert_eq!(set_u.ownership.result_ownership, Some(Ownership::Unique));

    let set_c = contract(ContractId::ArraySetCopy);
    assert!(set_c.effects.contains(&EffectAtom::Allocate));
    assert!(set_c.defects.contains(&DefectKind::IndexOutOfBounds));
    assert!(!set_c.defects.contains(&DefectKind::OwnershipViolation));
    assert_eq!(set_c.ownership.consumes, &[]);
    assert_eq!(set_c.ownership.result_ownership, Some(Ownership::Unique));

    let append = contract(ContractId::StringAppend);
    assert!(append.effects.contains(&EffectAtom::ReadMemory));
    assert!(append.effects.contains(&EffectAtom::Allocate));
    assert!(append.effects.contains(&EffectAtom::WriteMemory));
    assert_eq!(append.ownership.result_ownership, Some(Ownership::Unique));

    for id in [
        ContractId::FloatAdd,
        ContractId::FloatSub,
        ContractId::FloatMul,
        ContractId::FloatDiv,
        ContractId::FloatCompare,
        ContractId::FloatSqrt,
    ] {
        let spec = contract(id);
        assert!(spec.effects.is_empty(), "{:?}", spec.name);
        assert!(spec.defects.is_empty(), "{:?}", spec.name);
        assert!(spec.ownership.consumes.is_empty());
        assert_eq!(spec.ownership.result_ownership, None);
    }
}

fn eval_float_binary(op: FloatOp, lhs: f64, rhs: f64) -> EvalResult {
    let ret = if op.is_comparison() {
        Type::Bool
    } else {
        Type::Float
    };
    let mut b = B::new("float_op", ret);
    let block = b.f.entry;
    let x = b.param("x", float_facts());
    let y = b.param("y", float_facts());
    let result = b.float_bin(block, op, x, y);
    b.ret(block, result);
    verify(&b.f).unwrap();
    eval(&b.f, &[EvalValue::Float(lhs), EvalValue::Float(rhs)])
}

#[test]
fn float_operations_are_strict_ieee_bits() {
    // 1/3 rounds to the nearest binary64 value and must not be reassociated.
    let result = eval_float_binary(FloatOp::Div, 1.0, 3.0);
    assert_eq!(
        result.outcome,
        Outcome::Returned(EvalValue::Float(1.0 / 3.0))
    );
    let Outcome::Returned(EvalValue::Float(v)) = result.outcome else {
        unreachable!()
    };
    assert_eq!(v.to_bits(), 0x3fd5_5555_5555_5555);
    assert_eq!(result.counts.float_ops, 1);

    let result = eval_float_binary(FloatOp::Add, 0.1, 0.2);
    let Outcome::Returned(EvalValue::Float(v)) = result.outcome else {
        unreachable!()
    };
    assert_eq!(v.to_bits(), 0x3fd3_3333_3333_3334);
    assert_ne!(v, 0.3);

    let result = eval_float_binary(FloatOp::Add, 1.0, 1.0e-16);
    assert_eq!(
        result.outcome,
        Outcome::Returned(EvalValue::Float(1.0)),
        "a value below half an ulp must round back to 1.0"
    );

    // -0.0 is a distinct bit pattern and is preserved.
    let result = eval_float_binary(FloatOp::Mul, -0.0, 1.0);
    let Outcome::Returned(EvalValue::Float(v)) = result.outcome else {
        unreachable!()
    };
    assert_eq!(v.to_bits(), (-0.0f64).to_bits());
    assert_ne!(v.to_bits(), 0.0f64.to_bits());

    // NaN comparisons follow IEEE-754: Eq false, Ne true, ordering false.
    let nan = f64::NAN;
    for op in [
        FloatOp::Eq,
        FloatOp::Lt,
        FloatOp::Le,
        FloatOp::Gt,
        FloatOp::Ge,
    ] {
        assert_eq!(
            eval_float_binary(op, nan, 1.0).outcome,
            Outcome::Returned(EvalValue::Bool(false))
        );
    }
    assert_eq!(
        eval_float_binary(FloatOp::Ne, nan, 1.0).outcome,
        Outcome::Returned(EvalValue::Bool(true))
    );
}

#[test]
fn sqrt_is_pure_external_ieee_operation() {
    let mut b = B::new("sqrt_fn", Type::Float);
    let block = b.f.entry;
    let x = b.param("x", float_facts());
    let root = b.sqrt(block, x);
    b.ret(block, root);
    verify(&b.f).unwrap();

    let result = eval(&b.f, &[EvalValue::Float(9.0)]);
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Float(3.0)));
    assert_eq!(result.counts.float_ops, 1);
    assert!(
        b.f.blocks[block]
            .insts
            .iter()
            .any(|i| matches!(i.op, InstOp::Sqrt { .. }))
    );

    let negative = eval(&b.f, &[EvalValue::Float(-1.0)]);
    let Outcome::Returned(EvalValue::Float(v)) = negative.outcome else {
        unreachable!()
    };
    assert!(v.is_nan());
    let neg_zero = eval(&b.f, &[EvalValue::Float(-0.0)]);
    let Outcome::Returned(EvalValue::Float(v)) = neg_zero.outcome else {
        unreachable!()
    };
    assert_eq!(v.to_bits(), (-0.0f64).to_bits());
    let nan = eval(&b.f, &[EvalValue::Float(f64::NAN)]);
    let Outcome::Returned(EvalValue::Float(v)) = nan.outcome else {
        unreachable!()
    };
    assert!(v.is_nan());
    assert_eq!(
        contract_for_op(&InstOp::Sqrt { value: x }),
        Some(ContractId::FloatSqrt)
    );
}

#[test]
fn arrays_records_strings_and_guards_evaluate_and_count() {
    let mut b = B::new("array_ops", Type::Int);
    let region = b.region("loop", RegionKind::LoopIteration);
    let mut elem_facts = int_facts();
    elem_facts.range = Some(IntRange::new(0, 10).unwrap());
    let elem_param = b.param("elem", elem_facts);
    let n = b.param("n", {
        let mut f = int_facts();
        f.range = Some(IntRange::new(0, 10).unwrap());
        f
    });
    let arr_param = b.param("arr", {
        let mut f = array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Int(n),
            }],
        );
        f.region = Some(region);
        f
    });
    let block = b.f.entry;
    let arr = b.array_repeat(block, elem_param, n, Type::Int, ArrayElementLayout::Word);
    let len = b.array_len(block, arr);
    let idx = b.c_int(block, 0);
    let (_pass, got) = b.array_get_guarded(block, arr, idx, len, &b.f.values[arr].facts.clone());
    // Continue in the pass block; use the guard block that contains the read.
    let pass =
        b.f.blocks
            .iter()
            .find(|(_, blk)| {
                blk.insts
                    .iter()
                    .any(|i| matches!(i.op, InstOp::ArrayGet { .. }))
            })
            .map(|(id, _)| id)
            .unwrap();
    let len2 = b.array_len(pass, arr);
    let one = b.c_int(pass, 1);
    let (set_block, set_result) =
        b.array_set_unique_guarded(pass, arr, idx, one, len2, &b.f.values[arr].facts.clone());
    let rec = b.record_new(
        set_block,
        vec![got, set_result],
        vec![Type::Int, Type::Array(Box::new(Type::Int))],
        Repr::InlineAggregate,
    );
    let _ = arr_param;
    let _ = rec;
    // Return the read value after setting in place; the evaluator checks the array result
    // separately in the COW test.
    b.ret(set_block, got);
    verify(&b.f).unwrap();
    let result = eval(
        &b.f,
        &[
            EvalValue::Int(7),
            EvalValue::Int(3),
            EvalValue::Array(vec![
                EvalValue::Int(1),
                EvalValue::Int(2),
                EvalValue::Int(3),
            ]),
        ],
    );
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(7)));
    assert_eq!(result.counts.array_len, 2);
    assert_eq!(result.counts.array_get, 1);
    assert_eq!(result.counts.array_set_unique, 1);
    assert_eq!(result.counts.bounds_guards, 2);

    // Out-of-bounds read raises the explicit defect.
    let mut b = B::new("read_at", Type::Int);
    let block = b.f.entry;
    let idx = b.param("idx", int_facts());
    let arr = b.param(
        "arr",
        array_facts(
            Type::Int,
            Some(Ownership::Borrowed),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(3),
            }],
        ),
    );
    let len = b.array_len(block, arr);
    let (_pass, got) = b.array_get_guarded(block, arr, idx, len, &b.f.values[arr].facts.clone());
    let pass =
        b.f.blocks
            .iter()
            .find(|(_, blk)| {
                blk.insts
                    .iter()
                    .any(|i| matches!(i.op, InstOp::ArrayGet { .. }))
            })
            .map(|(id, _)| id)
            .unwrap();
    let _ = got;
    let pass_get = b.f.blocks[pass]
        .insts
        .iter()
        .find_map(|i| match i.op {
            InstOp::ArrayGet { .. } => i.result,
            _ => None,
        })
        .unwrap();
    b.ret(pass, pass_get);
    verify(&b.f).unwrap();
    let ok = eval(
        &b.f,
        &[
            EvalValue::Int(1),
            EvalValue::Array(vec![
                EvalValue::Int(4),
                EvalValue::Int(5),
                EvalValue::Int(6),
            ]),
        ],
    );
    assert_eq!(ok.outcome, Outcome::Returned(EvalValue::Int(5)));
    let bad = eval(
        &b.f,
        &[
            EvalValue::Int(3),
            EvalValue::Array(vec![
                EvalValue::Int(4),
                EvalValue::Int(5),
                EvalValue::Int(6),
            ]),
        ],
    );
    assert!(matches!(
        bad.outcome,
        Outcome::Defect {
            kind: DefectKind::IndexOutOfBounds,
            order: Some(_),
            ..
        }
    ));
    assert_eq!(bad.counts.defects_raised, 1);

    // Records and strings.
    let mut b = B::new("record_and_string", Type::Float);
    let block = b.f.entry;
    let x = b.param("x", float_facts());
    let s_facts = {
        let mut f = base_facts(Type::String, Repr::Ref);
        f.ownership = Some(Ownership::Unique);
        f
    };
    let s = b.param("s", s_facts);
    let rec = b.record_new(
        block,
        vec![x, s],
        vec![Type::Float, Type::String],
        Repr::InlineAggregate,
    );
    let field = b.record_get(block, rec, 0, Type::Float);
    b.ret(block, field);
    verify(&b.f).unwrap();
    let result = eval(
        &b.f,
        &[EvalValue::Float(2.5), EvalValue::String("abc".into())],
    );
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Float(2.5)));
    assert_eq!(result.counts.record_new, 1);
    assert_eq!(result.counts.record_get, 1);

    let mut b = B::new("append", Type::String);
    let block = b.f.entry;
    let l = b.param("l", {
        let mut f = base_facts(Type::String, Repr::Ref);
        f.ownership = Some(Ownership::Borrowed);
        f
    });
    let r = b.param("r", {
        let mut f = base_facts(Type::String, Repr::Ref);
        f.ownership = Some(Ownership::Borrowed);
        f
    });
    let out = b.string_append(block, l, r);
    b.ret(block, out);
    verify(&b.f).unwrap();
    let result = eval(
        &b.f,
        &[
            EvalValue::String("ab".into()),
            EvalValue::String("cd".into()),
        ],
    );
    assert_eq!(
        result.outcome,
        Outcome::Returned(EvalValue::String("abcd".into()))
    );
    assert_eq!(result.counts.string_append, 1);
}

fn keep_contract_for(facts: &Facts, rule: &str) -> RewriteContract {
    RewriteContract {
        rule: SmolStr::from(rule),
        preserves: PreservedSemantics::ALL,
        fallback: Some(Fallback::KeepOriginal),
        facts: facts
            .present_kinds()
            .into_iter()
            .map(|kind| FactTransition {
                kind,
                action: FactAction::Keep,
            })
            .collect(),
    }
}

fn build_cow_set(param_ownership: Ownership, return_record: bool) -> Function {
    let ret_ty = if return_record {
        Type::Record(vec![
            Type::Array(Box::new(Type::Int)),
            Type::Array(Box::new(Type::Int)),
        ])
    } else {
        Type::Array(Box::new(Type::Int))
    };
    let mut b = B::new("cow_set", ret_ty);
    let elem = Type::Int;
    let layout = ArrayElementLayout::Word;
    let sizes = vec![SizeFact {
        relation: SizeRelation::Equal,
        other: SizeTerm::Const(3),
    }];
    let mut a_facts = array_facts(
        elem.clone(),
        Some(param_ownership),
        Some(layout.clone()),
        sizes.clone(),
    );
    a_facts.effects = None;
    let a = b.param("a", a_facts.clone());
    let idx = b.param("idx", int_facts());
    let val = b.param("val", int_facts());
    let entry = b.f.entry;
    let len = b.array_len(entry, a);
    if return_record {
        // Direct copy path to check that the original input stays unchanged.
        let in_bounds = b.bounds_cond(entry, len, idx);
        let defect = b.defect_block("oob_copy", DefectKind::IndexOutOfBounds);
        let copy_block = b.block("copy_only");
        b.guard_br(
            entry,
            in_bounds,
            Branch::new(copy_block, Vec::new()),
            Branch::new(defect, Vec::new()),
        );
        let result_facts = b.array_set_result_facts(&a_facts, true);
        let result = b.alloc("copy", result_facts);
        b.emit(
            copy_block,
            Some(result),
            InstOp::ArraySetCopy {
                array: a,
                index: idx,
                value: val,
                bounds_guard: in_bounds,
            },
        );
        let rec = b.record_new(
            copy_block,
            vec![a, result],
            vec![
                Type::Array(Box::new(Type::Int)),
                Type::Array(Box::new(Type::Int)),
            ],
            Repr::InlineAggregate,
        );
        b.ret(copy_block, rec);
    } else {
        let (merge, result) = b.array_set_cow(entry, a, idx, val, len, &a_facts);
        b.ret(merge, result);
    }
    b.f
}

#[test]
fn array_set_cow_unique_and_shared_paths_and_copy_preserves_input() {
    // Unique input: the ownership guard takes the in-place path.
    let f = build_cow_set(Ownership::Owned, false);
    verify(&f).unwrap();
    let args = [
        EvalValue::Array(vec![
            EvalValue::Int(1),
            EvalValue::Int(2),
            EvalValue::Int(3),
        ]),
        EvalValue::Int(1),
        EvalValue::Int(9),
    ];
    let unique = eval(&f, &args);
    assert_eq!(
        unique.outcome,
        Outcome::Returned(EvalValue::Array(vec![
            EvalValue::Int(1),
            EvalValue::Int(9),
            EvalValue::Int(3)
        ]))
    );
    assert_eq!(unique.counts.array_set_unique, 1);
    assert_eq!(unique.counts.array_set_copy, 0);
    assert_eq!(unique.counts.ownership_checks, 1);
    assert_eq!(unique.counts.ownership_guards, 1);
    assert_eq!(unique.counts.bounds_guards, 1);

    // Shared input: the ownership guard takes the copy fallback.
    let f = build_cow_set(Ownership::Shared, false);
    verify(&f).unwrap();
    let shared = eval(&f, &args);
    assert_eq!(
        shared.outcome,
        Outcome::Returned(EvalValue::Array(vec![
            EvalValue::Int(1),
            EvalValue::Int(9),
            EvalValue::Int(3)
        ]))
    );
    assert_eq!(shared.counts.array_set_unique, 0);
    assert_eq!(shared.counts.array_set_copy, 1);
    assert_eq!(shared.counts.ownership_checks, 1);
    assert_eq!(shared.counts.ownership_guards, 1);
    assert_eq!(shared.counts.bounds_guards, 1);

    // The copy path leaves its source array unchanged.
    let f = build_cow_set(Ownership::Shared, true);
    verify(&f).unwrap();
    let copied = eval(&f, &args);
    assert_eq!(
        copied.outcome,
        Outcome::Returned(EvalValue::Record(vec![
            EvalValue::Array(vec![
                EvalValue::Int(1),
                EvalValue::Int(2),
                EvalValue::Int(3)
            ]),
            EvalValue::Array(vec![
                EvalValue::Int(1),
                EvalValue::Int(9),
                EvalValue::Int(3)
            ]),
        ]))
    );
    assert_eq!(copied.counts.array_set_copy, 1);
    assert_eq!(copied.counts.array_set_unique, 0);
}

#[test]
fn layout_facts_validate_flow_and_rewrite_transitions() {
    // Valid layouts on arrays.
    let mut b = B::new("layouts", Type::Int);
    let block = b.f.entry;
    let n = b.param("n", int_facts());
    let arr_word_facts = {
        let mut f = array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Int(n),
            }],
        );
        f.effects = Some(Row::pure());
        f
    };
    let body_ty = Type::Record(vec![Type::Float; 7]);
    let body_layout = ArrayElementLayout::InlineAggregate {
        fields: vec![Repr::Scalar(Scalar::F64); 7],
    };
    let arr_body_facts = {
        let mut f = base_facts(Type::Array(Box::new(body_ty.clone())), Repr::Ref);
        f.ownership = Some(Ownership::Borrowed);
        f.element_layout = Some(body_layout);
        f
    };
    // State the parameters in the entry block and return an Int; the arrays are defined as
    // function parameters.
    let _ = block;
    let word = b.param("word", arr_word_facts.clone());
    let bodies = b.param("bodies", arr_body_facts);
    let one = b.c_int(block, 1);
    let _ = (word, bodies);
    b.ret(block, one);
    verify(&b.f).unwrap();

    // Invalid inline layout field count.
    let mut bad = B::new("bad_layout", Type::Int);
    let entry = bad.f.entry;
    let bad_facts = {
        let mut f = base_facts(Type::Array(Box::new(body_ty.clone())), Repr::Ref);
        f.element_layout = Some(ArrayElementLayout::InlineAggregate {
            fields: vec![Repr::Scalar(Scalar::F64); 6],
        });
        f
    };
    let _ = bad.param("bodies", bad_facts);
    let zero = bad.c_int(entry, 0);
    bad.ret(entry, zero);
    let errors = verify(&bad.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::FactIntegrity),
        "{errors:?}"
    );

    // Branch flow: a parameter cannot create an element layout the argument does not have,
    // and a changed layout is rejected.
    let make_flow = |arg_layout: Option<ArrayElementLayout>,
                     param_layout: Option<ArrayElementLayout>| {
        let mut b = B::new("layout_flow", Type::Int);
        let elem = Type::Int;
        let mut arg_facts = array_facts(
            elem.clone(),
            Some(Ownership::Borrowed),
            arg_layout,
            Vec::new(),
        );
        arg_facts.effects = Some(Row::pure());
        let arg = b.param("arg", arg_facts);
        let mut param_facts =
            array_facts(elem, Some(Ownership::Borrowed), param_layout, Vec::new());
        param_facts.effects = Some(Row::pure());
        let target = b.block("target");
        let p = b.alloc("p", {
            let mut f = param_facts;
            f.provenance = Provenance::Parameter;
            f
        });
        b.f.blocks[target].params.push(p);
        let entry = b.f.entry;
        b.br(entry, target, vec![arg]);
        let zero = b.c_int(target, 0);
        b.ret(target, zero);
        b.f
    };
    verify(&make_flow(
        Some(ArrayElementLayout::Word),
        Some(ArrayElementLayout::Word),
    ))
    .unwrap();
    verify(&make_flow(Some(ArrayElementLayout::Word), None)).unwrap();
    let errors = verify(&make_flow(None, Some(ArrayElementLayout::Word))).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::FactFlow),
        "{errors:?}"
    );
    let errors = verify(&make_flow(
        Some(ArrayElementLayout::Word),
        Some(ArrayElementLayout::InlineAggregate {
            fields: vec![Repr::Scalar(Scalar::F64)],
        }),
    ))
    .unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::FactFlow || e.kind == ErrorKind::FactIntegrity),
        "{errors:?}"
    );

    // Rewrite transitions include ElementLayout: missing entry is silent loss, Kill is
    // accepted with a reason, and Keep requires equal layouts.
    let build_rewrite = |new_layout: Option<ArrayElementLayout>| {
        let mut b = B::new("layout_rewrite", Type::Array(Box::new(Type::Int)));
        let mut a_facts = array_facts(
            Type::Int,
            Some(Ownership::Owned),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        );
        a_facts.effects = Some(Row::pure());
        let mut b_facts = array_facts(Type::Int, Some(Ownership::Owned), new_layout, Vec::new());
        b_facts.effects = Some(Row::pure());
        let a = b.param("a", a_facts);
        let c = b.param("c", b_facts);
        let entry = b.f.entry;
        b.ret(entry, a);
        (b, a, c)
    };
    let (mut b, a, c) = build_rewrite(None);
    verify(&b.f).unwrap();
    let mut contract = keep_contract_for(&b.f.values[a].facts, "kill-layout");
    for t in &mut contract.facts {
        if t.kind == FactKind::ElementLayout {
            t.action = FactAction::Kill {
                reason: SmolStr::from("replacement drops layout fact"),
            };
        }
    }
    replace_value(&mut b.f, a, c, contract).unwrap();
    verify(&b.f).unwrap();

    let (mut b, a, c) = build_rewrite(None);
    let mut contract = keep_contract_for(&b.f.values[a].facts, "drop-layout");
    contract.facts.retain(|t| t.kind != FactKind::ElementLayout);
    let errors = replace_value(&mut b.f, a, c, contract).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::SilentFactLoss),
        "{errors:?}"
    );

    let (mut b, a, c) = build_rewrite(Some(ArrayElementLayout::Word));
    let mut contract = keep_contract_for(&b.f.values[a].facts, "keep-layout");
    // Keep is satisfied; prove the transition must be present and equal.
    replace_value(&mut b.f, a, c, contract.clone()).unwrap();
    verify(&b.f).unwrap();
    let (mut b, a, c) = build_rewrite(Some(ArrayElementLayout::Word));
    for t in &mut contract.facts {
        if t.kind == FactKind::ElementLayout {
            t.action = FactAction::Derive {
                fact: Fact::ElementLayout(ArrayElementLayout::Word),
                sources: vec![a],
                rule: SmolStr::from("layout proof"),
            };
        }
    }
    replace_value(&mut b.f, a, c, contract).unwrap();
    verify(&b.f).unwrap();
}

#[test]
fn loops_carry_range_size_ownership_region_and_layout_facts() {
    // Counting loop with range facts.
    let mut b = B::new("count_loop", Type::Int);
    let entry = b.f.entry;
    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    let n = b.param("n", {
        let mut f = int_facts();
        f.range = Some(IntRange::new(0, 10).unwrap());
        f
    });
    let mut i_param_facts = int_facts();
    i_param_facts.range = Some(IntRange::new(0, 10).unwrap());
    i_param_facts.provenance = Provenance::Parameter;
    let i_param = b.alloc("i", i_param_facts);
    b.f.blocks[header].params.push(i_param);
    let i0 = b.c_int_range(entry, 0, 0, 0);
    b.br(entry, header, vec![i0]);
    let cond = b.bin(header, BinaryOp::Lt, i_param, n);
    b.cond_br(
        header,
        cond,
        Branch::new(body, Vec::new()),
        Branch::new(exit, Vec::new()),
    );
    let one = b.c_int(body, 1);
    let i_next = b.bin_r(
        body,
        BinaryOp::Add,
        i_param,
        one,
        Some(IntRange::new(1, 10).unwrap()),
    );
    b.br(body, header, vec![i_next]);
    b.ret(exit, i_param);
    verify(&b.f).unwrap();
    let result = eval(&b.f, &[EvalValue::Int(4)]);
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(4)));

    // Negative: a back-edge range that strengthens the loop parameter is rejected.
    let mut bad = B::new("count_loop_bad", Type::Int);
    let entry = bad.f.entry;
    let header = bad.block("header");
    let body = bad.block("body");
    let exit = bad.block("exit");
    let n = bad.param("n", int_facts());
    let mut i_facts = int_facts();
    i_facts.range = Some(IntRange::new(0, 5).unwrap());
    i_facts.provenance = Provenance::Parameter;
    let i = bad.alloc("i", i_facts);
    bad.f.blocks[header].params.push(i);
    let i0 = bad.c_int_range(entry, 0, 0, 0);
    bad.br(entry, header, vec![i0]);
    let cond = bad.bin(header, BinaryOp::Lt, i, n);
    bad.cond_br(
        header,
        cond,
        Branch::new(body, Vec::new()),
        Branch::new(exit, Vec::new()),
    );
    let one = bad.c_int(body, 1);
    let i_next = bad.bin_r(
        body,
        BinaryOp::Add,
        i,
        one,
        Some(IntRange::new(4, 10).unwrap()),
    );
    bad.br(body, header, vec![i_next]);
    bad.ret(exit, i);
    let errors = verify(&bad.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::FactFlow),
        "{errors:?}"
    );

    // Array hot loop with explicit bounds + COW fallback branch, carrying ownership, region,
    // size and element-layout facts around the loop.
    let build_loop = |ownership: Ownership| {
        let mut b = B::new("array_loop", Type::Int);
        let region = b.region("iter", RegionKind::LoopIteration);
        let n = b.param("n", {
            let mut f = int_facts();
            f.range = Some(IntRange::new(0, 3).unwrap());
            f
        });
        let elem = Type::Int;
        let layout = ArrayElementLayout::Word;
        let sizes = vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(3),
        }];
        let mut a_facts = array_facts(
            elem.clone(),
            Some(ownership),
            Some(layout.clone()),
            sizes.clone(),
        );
        a_facts.region = Some(region);
        a_facts.effects = None;
        let a = b.param("a", a_facts.clone());
        let entry = b.f.entry;
        let header = b.block("header");
        let body = b.block("body");
        let exit = b.block("exit");
        let mut arr_param_facts = array_facts(
            elem.clone(),
            Some(Ownership::Owned),
            Some(layout.clone()),
            sizes.clone(),
        );
        arr_param_facts.region = Some(region);
        arr_param_facts.effects = None;
        arr_param_facts.provenance = Provenance::Parameter;
        let arr_param = b.alloc("arr", arr_param_facts.clone());
        let mut i_facts = int_facts();
        i_facts.range = Some(IntRange::new(0, 3).unwrap());
        i_facts.provenance = Provenance::Parameter;
        let i_param = b.alloc("i", i_facts);
        b.f.blocks[header].params.extend([arr_param, i_param]);
        let zero = b.c_int_range(entry, 0, 0, 0);
        b.br(entry, header, vec![a, zero]);
        let cond = b.bin(header, BinaryOp::Lt, i_param, n);
        b.cond_br(
            header,
            cond,
            Branch::new(body, Vec::new()),
            Branch::new(exit, Vec::new()),
        );
        let len = b.array_len(body, arr_param);
        let (merge, arr_next) =
            b.array_set_cow(body, arr_param, i_param, i_param, len, &arr_param_facts);
        let one = b.c_int(merge, 1);
        let i_next = b.bin_r(
            merge,
            BinaryOp::Add,
            i_param,
            one,
            Some(IntRange::new(1, 3).unwrap()),
        );
        b.br(merge, header, vec![arr_next, i_next]);
        b.ret(exit, i_param);
        b.f
    };
    for ownership in [Ownership::Owned, Ownership::Shared] {
        let f = build_loop(ownership);
        verify(&f).unwrap();
        let result = eval(
            &f,
            &[
                EvalValue::Int(3),
                EvalValue::Array(vec![
                    EvalValue::Int(0),
                    EvalValue::Int(0),
                    EvalValue::Int(0),
                ]),
            ],
        );
        assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(3)));
        assert_eq!(result.counts.bounds_guards, 3);
        assert_eq!(result.counts.ownership_checks, 3);
        assert_eq!(result.counts.ownership_guards, 3);
        if ownership == Ownership::Owned {
            assert_eq!(result.counts.array_set_unique, 3);
            assert_eq!(result.counts.array_set_copy, 0);
        } else {
            assert_eq!(result.counts.array_set_copy, 1);
            assert_eq!(result.counts.array_set_unique, 2);
        }
    }
}

#[test]
fn ownership_consume_balance_checks_drop() {
    let build = |ownership: Ownership, mode: &str| {
        let mut b = B::new(
            "drop_test",
            if mode == "use" {
                Type::Array(Box::new(Type::Int))
            } else {
                Type::Int
            },
        );
        let mut facts = array_facts(
            Type::Int,
            Some(ownership),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(3),
            }],
        );
        facts.region = None;
        let a = b.param("a", facts);
        let entry = b.f.entry;
        match mode {
            "ok" => {
                b.drop_value(entry, a);
                let zero = b.c_int(entry, 0);
                b.ret(entry, zero);
            }
            "use" => {
                b.drop_value(entry, a);
                b.ret(entry, a);
            }
            "double" => {
                b.drop_value(entry, a);
                b.drop_value(entry, a);
                let zero = b.c_int(entry, 0);
                b.ret(entry, zero);
            }
            _ => unreachable!(),
        }
        b.f
    };
    let ok = build(Ownership::Unique, "ok");
    verify(&ok).unwrap();
    let result = eval(
        &ok,
        &[EvalValue::Array(vec![
            EvalValue::Int(1),
            EvalValue::Int(2),
            EvalValue::Int(3),
        ])],
    );
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(0)));
    assert_eq!(result.counts.drops, 1);

    let used = build(Ownership::Unique, "use");
    let errors = verify(&used).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UseAfterConsume),
        "{errors:?}"
    );

    let double = build(Ownership::Unique, "double");
    let errors = verify(&double).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::UseAfterConsume),
        "{errors:?}"
    );

    let borrowed = build(Ownership::Borrowed, "ok");
    let errors = verify(&borrowed).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::ContractViolation),
        "{errors:?}"
    );
}

const BODY_FIELDS: usize = 7;
fn body_type() -> Type {
    Type::Record(vec![Type::Float; BODY_FIELDS])
}
fn body_array_layout() -> ArrayElementLayout {
    ArrayElementLayout::InlineAggregate {
        fields: vec![Repr::Scalar(Scalar::F64); BODY_FIELDS],
    }
}

fn float_array_param(b: &mut B, name: &str, ownership: Ownership) -> ValueId {
    let mut facts = array_facts(
        body_type(),
        Some(ownership),
        Some(body_array_layout()),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(5),
        }],
    );
    facts.effects = None;
    b.param(name, facts)
}

fn build_energy() -> Function {
    let mut b = B::new("nbody_energy", Type::Float);
    let bodies = float_array_param(&mut b, "bodies", Ownership::Borrowed);
    let bodies_facts = b.f.values[bodies].facts.clone();
    let mut n_facts = int_facts();
    n_facts.range = Some(IntRange::new(0, 5).unwrap());
    let n = b.param("n", n_facts);
    let entry = b.f.entry;
    let len = b.array_len(entry, bodies);

    let outer_header = b.block("outer_header");
    let outer_body = b.block("outer_body");
    let outer_exit = b.block("outer_exit");

    let mut i_outer_facts = int_facts();
    i_outer_facts.range = Some(IntRange::new(0, 5).unwrap());
    i_outer_facts.provenance = Provenance::Parameter;
    let i_outer = b.alloc("i_outer", i_outer_facts);
    let mut e_outer_facts = float_facts();
    e_outer_facts.provenance = Provenance::Parameter;
    let e_outer = b.alloc("e_outer", e_outer_facts);
    b.f.blocks[outer_header].params.extend([i_outer, e_outer]);

    let zero_i = b.c_int_range(entry, 0, 0, 0);
    let zero_f = b.c_float(entry, 0.0);
    b.br(entry, outer_header, vec![zero_i, zero_f]);

    let outer_done = b.bin(outer_header, BinaryOp::Ge, i_outer, n);
    b.cond_br(
        outer_header,
        outer_done,
        Branch::new(outer_exit, Vec::new()),
        Branch::new(outer_body, Vec::new()),
    );
    b.ret(outer_exit, e_outer);

    // Outer body: load a, compute kinetic energy, run inner loop.
    let mut cur = outer_body;
    let (pass_a, a) = b.array_get_guarded(cur, bodies, i_outer, len, &bodies_facts);
    cur = pass_a;
    let a_x = b.record_get(cur, a, 0, Type::Float);
    let a_y = b.record_get(cur, a, 1, Type::Float);
    let a_z = b.record_get(cur, a, 2, Type::Float);
    let a_vx = b.record_get(cur, a, 3, Type::Float);
    let a_vy = b.record_get(cur, a, 4, Type::Float);
    let a_vz = b.record_get(cur, a, 5, Type::Float);
    let a_mass = b.record_get(cur, a, 6, Type::Float);
    let vx2 = b.float_bin(cur, FloatOp::Mul, a_vx, a_vx);
    let vy2 = b.float_bin(cur, FloatOp::Mul, a_vy, a_vy);
    let vz2 = b.float_bin(cur, FloatOp::Mul, a_vz, a_vz);
    let vxy = b.float_bin(cur, FloatOp::Add, vx2, vy2);
    let v2 = b.float_bin(cur, FloatOp::Add, vxy, vz2);
    let half = b.c_float(cur, 0.5);
    let half_mass = b.float_bin(cur, FloatOp::Mul, half, a_mass);
    let kin_term = b.float_bin(cur, FloatOp::Mul, half_mass, v2);
    let kinetic = b.float_bin(cur, FloatOp::Add, e_outer, kin_term);
    let one_outer = b.c_int(cur, 1);
    let i_next_outer = b.bin_r(
        cur,
        BinaryOp::Add,
        i_outer,
        one_outer,
        Some(IntRange::new(1, 5).unwrap()),
    );

    let inner_header = b.block("inner_header");
    let inner_body = b.block("inner_body");
    let inner_exit = b.block("inner_exit");
    let mut j_facts = int_facts();
    j_facts.range = Some(IntRange::new(1, 5).unwrap());
    j_facts.provenance = Provenance::Parameter;
    let j = b.alloc("j", j_facts);
    let mut e_inner_facts = float_facts();
    e_inner_facts.provenance = Provenance::Parameter;
    let e_inner = b.alloc("e_inner", e_inner_facts);
    b.f.blocks[inner_header].params.extend([j, e_inner]);
    let mut j_init_facts = int_facts();
    j_init_facts.range = Some(IntRange::new(1, 5).unwrap());
    let j_init = b.alloc("j_init", j_init_facts);
    b.emit(
        cur,
        Some(j_init),
        InstOp::Binary {
            op: BinaryOp::Add,
            lhs: i_outer,
            rhs: one_outer,
        },
    );
    b.br(cur, inner_header, vec![j_init, kinetic]);

    let inner_done = b.bin(inner_header, BinaryOp::Ge, j, n);
    b.cond_br(
        inner_header,
        inner_done,
        Branch::new(inner_exit, Vec::new()),
        Branch::new(inner_body, Vec::new()),
    );
    b.br(inner_exit, outer_header, vec![i_next_outer, e_inner]);

    // Inner body: compute pairwise potential term.
    let mut icur = inner_body;
    let (pass_b, b_val) = b.array_get_guarded(icur, bodies, j, len, &bodies_facts);
    icur = pass_b;
    let b_x = b.record_get(icur, b_val, 0, Type::Float);
    let b_y = b.record_get(icur, b_val, 1, Type::Float);
    let b_z = b.record_get(icur, b_val, 2, Type::Float);
    let b_mass = b.record_get(icur, b_val, 6, Type::Float);
    let dx = b.float_bin(icur, FloatOp::Sub, a_x, b_x);
    let dy = b.float_bin(icur, FloatOp::Sub, a_y, b_y);
    let dz = b.float_bin(icur, FloatOp::Sub, a_z, b_z);
    let dx2 = b.float_bin(icur, FloatOp::Mul, dx, dx);
    let dy2 = b.float_bin(icur, FloatOp::Mul, dy, dy);
    let dz2 = b.float_bin(icur, FloatOp::Mul, dz, dz);
    let dxy = b.float_bin(icur, FloatOp::Add, dx2, dy2);
    let d2 = b.float_bin(icur, FloatOp::Add, dxy, dz2);
    let root = b.sqrt(icur, d2);
    let mm = b.float_bin(icur, FloatOp::Mul, a_mass, b_mass);
    let force = b.float_bin(icur, FloatOp::Div, mm, root);
    let new_e = b.float_bin(icur, FloatOp::Sub, e_inner, force);
    let one_inner = b.c_int(icur, 1);
    let j_next = b.bin_r(
        icur,
        BinaryOp::Add,
        j,
        one_inner,
        Some(IntRange::new(2, 5).unwrap()),
    );
    b.br(icur, inner_header, vec![j_next, new_e]);

    b.f
}

fn body_from_bits(bits: [u64; 7]) -> EvalValue {
    EvalValue::Record(
        bits.iter()
            .map(|b| EvalValue::Float(f64::from_bits(*b)))
            .collect(),
    )
}

fn initial_bodies() -> EvalValue {
    EvalValue::Array(vec![
        body_from_bits([
            0x0000000000000000,
            0x0000000000000000,
            0x0000000000000000,
            0xbf3967e9a7e105b1,
            0xbf6ad4ecfe5089fb,
            0x3ef919331f0b8a71,
            0x4043bd3cc9be45de,
        ]),
        body_from_bits([
            0x40135da0343cd92c,
            0xbff290abc01fdb7c,
            0xbfba86f96c25ebf0,
            0x3fe367069b93ccbc,
            0x40067ef2f57d949b,
            0xbf99d2d79a5a0715,
            0x3fa34c95d9ab33d8,
        ]),
        body_from_bits([
            0x4020afcdc332ca67,
            0x40107fcb31de01b0,
            0xbfd9d353e1eb467c,
            0xbff02c21b8876c58,
            0x3ffd35e9bf1f8f13,
            0x3f813c485f1123b4,
            0x3f871d490d07c637,
        ]),
        body_from_bits([
            0x4029c9eacea7d9cf,
            0xc02e38e8d626667e,
            0xbfcc9557be257da0,
            0x3ff1531ca9911bef,
            0x3febcc7f3e54bbc5,
            0xbf862f6bfaf23e7c,
            0x3f5c3dd29cf41eb3,
        ]),
        body_from_bits([
            0x402ec267a905572a,
            0xc039eb5833c8a220,
            0x3fc6f1f393abe540,
            0x3fef54b61659bc4a,
            0x3fe307c631c4fba3,
            0xbfa1cb88587665f6,
            0x3f60a8f3531799ac,
        ]),
    ])
}

#[test]
fn nbody_energy_model_matches_c_baseline() {
    let f = build_energy();
    verify(&f).unwrap();
    let result = eval(&f, &[initial_bodies(), EvalValue::Int(5)]);
    let Outcome::Returned(EvalValue::Float(energy)) = result.outcome else {
        panic!("unexpected outcome: {:?}", result.outcome);
    };
    assert_eq!(energy.to_bits(), 0xbfc5a441459acfc8);
    assert_eq!((energy * 1e9).round() as i64, -169075164);
    assert_eq!(result.counts.array_get, 15);
    assert_eq!(result.counts.bounds_guards, 15);
    assert!(result.counts.float_ops > 0);
    println!("nbody energy counts: {}", result.counts.summary());
}

fn body_record_facts(repr: Repr) -> Facts {
    let mut f = base_facts(body_type(), repr);
    f.effects = None;
    f.defects = None;
    f
}

fn build_positions() -> Function {
    let mut b = B::new("nbody_positions", Type::Array(Box::new(body_type())));
    let bodies = float_array_param(&mut b, "bodies", Ownership::Shared);
    let mut n_facts = int_facts();
    n_facts.range = Some(IntRange::new(0, 5).unwrap());
    let n = b.param("n", n_facts);
    let dt = b.param("dt", float_facts());
    let entry = b.f.entry;
    let len = b.array_len(entry, bodies);

    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    let mut arr_param_facts = array_facts(
        body_type(),
        Some(Ownership::Owned),
        Some(body_array_layout()),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(5),
        }],
    );
    arr_param_facts.effects = None;
    arr_param_facts.defects = None;
    arr_param_facts.provenance = Provenance::Parameter;
    let arr_param = b.alloc("arr", arr_param_facts.clone());
    let mut i_facts = int_facts();
    i_facts.range = Some(IntRange::new(0, 5).unwrap());
    i_facts.provenance = Provenance::Parameter;
    let i_param = b.alloc("i", i_facts);
    b.f.blocks[header].params.extend([arr_param, i_param]);
    let zero = b.c_int_range(entry, 0, 0, 0);
    b.br(entry, header, vec![bodies, zero]);

    let done = b.bin(header, BinaryOp::Ge, i_param, n);
    b.cond_br(
        header,
        done,
        Branch::new(exit, Vec::new()),
        Branch::new(body, Vec::new()),
    );
    b.ret(exit, arr_param);

    let mut cur = body;
    let (pass, a) = b.array_get_guarded(cur, arr_param, i_param, len, &arr_param_facts);
    cur = pass;
    let ax = b.record_get(cur, a, 0, Type::Float);
    let ay = b.record_get(cur, a, 1, Type::Float);
    let az = b.record_get(cur, a, 2, Type::Float);
    let avx = b.record_get(cur, a, 3, Type::Float);
    let avy = b.record_get(cur, a, 4, Type::Float);
    let avz = b.record_get(cur, a, 5, Type::Float);
    let amass = b.record_get(cur, a, 6, Type::Float);
    let dvx = b.float_bin(cur, FloatOp::Mul, dt, avx);
    let dvy = b.float_bin(cur, FloatOp::Mul, dt, avy);
    let dvz = b.float_bin(cur, FloatOp::Mul, dt, avz);
    let nx = b.float_bin(cur, FloatOp::Add, ax, dvx);
    let ny = b.float_bin(cur, FloatOp::Add, ay, dvy);
    let nz = b.float_bin(cur, FloatOp::Add, az, dvz);
    let moved = b.record_new(
        cur,
        vec![nx, ny, nz, avx, avy, avz, amass],
        vec![Type::Float; BODY_FIELDS],
        Repr::InlineAggregate,
    );
    let (merge, arr_next) = b.array_set_cow(cur, arr_param, i_param, moved, len, &arr_param_facts);
    let one = b.c_int(merge, 1);
    let i_next = b.bin_r(
        merge,
        BinaryOp::Add,
        i_param,
        one,
        Some(IntRange::new(1, 5).unwrap()),
    );
    b.br(merge, header, vec![arr_next, i_next]);
    b.f
}

fn build_attract() -> Function {
    let mut b = B::new("nbody_attract", Type::Array(Box::new(body_type())));
    let bodies = float_array_param(&mut b, "bodies", Ownership::Shared);
    let mut n_facts = int_facts();
    n_facts.range = Some(IntRange::new(0, 5).unwrap());
    let n = b.param("n", n_facts);
    let dt = b.param("dt", float_facts());
    let entry = b.f.entry;
    let len = b.array_len(entry, bodies);
    let mut outer_arr_facts = array_facts(
        body_type(),
        Some(Ownership::Owned),
        Some(body_array_layout()),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(5),
        }],
    );
    outer_arr_facts.effects = None;
    outer_arr_facts.defects = None;
    outer_arr_facts.provenance = Provenance::Parameter;

    let outer_header = b.block("outer_header");
    let outer_body = b.block("outer_body");
    let outer_exit = b.block("outer_exit");
    let outer_arr = b.alloc("outer_arr", outer_arr_facts.clone());
    let mut oi_facts = int_facts();
    oi_facts.range = Some(IntRange::new(0, 5).unwrap());
    oi_facts.provenance = Provenance::Parameter;
    let oi = b.alloc("oi", oi_facts);
    b.f.blocks[outer_header].params.extend([outer_arr, oi]);
    let zero = b.c_int_range(entry, 0, 0, 0);
    b.br(entry, outer_header, vec![bodies, zero]);
    let outer_done = b.bin(outer_header, BinaryOp::Ge, oi, n);
    b.cond_br(
        outer_header,
        outer_done,
        Branch::new(outer_exit, Vec::new()),
        Branch::new(outer_body, Vec::new()),
    );
    b.ret(outer_exit, outer_arr);

    let (pass_a, a_val) = b.array_get_guarded(outer_body, outer_arr, oi, len, &outer_arr_facts);
    let one_outer = b.c_int(pass_a, 1);
    let i_plus = b.bin_r(
        pass_a,
        BinaryOp::Add,
        oi,
        one_outer,
        Some(IntRange::new(1, 5).unwrap()),
    );
    let inner_header = b.block("inner_header");
    let inner_body = b.block("inner_body");
    let inner_exit = b.block("inner_exit");
    let mut inner_arr_facts = array_facts(
        body_type(),
        Some(Ownership::Owned),
        Some(body_array_layout()),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(5),
        }],
    );
    inner_arr_facts.effects = None;
    inner_arr_facts.defects = None;
    inner_arr_facts.provenance = Provenance::Parameter;
    let inner_arr = b.alloc("inner_arr", inner_arr_facts.clone());
    let a_param = b.alloc("a_param", body_record_facts(Repr::InlineAggregate));
    b.f.values[a_param].facts.provenance = Provenance::Parameter;
    let mut j_facts = int_facts();
    j_facts.range = Some(IntRange::new(1, 5).unwrap());
    j_facts.provenance = Provenance::Parameter;
    let j = b.alloc("j", j_facts);
    b.f.blocks[inner_header]
        .params
        .extend([inner_arr, a_param, j]);
    b.br(pass_a, inner_header, vec![outer_arr, a_val, i_plus]);

    let inner_done = b.bin(inner_header, BinaryOp::Ge, j, n);
    b.cond_br(
        inner_header,
        inner_done,
        Branch::new(inner_exit, Vec::new()),
        Branch::new(inner_body, Vec::new()),
    );
    let (final_merge, final_arr) =
        b.array_set_cow(inner_exit, inner_arr, oi, a_param, len, &inner_arr_facts);
    b.br(final_merge, outer_header, vec![final_arr, i_plus]);

    let mut cur = inner_body;
    let (pass_b, b_val) = b.array_get_guarded(cur, inner_arr, j, len, &inner_arr_facts);
    cur = pass_b;
    let ax = b.record_get(cur, a_param, 0, Type::Float);
    let ay = b.record_get(cur, a_param, 1, Type::Float);
    let az = b.record_get(cur, a_param, 2, Type::Float);
    let avx = b.record_get(cur, a_param, 3, Type::Float);
    let avy = b.record_get(cur, a_param, 4, Type::Float);
    let avz = b.record_get(cur, a_param, 5, Type::Float);
    let amass = b.record_get(cur, a_param, 6, Type::Float);
    let bx = b.record_get(cur, b_val, 0, Type::Float);
    let by = b.record_get(cur, b_val, 1, Type::Float);
    let bz = b.record_get(cur, b_val, 2, Type::Float);
    let bvx = b.record_get(cur, b_val, 3, Type::Float);
    let bvy = b.record_get(cur, b_val, 4, Type::Float);
    let bvz = b.record_get(cur, b_val, 5, Type::Float);
    let bmass = b.record_get(cur, b_val, 6, Type::Float);
    let dx = b.float_bin(cur, FloatOp::Sub, ax, bx);
    let dy = b.float_bin(cur, FloatOp::Sub, ay, by);
    let dz = b.float_bin(cur, FloatOp::Sub, az, bz);
    let dx2 = b.float_bin(cur, FloatOp::Mul, dx, dx);
    let dy2 = b.float_bin(cur, FloatOp::Mul, dy, dy);
    let dz2 = b.float_bin(cur, FloatOp::Mul, dz, dz);
    let dxy = b.float_bin(cur, FloatOp::Add, dx2, dy2);
    let d2 = b.float_bin(cur, FloatOp::Add, dxy, dz2);
    let root = b.sqrt(cur, d2);
    let denom = b.float_bin(cur, FloatOp::Mul, d2, root);
    let mag = b.float_bin(cur, FloatOp::Div, dt, denom);
    let am = b.float_bin(cur, FloatOp::Mul, amass, mag);
    let bm = b.float_bin(cur, FloatOp::Mul, bmass, mag);
    let b_dx = b.float_bin(cur, FloatOp::Mul, dx, am);
    let b_dy = b.float_bin(cur, FloatOp::Mul, dy, am);
    let b_dz = b.float_bin(cur, FloatOp::Mul, dz, am);
    let nvx = b.float_bin(cur, FloatOp::Add, bvx, b_dx);
    let nvy = b.float_bin(cur, FloatOp::Add, bvy, b_dy);
    let nvz = b.float_bin(cur, FloatOp::Add, bvz, b_dz);
    let moved = b.record_new(
        cur,
        vec![bx, by, bz, nvx, nvy, nvz, bmass],
        vec![Type::Float; BODY_FIELDS],
        Repr::InlineAggregate,
    );
    let a_dx = b.float_bin(cur, FloatOp::Mul, dx, bm);
    let a_dy = b.float_bin(cur, FloatOp::Mul, dy, bm);
    let a_dz = b.float_bin(cur, FloatOp::Mul, dz, bm);
    let navx = b.float_bin(cur, FloatOp::Sub, avx, a_dx);
    let navy = b.float_bin(cur, FloatOp::Sub, avy, a_dy);
    let navz = b.float_bin(cur, FloatOp::Sub, avz, a_dz);
    let next_a = b.record_new(
        cur,
        vec![ax, ay, az, navx, navy, navz, amass],
        vec![Type::Float; BODY_FIELDS],
        Repr::InlineAggregate,
    );
    let (merge, arr_next) = b.array_set_cow(cur, inner_arr, j, moved, len, &inner_arr_facts);
    let one_inner = b.c_int(merge, 1);
    let j_next = b.bin_r(
        merge,
        BinaryOp::Add,
        j,
        one_inner,
        Some(IntRange::new(2, 5).unwrap()),
    );
    b.br(merge, inner_header, vec![arr_next, next_a, j_next]);
    b.f
}

#[test]
fn nbody_simulate_step_models_match_c_baseline() {
    let attract = build_attract();
    verify(&attract).unwrap();
    let positions = build_positions();
    verify(&positions).unwrap();
    let energy = build_energy();
    verify(&energy).unwrap();

    let mut bodies = initial_bodies();
    for step in 1..=2 {
        let a = eval(
            &attract,
            &[bodies, EvalValue::Int(5), EvalValue::Float(0.01)],
        );
        assert!(a.counts.bounds_guards > 0);
        let Outcome::Returned(bodies_after_attract) = a.outcome else {
            panic!("attract failed: {:?}", a.outcome);
        };
        let p = eval(
            &positions,
            &[
                bodies_after_attract,
                EvalValue::Int(5),
                EvalValue::Float(0.01),
            ],
        );
        let Outcome::Returned(bodies_after_positions) = p.outcome else {
            panic!("positions failed: {:?}", p.outcome);
        };
        bodies = bodies_after_positions;
        let e = eval(&energy, &[bodies.clone(), EvalValue::Int(5)]);
        let Outcome::Returned(EvalValue::Float(v)) = e.outcome else {
            panic!("energy failed: {:?}", e.outcome);
        };
        let expected = if step == 1 {
            0xbfc5a43f830e2430u64
        } else {
            0xbfc5a43dbe5b5e1au64
        };
        assert_eq!(
            v.to_bits(),
            expected,
            "step {step} energy bits differ: {:#x}",
            v.to_bits()
        );
        assert_eq!(
            (v * 1e9).round() as i64,
            if step == 1 { -169074954 } else { -169074743 }
        );
        println!(
            "nbody step {step}: attract={} positions={} energy={}",
            a.counts.summary(),
            p.counts.summary(),
            e.counts.summary()
        );
    }
}

impl B {
    fn block_param(&mut self, block: BlockId, base: &str, mut facts: Facts) -> ValueId {
        facts.provenance = Provenance::Parameter;
        facts.effects = None;
        facts.defects = None;
        let v = self.alloc(base, facts);
        self.f.blocks[block].params.push(v);
        v
    }

    fn loop_array_facts(n: ValueId) -> Facts {
        let mut f = array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Int(n),
            }],
        );
        f.effects = None;
        f.defects = None;
        f
    }
}

fn build_fannkuch() -> Function {
    let pair_ty = Type::Record(vec![Type::Int, Type::Int]);
    let mut b = B::new("fannkuch_run", pair_ty);
    let mut n_facts = int_facts();
    n_facts.range = Some(IntRange::new(1, 7).unwrap());
    let n = b.param("n", n_facts);
    let mut p1_facts = B::loop_array_facts(n);
    p1_facts.provenance = Provenance::Parameter;
    let perm1 = b.param("perm1", p1_facts);

    let entry = b.f.entry;
    let zero = b.c_int_range(entry, 0, 0, 0);
    let one = b.c_int(entry, 1);
    let true_val = b.c_bool(entry, true);
    let len = b.array_len(entry, perm1);
    let perm = b.array_repeat(entry, zero, n, Type::Int, ArrayElementLayout::Word);
    let count = b.array_repeat(entry, zero, n, Type::Int, ArrayElementLayout::Word);

    // Outer loop header.
    let outer_header = b.block("outer_header");
    let outer_body = b.block("outer_body");
    let p1 = b.block_param(outer_header, "p1", B::loop_array_facts(n));
    let per = b.block_param(outer_header, "per", B::loop_array_facts(n));
    let cnt = b.block_param(outer_header, "cnt", B::loop_array_facts(n));
    let r = b.block_param(outer_header, "r", int_facts());
    let sum = b.block_param(outer_header, "sum", int_facts());
    let max = b.block_param(outer_header, "max", int_facts());
    let even = b.block_param(outer_header, "even", bool_facts());
    b.br(
        entry,
        outer_header,
        vec![perm1, perm, count, n, zero, zero, true_val],
    );
    b.br(outer_header, outer_body, Vec::new());

    // Refill loop: while r != 1 { count[r - 1] = r; r -= 1; }
    let refill_header = b.block("refill_header");
    let refill_step = b.block("refill_step");
    let refill_done = b.block("refill_done");
    let cnt_r = b.block_param(refill_header, "cnt_r", B::loop_array_facts(n));
    let r_r = b.block_param(refill_header, "r_r", int_facts());
    b.br(outer_body, refill_header, vec![cnt, r]);
    let r_is_one = b.bin(refill_header, BinaryOp::Eq, r_r, one);
    b.cond_br(
        refill_header,
        r_is_one,
        Branch::new(refill_done, Vec::new()),
        Branch::new(refill_step, Vec::new()),
    );
    let r_minus = b.bin(refill_step, BinaryOp::Sub, r_r, one);
    let (cnt_set_pass, cnt_after_refill) = b.array_set_unique_guarded(
        refill_step,
        cnt_r,
        r_minus,
        r_r,
        len,
        &B::loop_array_facts(n),
    );
    let r_next_refill = b.bin(cnt_set_pass, BinaryOp::Sub, r_r, one);
    b.br(
        cnt_set_pass,
        refill_header,
        vec![cnt_after_refill, r_next_refill],
    );

    // Copy perm1 to perm: while i < n { perm[i] = perm1[i]; i += 1; }
    let copy_check = b.block("copy_check");
    let copy_step = b.block("copy_step");
    let per_c = b.block_param(copy_check, "per_c", B::loop_array_facts(n));
    let i_c = b.block_param(copy_check, "i_c", int_facts());
    b.br(refill_done, copy_check, vec![per, zero]);
    let copy_done_cond = b.bin(copy_check, BinaryOp::Ge, i_c, n);

    // Flip/count_flips loop: read perm[0]; while nonzero reverse perm[0..=k].
    let flip_check = b.block("flip_check");
    let flip_body = b.block("flip_body");
    let flip_done = b.block("flip_done");
    let per_f = b.block_param(flip_check, "per_f", B::loop_array_facts(n));
    let flips_f = b.block_param(flip_check, "flips_f", int_facts());
    b.cond_br(
        copy_check,
        copy_done_cond,
        Branch::new(flip_check, vec![per_c, zero]),
        Branch::new(copy_step, Vec::new()),
    );
    let (pass_copy, copied_elem) =
        b.array_get_guarded(copy_step, p1, i_c, len, &B::loop_array_facts(n));
    let (copy_set_pass, per_next) = b.array_set_unique_guarded(
        pass_copy,
        per_c,
        i_c,
        copied_elem,
        len,
        &B::loop_array_facts(n),
    );
    let i_c_next = b.bin(copy_set_pass, BinaryOp::Add, i_c, one);
    b.br(copy_set_pass, copy_check, vec![per_next, i_c_next]);

    let (pass_k, k) = b.array_get_guarded(flip_check, per_f, zero, len, &B::loop_array_facts(n));
    let k_is_zero = b.bin(pass_k, BinaryOp::Eq, k, zero);
    b.cond_br(
        pass_k,
        k_is_zero,
        Branch::new(flip_done, Vec::new()),
        Branch::new(flip_body, Vec::new()),
    );

    // Reverse loop: while lo < hi { swap perm[lo], perm[hi]; lo++; hi--; }
    let rev_check = b.block("rev_check");
    let rev_body = b.block("rev_body");
    let rev_done = b.block("rev_done");
    let per_r = b.block_param(rev_check, "per_r", B::loop_array_facts(n));
    let lo = b.block_param(rev_check, "lo", int_facts());
    let hi = b.block_param(rev_check, "hi", int_facts());
    b.br(flip_body, rev_check, vec![per_f, zero, k]);
    let lo_ge_hi = b.bin(rev_check, BinaryOp::Ge, lo, hi);
    b.cond_br(
        rev_check,
        lo_ge_hi,
        Branch::new(rev_done, Vec::new()),
        Branch::new(rev_body, Vec::new()),
    );
    let (pass_x, x_val) = b.array_get_guarded(rev_body, per_r, lo, len, &B::loop_array_facts(n));
    let (pass_y, y_val) = b.array_get_guarded(pass_x, per_r, hi, len, &B::loop_array_facts(n));
    let (pass_set1, per1) =
        b.array_set_unique_guarded(pass_y, per_r, lo, y_val, len, &B::loop_array_facts(n));
    let per1_facts = b.f.values[per1].facts.clone();
    let (pass_set2, per2) =
        b.array_set_unique_guarded(pass_set1, per1, hi, x_val, len, &per1_facts);
    let lo_next = b.bin(pass_set2, BinaryOp::Add, lo, one);
    let hi_next = b.bin(pass_set2, BinaryOp::Sub, hi, one);
    b.br(pass_set2, rev_check, vec![per2, lo_next, hi_next]);

    let flips_next = b.bin(rev_done, BinaryOp::Add, flips_f, one);
    b.br(rev_done, flip_check, vec![per_r, flips_next]);

    // Update max and alternating sum after a permutation's flips.
    let max_then = b.block("max_then");
    let max_else = b.block("max_else");
    let max_join = b.block("max_join");
    let max_new = b.block_param(max_join, "max_new", int_facts());
    let gt = b.bin(flip_done, BinaryOp::Gt, flips_f, max);
    b.cond_br(
        flip_done,
        gt,
        Branch::new(max_then, Vec::new()),
        Branch::new(max_else, Vec::new()),
    );
    b.br(max_then, max_join, vec![flips_f]);
    b.br(max_else, max_join, vec![max]);

    let sum_then = b.block("sum_then");
    let sum_else = b.block("sum_else");
    let sum_join = b.block("sum_join");
    let sum_new = b.block_param(sum_join, "sum_new", int_facts());
    b.cond_br(
        max_join,
        even,
        Branch::new(sum_then, Vec::new()),
        Branch::new(sum_else, Vec::new()),
    );
    let sum_plus = b.bin(sum_then, BinaryOp::Add, sum, flips_f);
    b.br(sum_then, sum_join, vec![sum_plus]);
    let sum_minus = b.bin(sum_else, BinaryOp::Sub, sum, flips_f);
    b.br(sum_else, sum_join, vec![sum_minus]);

    let even_next = b.unary(sum_join, UnaryOp::Not, even);

    // Next permutation loop.
    let next_check = b.block("next_check");
    let next_body = b.block("next_body");
    let done = b.block("done");
    let p1_n = b.block_param(next_check, "p1_n", B::loop_array_facts(n));
    let cnt_n = b.block_param(next_check, "cnt_n", B::loop_array_facts(n));
    let r_n = b.block_param(next_check, "r_n", int_facts());
    b.br(sum_join, next_check, vec![p1, cnt_r, r_r]);
    let r_is_n = b.bin(next_check, BinaryOp::Eq, r_n, n);
    b.cond_br(
        next_check,
        r_is_n,
        Branch::new(done, Vec::new()),
        Branch::new(next_body, Vec::new()),
    );
    let final_pair = b.record_new(
        done,
        vec![sum_new, max_new],
        vec![Type::Int, Type::Int],
        Repr::InlineAggregate,
    );
    b.ret(done, final_pair);

    let (pass_first, first) =
        b.array_get_guarded(next_body, p1_n, zero, len, &B::loop_array_facts(n));

    let shift_check = b.block("shift_check");
    let shift_body = b.block("shift_body");
    let shift_done = b.block("shift_done");
    let p1_s = b.block_param(shift_check, "p1_s", B::loop_array_facts(n));
    let i_s = b.block_param(shift_check, "i_s", int_facts());
    b.br(pass_first, shift_check, vec![p1_n, zero]);
    let i_ge_r = b.bin(shift_check, BinaryOp::Ge, i_s, r_n);
    b.cond_br(
        shift_check,
        i_ge_r,
        Branch::new(shift_done, Vec::new()),
        Branch::new(shift_body, Vec::new()),
    );
    let i_s_plus = b.bin(shift_body, BinaryOp::Add, i_s, one);
    let (pass_shift_read, shifted_val) =
        b.array_get_guarded(shift_body, p1_s, i_s_plus, len, &B::loop_array_facts(n));
    let (shift_set_pass, p1_next) = b.array_set_unique_guarded(
        pass_shift_read,
        p1_s,
        i_s,
        shifted_val,
        len,
        &B::loop_array_facts(n),
    );
    b.br(shift_set_pass, shift_check, vec![p1_next, i_s_plus]);

    let (pass_rot, p1_rot) =
        b.array_set_unique_guarded(shift_done, p1_s, r_n, first, len, &B::loop_array_facts(n));
    let (pass_c, c_val) = b.array_get_guarded(pass_rot, cnt_n, r_n, len, &B::loop_array_facts(n));
    let c_next = b.bin(pass_c, BinaryOp::Sub, c_val, one);
    let (pass_cnt, cnt_rot) =
        b.array_set_unique_guarded(pass_c, cnt_n, r_n, c_next, len, &B::loop_array_facts(n));
    let c_positive = b.bin(pass_cnt, BinaryOp::Gt, c_next, zero);
    let r_inc = b.bin(pass_cnt, BinaryOp::Add, r_n, one);
    b.cond_br(
        pass_cnt,
        c_positive,
        Branch::new(
            outer_header,
            vec![p1_rot, per_f, cnt_rot, r_n, sum_new, max_new, even_next],
        ),
        Branch::new(next_check, vec![p1_rot, cnt_rot, r_inc]),
    );

    b.f
}

#[test]
fn fannkuch_model_matches_c_baseline_n5_and_n7() {
    let f = build_fannkuch();
    verify(&f).unwrap();
    for (n, expected_sum, expected_max) in [(5i32, 11i32, 7i32), (7, 228, 16)] {
        let perm1 = EvalValue::Array((0..n).map(EvalValue::Int).collect());
        let result = eval(&f, &[EvalValue::Int(n), perm1]);
        let Outcome::Returned(EvalValue::Record(fields)) = result.outcome else {
            panic!("fannkuch n={n} failed: {:?}", result.outcome);
        };
        assert_eq!(
            fields,
            vec![EvalValue::Int(expected_sum), EvalValue::Int(expected_max)]
        );
        assert!(result.counts.bounds_guards > 0);
        assert!(result.counts.array_set_unique > 0);
        println!("fannkuch n={n}: {}", result.counts.summary());
    }
}

fn build_sum_loop(use_proven: bool) -> Function {
    let mut b = B::new(
        if use_proven {
            "sum_proven"
        } else {
            "sum_guarded"
        },
        Type::Int,
    );
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Borrowed),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(8),
            }],
        ),
    );
    let n = b.param("n", {
        let mut f = int_facts();
        f.range = Some(IntRange::new(0, 7).unwrap());
        f
    });
    let entry = b.f.entry;
    let len = if use_proven {
        None
    } else {
        Some(b.array_len(entry, a))
    };
    let header = b.block("header");
    let body = b.block("body");
    let exit = b.block("exit");
    let mut i_facts = int_facts();
    i_facts.range = Some(IntRange::new(0, 7).unwrap());
    let i = b.block_param(header, "i", i_facts);
    let acc = b.block_param(header, "acc", int_facts());
    let zero = b.c_int_range(entry, 0, 0, 0);
    b.br(entry, header, vec![zero, zero]);
    let done = b.bin(header, BinaryOp::Ge, i, n);
    b.cond_br(
        header,
        done,
        Branch::new(exit, Vec::new()),
        Branch::new(body, Vec::new()),
    );
    b.ret(exit, acc);

    let mut cur = body;
    let value = if use_proven {
        let a_facts = b.f.values[a].facts.clone();
        b.array_get_proven(cur, a, i, &a_facts)
    } else {
        let len = len.unwrap();
        let a_facts = b.f.values[a].facts.clone();
        let (pass, value) = b.array_get_guarded(cur, a, i, len, &a_facts);
        cur = pass;
        value
    };
    let acc_next = b.bin(cur, BinaryOp::Add, acc, value);
    let one = b.c_int(cur, 1);
    let i_next = b.bin_r(
        cur,
        BinaryOp::Add,
        i,
        one,
        Some(IntRange::new(1, 7).unwrap()),
    );
    b.br(cur, header, vec![i_next, acc_next]);
    b.f
}

#[test]
fn pre_post_bounds_guard_removal_counts() {
    let guarded = build_sum_loop(false);
    verify(&guarded).unwrap();
    let proven = build_sum_loop(true);
    verify(&proven).unwrap();
    let array = EvalValue::Array((1..=8).map(EvalValue::Int).collect());
    let args = [array, EvalValue::Int(7)];
    let pre = eval(&guarded, &args);
    let post = eval(&proven, &args);
    assert_eq!(pre.outcome, Outcome::Returned(EvalValue::Int(28)));
    assert_eq!(post.outcome, Outcome::Returned(EvalValue::Int(28)));
    assert_eq!(pre.counts.bounds_guards, 7);
    assert_eq!(pre.counts.array_get, 7);
    assert_eq!(pre.counts.array_get_proven, 0);
    assert_eq!(post.counts.bounds_guards, 0);
    assert_eq!(post.counts.array_get, 0);
    assert_eq!(post.counts.array_get_proven, 7);
    assert!(pre.counts.instructions > post.counts.instructions);
    println!("pre  bounds-guarded: {}", pre.counts.summary());
    println!("post fact-proven:    {}", post.counts.summary());
}

#[test]
fn rejects_unproved_proven_array_get() {
    let build = |index_range: Option<IntRange>, size: u64| {
        let mut b = B::new("bad_proven", Type::Int);
        let a = b.param(
            "a",
            array_facts(
                Type::Int,
                Some(Ownership::Borrowed),
                Some(ArrayElementLayout::Word),
                vec![SizeFact {
                    relation: SizeRelation::Equal,
                    other: SizeTerm::Const(size),
                }],
            ),
        );
        let mut idx_facts = int_facts();
        idx_facts.range = index_range;
        let idx = b.param("idx", idx_facts);
        let entry = b.f.entry;
        let a_facts = b.f.values[a].facts.clone();
        let v = b.array_get_proven(entry, a, idx, &a_facts);
        b.ret(entry, v);
        b.f
    };
    verify(&build(Some(IntRange::new(0, 2).unwrap()), 3)).unwrap();
    let errors = verify(&build(None, 8)).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidBoundsProof),
        "{errors:?}"
    );
    let errors = verify(&build(Some(IntRange::new(0, 2).unwrap()), 2)).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidBoundsProof),
        "{errors:?}"
    );
    let huge = IntRange {
        lo: 0,
        hi: i128::MAX,
    };
    let errors = verify(&build(Some(huge), 8)).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidBoundsProof),
        "{errors:?}"
    );
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::InvalidRange),
        "{errors:?}"
    );
}

#[test]
fn arrays_from_list_float_elements_and_repeat_edge_lengths() {
    let mut b = B::new("float_array", Type::Float);
    let entry = b.f.entry;
    let one = b.c_float(entry, 1.0);
    let neg_zero = b.c_float(entry, -0.0);
    let three = b.c_float(entry, 3.5);
    let arr = b.array_from_list(
        entry,
        vec![one, neg_zero, three],
        Type::Float,
        ArrayElementLayout::Word,
    );
    let a_facts = b.f.values[arr].facts.clone();
    let len = b.array_len(entry, arr);
    let idx = b.c_int(entry, 1);
    let (pass, value) = b.array_get_guarded(entry, arr, idx, len, &a_facts);
    b.ret(pass, value);
    verify(&b.f).unwrap();
    let result = eval(&b.f, &[]);
    let Outcome::Returned(EvalValue::Float(v)) = result.outcome else {
        panic!("unexpected: {:?}", result.outcome);
    };
    assert_eq!(v.to_bits(), (-0.0f64).to_bits());
    assert_eq!(result.counts.array_alloc, 1);
    assert_eq!(result.counts.bounds_guards, 1);

    let mut b = B::new("repeat_empty", Type::Int);
    let entry = b.f.entry;
    let value = b.c_int(entry, 0);
    let len = b.c_int(entry, -2);
    let arr = b.array_repeat(entry, value, len, Type::Int, ArrayElementLayout::Word);
    let actual_len = b.array_len(entry, arr);
    b.ret(entry, actual_len);
    verify(&b.f).unwrap();
    let result = eval(&b.f, &[]);
    assert_eq!(result.outcome, Outcome::Returned(EvalValue::Int(0)));
}

#[test]
fn rejects_unproved_array_set_unique_and_contract_mismatches() {
    // ArraySetUnique without a static Unique fact or uniqueness guard is rejected.
    let mut b = B::new("bad_set", Type::Array(Box::new(Type::Int)));
    let mut a_facts = array_facts(
        Type::Int,
        Some(Ownership::Shared),
        Some(ArrayElementLayout::Word),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(3),
        }],
    );
    a_facts.effects = None;
    let a = b.param("a", a_facts.clone());
    let idx = b.param("idx", int_facts());
    let val = b.param("val", int_facts());
    let entry = b.f.entry;
    let len = b.array_len(entry, a);
    let in_bounds = b.bounds_cond(entry, len, idx);
    let defect = b.defect_block("oob", DefectKind::IndexOutOfBounds);
    let pass = b.block("pass");
    b.guard_br(
        entry,
        in_bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let result_facts = b.array_set_result_facts(&a_facts, false);
    let result = b.alloc("set", result_facts);
    b.emit(
        pass,
        Some(result),
        InstOp::ArraySetUnique {
            array: a,
            index: idx,
            value: val,
            bounds_guard: in_bounds,
            unique_guard: None,
        },
    );
    b.ret(pass, result);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::ContractViolation),
        "{errors:?}"
    );

    // A contract effect omitted from the value's effects row is rejected.
    let mut b = B::new("bad_effect_row", Type::Array(Box::new(Type::Int)));
    let mut a_facts = array_facts(
        Type::Int,
        Some(Ownership::Unique),
        Some(ArrayElementLayout::Word),
        Vec::new(),
    );
    a_facts.effects = None;
    let a = b.param("a", a_facts.clone());
    let idx = b.param("idx", int_facts());
    let val = b.param("val", int_facts());
    let entry = b.f.entry;
    let len = b.array_len(entry, a);
    let in_bounds = b.bounds_cond(entry, len, idx);
    let defect = b.defect_block("oob2", DefectKind::IndexOutOfBounds);
    let pass = b.block("pass2");
    b.guard_br(
        entry,
        in_bounds,
        Branch::new(pass, Vec::new()),
        Branch::new(defect, Vec::new()),
    );
    let mut result_facts = b.array_set_result_facts(&a_facts, false);
    result_facts.effects = Some(Row::pure());
    let result = b.alloc("set2", result_facts);
    b.emit(
        pass,
        Some(result),
        InstOp::ArraySetUnique {
            array: a,
            index: idx,
            value: val,
            bounds_guard: in_bounds,
            unique_guard: None,
        },
    );
    b.ret(pass, result);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::ContractViolation),
        "{errors:?}"
    );
}

#[test]
fn eval_reports_fail_and_step_limit() {
    let mut b = B::new("fail_fn", Type::Int);
    let err = b.param("err", {
        let mut f = base_facts(Type::Error, Repr::Ref);
        f.ownership = Some(Ownership::Borrowed);
        f
    });
    let entry = b.f.entry;
    let token = b.token();
    b.term(
        entry,
        Terminator::Fail {
            error: err,
            order: token,
        },
    );
    verify(&b.f).unwrap();
    let result = eval(&b.f, &[EvalValue::Error("boom".into())]);
    assert_eq!(
        result.outcome,
        Outcome::Failed {
            error: EvalValue::Error("boom".into()),
            order: token,
        }
    );

    let mut b = B::new("spin", Type::Int);
    let entry = b.f.entry;
    b.br(entry, entry, Vec::new());
    verify(&b.f).unwrap();
    let result = eval_with_limit(&b.f, &[], 25);
    assert_eq!(result.outcome, Outcome::StepLimit);
    assert_eq!(result.steps, 26);
}

#[test]
fn rejects_ints_outside_i32_and_checks_defensive_defect_counting() {
    let mut b = B::new("bad_const", Type::Int);
    let entry = b.f.entry;
    let v = b.alloc("c", int_facts());
    b.emit(
        entry,
        Some(v),
        InstOp::Const(Const::Int(i64::from(i32::MAX) + 1)),
    );
    b.ret(entry, v);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors.iter().any(|e| e.kind == ErrorKind::InvalidConstant),
        "{errors:?}"
    );

    // A fact-proven access still checks at run time; the defensive defect has no IR order
    // token but is counted.
    let mut b = B::new("proven_runtime_defect", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Borrowed),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(3),
            }],
        ),
    );
    let mut idx_facts = int_facts();
    idx_facts.range = Some(IntRange::new(0, 2).unwrap());
    let idx = b.param("idx", idx_facts);
    let entry = b.f.entry;
    let a_facts = b.f.values[a].facts.clone();
    let value = b.array_get_proven(entry, a, idx, &a_facts);
    b.ret(entry, value);
    verify(&b.f).unwrap();
    let result = eval(
        &b.f,
        &[
            EvalValue::Array(vec![
                EvalValue::Int(4),
                EvalValue::Int(5),
                EvalValue::Int(6),
            ]),
            EvalValue::Int(5),
        ],
    );
    assert!(matches!(
        result.outcome,
        Outcome::Defect {
            kind: DefectKind::IndexOutOfBounds,
            order: None,
            ..
        }
    ));
    assert_eq!(result.counts.defects_raised, 1);
}

#[test]
fn array_get_checks_layout_and_nested_array_elements() {
    let build_float_get = |proven: bool| {
        let mut b = B::new("float_get_bad_layout", Type::Float);
        let a = b.param(
            "a",
            array_facts(
                Type::Float,
                Some(Ownership::Borrowed),
                Some(ArrayElementLayout::Word),
                vec![SizeFact {
                    relation: SizeRelation::Equal,
                    other: SizeTerm::Const(3),
                }],
            ),
        );
        let entry = b.f.entry;
        let op;
        if proven {
            let mut idx_facts = int_facts();
            idx_facts.range = Some(IntRange::new(0, 2).unwrap());
            let idx_param = b.param("idx", idx_facts);
            op = InstOp::ArrayGetProven {
                array: a,
                index: idx_param,
            };
            let mut facts = result_facts(&op, Type::Float, Repr::Ref, None, None, Vec::new());
            facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
            facts.defects = Some(Row::pure());
            let res = b.alloc("get", facts);
            b.emit(entry, Some(res), op);
            b.ret(entry, res);
        } else {
            let idx = b.param("idx", {
                let mut f = int_facts();
                f.range = Some(IntRange::new(0, 2).unwrap());
                f
            });
            let len = b.array_len(entry, a);
            let in_bounds = b.bounds_cond(entry, len, idx);
            let defect = b.defect_block("oob", DefectKind::IndexOutOfBounds);
            let pass = b.block("pass");
            b.guard_br(
                entry,
                in_bounds,
                Branch::new(pass, Vec::new()),
                Branch::new(defect, Vec::new()),
            );
            op = InstOp::ArrayGet {
                array: a,
                index: idx,
                guard: in_bounds,
            };
            let mut facts = result_facts(&op, Type::Float, Repr::Ref, None, None, Vec::new());
            facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
            facts.defects = Some(Row::pure());
            let res = b.alloc("get", facts);
            b.emit(pass, Some(res), op);
            b.ret(pass, res);
        }
        b.f
    };
    for proven in [false, true] {
        let f = build_float_get(proven);
        let errors = verify(&f).unwrap_err();
        assert!(
            errors.iter().any(|e| e.kind == ErrorKind::ReprMismatch),
            "proven={proven}: {errors:?}"
        );
    }

    // The inner array's own element layout is valid and does not conflict with the outer
    // Word layout: the element type is an array reference, not the outer record.
    let record_ty = Type::Record(vec![Type::Float]);
    let inner_ty = Type::Array(Box::new(record_ty));
    let mut b = B::new("nested_get", inner_ty.clone());
    let grid = b.param(
        "grid",
        array_facts(
            inner_ty.clone(),
            Some(Ownership::Borrowed),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(2),
            }],
        ),
    );
    let mut idx_facts = int_facts();
    idx_facts.range = Some(IntRange::new(0, 1).unwrap());
    let idx = b.param("idx", idx_facts);
    let entry = b.f.entry;
    let op = InstOp::ArrayGetProven {
        array: grid,
        index: idx,
    };
    let mut facts = result_facts(
        &op,
        inner_ty.clone(),
        Repr::Ref,
        None,
        Some(ArrayElementLayout::InlineAggregate {
            fields: vec![Repr::Scalar(Scalar::F64)],
        }),
        Vec::new(),
    );
    facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
    facts.defects = Some(Row::pure());
    let res = b.alloc("inner", facts);
    b.emit(entry, Some(res), op);
    b.ret(entry, res);
    verify(&b.f).unwrap();
}

#[test]
fn contract_checks_enforce_effects_defects_and_unique_guard_derivation() {
    // Missing effects row on a contract result is rejected.
    let mut b = B::new("missing_effects", Type::Int);
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Borrowed),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(3),
            }],
        ),
    );
    let entry = b.f.entry;
    let op = InstOp::ArrayLen { array: a };
    let mut facts = result_facts(
        &op,
        Type::Int,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    facts.effects = None;
    let len = b.alloc("len", facts);
    b.emit(entry, Some(len), op);
    b.ret(entry, len);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::ContractViolation),
        "{errors:?}"
    );

    // A defect outside the contract's defect set is rejected.
    let mut b = B::new("bad_defect", Type::Float);
    let entry = b.f.entry;
    let x = b.c_float(entry, 1.0);
    let y = b.c_float(entry, 2.0);
    let op = InstOp::FloatBinary {
        op: FloatOp::Add,
        lhs: x,
        rhs: y,
    };
    let mut facts = result_facts(
        &op,
        Type::Float,
        Repr::Scalar(Scalar::F64),
        None,
        None,
        Vec::new(),
    );
    facts.defects = Some(Row::defects([DefectKind::DivideByZero]));
    let sum = b.alloc("sum", facts);
    b.emit(entry, Some(sum), op);
    b.ret(entry, sum);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::ContractViolation),
        "{errors:?}"
    );

    // A uniqueness guard must be the OwnershipUnique result for the same array.
    let mut b = B::new("fake_unique_guard", Type::Array(Box::new(Type::Int)));
    let mut a_facts = array_facts(
        Type::Int,
        Some(Ownership::Unique),
        Some(ArrayElementLayout::Word),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(3),
        }],
    );
    a_facts.effects = None;
    a_facts.defects = None;
    let a = b.param("a", a_facts.clone());
    let idx = b.param("idx", int_facts());
    let val = b.param("val", int_facts());
    let fake = b.param("fake", bool_facts());
    let entry = b.f.entry;
    let len = b.array_len(entry, a);
    let in_bounds = b.bounds_cond(entry, len, idx);
    let oob = b.defect_block("oob", DefectKind::IndexOutOfBounds);
    let check = b.block("check_unique");
    b.guard_br(
        entry,
        in_bounds,
        Branch::new(check, Vec::new()),
        Branch::new(oob, Vec::new()),
    );
    let set_block = b.block("set");
    let fake_fail = b.defect_block("fake_fail", DefectKind::OwnershipViolation);
    b.guard_br(
        check,
        fake,
        Branch::new(set_block, Vec::new()),
        Branch::new(fake_fail, Vec::new()),
    );
    let result_facts = b.array_set_result_facts(&a_facts, false);
    let result = b.alloc("set_result", result_facts);
    b.emit(
        set_block,
        Some(result),
        InstOp::ArraySetUnique {
            array: a,
            index: idx,
            value: val,
            bounds_guard: in_bounds,
            unique_guard: Some(fake),
        },
    );
    b.ret(set_block, result);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::ContractViolation),
        "{errors:?}"
    );
}

#[test]
fn allocation_and_set_shape_facts_are_checked() {
    // ArrayRepeat result must have an element layout.
    let mut b = B::new("repeat_no_layout", Type::Array(Box::new(Type::Int)));
    let value = b.param("value", int_facts());
    let len = b.param("len", int_facts());
    let entry = b.f.entry;
    let op = InstOp::ArrayRepeat { value, len };
    let facts = result_facts(
        &op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        None,
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Int(len),
        }],
    );
    let result = b.alloc("repeat", facts);
    b.emit(entry, Some(result), op);
    b.ret(entry, result);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::ContractViolation),
        "{errors:?}"
    );

    // ArrayFromList result must carry the matching constant length fact.
    let mut b = B::new("list_bad_size", Type::Array(Box::new(Type::Int)));
    let value = b.param("value", int_facts());
    let entry = b.f.entry;
    let op = InstOp::ArrayFromList { elems: vec![value] };
    let facts = result_facts(
        &op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Unique),
        Some(ArrayElementLayout::Word),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(2),
        }],
    );
    let result = b.alloc("list", facts);
    b.emit(entry, Some(result), op);
    b.ret(entry, result);
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::ContractViolation),
        "{errors:?}"
    );

    // ArraySet result must preserve both source layout and source size facts.
    let build_set = |mutate: bool| {
        let mut b = B::new("set_shape", Type::Array(Box::new(Type::Int)));
        let mut a_facts = array_facts(
            Type::Int,
            Some(Ownership::Unique),
            Some(ArrayElementLayout::Word),
            vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(3),
            }],
        );
        a_facts.effects = None;
        a_facts.defects = None;
        let a = b.param("a", a_facts.clone());
        let idx = b.param("idx", int_facts());
        let val = b.param("val", int_facts());
        let entry = b.f.entry;
        let len = b.array_len(entry, a);
        let in_bounds = b.bounds_cond(entry, len, idx);
        let oob = b.defect_block("oob", DefectKind::IndexOutOfBounds);
        let pass = b.block("pass");
        b.guard_br(
            entry,
            in_bounds,
            Branch::new(pass, Vec::new()),
            Branch::new(oob, Vec::new()),
        );
        let mut result_facts = b.array_set_result_facts(&a_facts, false);
        if mutate {
            result_facts.element_layout = None;
            result_facts.sizes = vec![SizeFact {
                relation: SizeRelation::Equal,
                other: SizeTerm::Const(4),
            }];
        }
        let result = b.alloc("set", result_facts);
        b.emit(
            pass,
            Some(result),
            InstOp::ArraySetUnique {
                array: a,
                index: idx,
                value: val,
                bounds_guard: in_bounds,
                unique_guard: None,
            },
        );
        b.ret(pass, result);
        b.f
    };
    verify(&build_set(false)).unwrap();
    let errors = verify(&build_set(true)).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::ContractViolation),
        "{errors:?}"
    );
}

// ---------------------------------------------------------------------------
// Core-facing vocabulary extensions: Sum/ADT values, Share, FloatNeg, Rem and
// Panic/defects. These tests pin both the verifier contracts and the reference
// evaluator semantics before the compiler lowering tests exercise them.
// ---------------------------------------------------------------------------

#[test]
fn float_neg_preserves_sign_bits() {
    let mut b = B::new("float_neg", Type::Float);
    let block = b.f.entry;
    let x = b.param("x", float_facts());
    let op = InstOp::FloatNeg { value: x };
    let facts = result_facts(
        &op,
        Type::Float,
        Repr::Scalar(Scalar::F64),
        None,
        None,
        Vec::new(),
    );
    let result = b.alloc("neg", facts);
    b.emit(block, Some(result), op);
    b.ret(block, result);
    verify(&b.f).unwrap();

    for input in [0.0f64, -0.0, 1.5, -1.5] {
        let out = eval(&b.f, &[EvalValue::Float(input)]);
        let Outcome::Returned(EvalValue::Float(v)) = out.outcome else {
            panic!("unexpected outcome {:?}", out.outcome);
        };
        assert_eq!(v.to_bits(), input.to_bits() ^ (1u64 << 63));
    }
    let nan = f64::from_bits(0x7ff8_0000_0000_1234);
    let out = eval(&b.f, &[EvalValue::Float(nan)]);
    let Outcome::Returned(EvalValue::Float(v)) = out.outcome else {
        panic!("unexpected outcome");
    };
    assert_eq!(v.to_bits(), nan.to_bits() ^ (1u64 << 63));
}

#[test]
fn rem_requires_nonzero_constant_divisor_and_evaluates() {
    let build = |divisor: i32, constant: bool| {
        let mut b = B::new("rem_fn", Type::Int);
        let block = b.f.entry;
        let x = b.param("x", int_facts());
        let rhs = if constant {
            b.c_int(block, divisor)
        } else {
            b.param("y", int_facts())
        };
        let result = b.bin(block, BinaryOp::Rem, x, rhs);
        b.ret(block, result);
        b.f
    };
    let f = build(2, true);
    verify(&f).unwrap();
    assert_eq!(
        eval(&f, &[EvalValue::Int(7)]).outcome,
        Outcome::Returned(EvalValue::Int(1))
    );
    assert_eq!(
        eval(&f, &[EvalValue::Int(-7)]).outcome,
        Outcome::Returned(EvalValue::Int(-1))
    );
    for bad in [build(0, true), build(-1, true), build(2, false)] {
        let errors = verify(&bad).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.kind == ErrorKind::InvalidInstruction),
            "expected InvalidInstruction, got {errors:?}"
        );
    }
}

#[test]
fn share_requires_owning_source_and_preserves_sizes() {
    let sizes = vec![SizeFact {
        relation: SizeRelation::Equal,
        other: SizeTerm::Const(4),
    }];
    let build = |src_ownership: Option<Ownership>,
                 src_sizes: Vec<SizeFact>,
                 result_sizes: Vec<SizeFact>| {
        let mut b = B::new("share_check", Type::Array(Box::new(Type::Int)));
        let block = b.f.entry;
        let a = b.param(
            "a",
            array_facts(
                Type::Int,
                src_ownership,
                Some(ArrayElementLayout::Word),
                src_sizes,
            ),
        );
        let op = InstOp::Share { value: a };
        let facts = result_facts(
            &op,
            Type::Array(Box::new(Type::Int)),
            Repr::Ref,
            Some(Ownership::Shared),
            Some(ArrayElementLayout::Word),
            result_sizes,
        );
        let shared = b.alloc("shared", facts);
        b.emit(block, Some(shared), op);
        b.ret(block, shared);
        b.f
    };

    for source_ownership in [None, Some(Ownership::Borrowed)] {
        let f = build(source_ownership, sizes.clone(), sizes.clone());
        let errors = verify(&f).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.kind == ErrorKind::ContractViolation
                    && e.message.contains("Share operand")),
            "expected Share source ownership rejection for {source_ownership:?}, got {errors:?}"
        );
    }
    for result_sizes in [
        Vec::new(),
        vec![SizeFact {
            relation: SizeRelation::Equal,
            other: SizeTerm::Const(3),
        }],
    ] {
        let f = build(Some(Ownership::Owned), sizes.clone(), result_sizes.clone());
        let errors = verify(&f).unwrap_err();
        assert!(
            errors.iter().any(|e| e.kind == ErrorKind::ContractViolation
                && e.message.contains("size facts")),
            "expected Share size preservation rejection for {result_sizes:?}, got {errors:?}"
        );
    }
    for source_ownership in [Some(Ownership::Owned), Some(Ownership::Unique)] {
        let f = build(source_ownership, sizes.clone(), sizes.clone());
        verify(&f).unwrap();
    }
}

#[test]
fn defect_messages_are_checked_for_type_and_dominance() {
    let mut b = B::new("bad_defect_message_type", Type::Int);
    let block = b.f.entry;
    let x = b.param("x", int_facts());
    let token = b.token();
    b.term(
        block,
        Terminator::Defect(Defect {
            kind: DefectKind::Panic,
            order: token,
            message: DefectMessage::Value(x),
        }),
    );
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::TypeMismatch && e.message.contains("defect message")),
        "{errors:?}"
    );

    let mut b = B::new("bad_oob_message_type", Type::Int);
    let block = b.f.entry;
    let s = b.param("s", base_facts(Type::String, Repr::Ref));
    let token = b.token();
    b.term(
        block,
        Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order: token,
            message: DefectMessage::ArraySetOutOfRange { index: s, size: s },
        }),
    );
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::TypeMismatch && e.message.contains("Array.set defect")),
        "{errors:?}"
    );

    let mut b = B::new("nondominated_defect_message", Type::Int);
    let entry = b.f.entry;
    let cond = b.param("cond", bool_facts());
    let then_block = b.block("then_block");
    let else_block = b.block("else_block");
    let s = b.alloc("s", base_facts(Type::String, Repr::Ref));
    b.emit(
        then_block,
        Some(s),
        InstOp::Const(Const::String(SmolStr::from("later"))),
    );
    let zero = b.c_int(then_block, 0);
    b.ret(then_block, zero);
    let token = b.token();
    b.term(
        else_block,
        Terminator::Defect(Defect {
            kind: DefectKind::Panic,
            order: token,
            message: DefectMessage::Value(s),
        }),
    );
    b.cond_br(
        entry,
        cond,
        Branch::new(then_block, Vec::new()),
        Branch::new(else_block, Vec::new()),
    );
    let errors = verify(&b.f).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::UseNotDominated && e.message.contains("defect message")),
        "{errors:?}"
    );
}

#[test]
fn share_enum_and_sum_verify_and_evaluate() {
    // Share creates a second owning token without changing element values.
    let mut b = B::new("share_fn", Type::Array(Box::new(Type::Int)));
    let block = b.f.entry;
    let a = b.param(
        "a",
        array_facts(
            Type::Int,
            Some(Ownership::Shared),
            Some(ArrayElementLayout::Word),
            Vec::new(),
        ),
    );
    let op = InstOp::Share { value: a };
    let share_facts = result_facts(
        &op,
        Type::Array(Box::new(Type::Int)),
        Repr::Ref,
        Some(Ownership::Shared),
        Some(ArrayElementLayout::Word),
        Vec::new(),
    );
    let shared = b.alloc("shared", share_facts);
    b.emit(block, Some(shared), op);
    b.ret(block, shared);
    verify(&b.f).unwrap();
    let out = eval(
        &b.f,
        &[EvalValue::Array(vec![EvalValue::Int(1), EvalValue::Int(2)])],
    );
    assert_eq!(
        out.outcome,
        Outcome::Returned(EvalValue::Array(vec![EvalValue::Int(1), EvalValue::Int(2)]))
    );
    assert_eq!(out.counts.shares, 1);

    // Sum constructor, tag and field extraction.
    let sum_ty = Type::Sum(vec![vec![Type::Int], vec![]]);
    let mut b = B::new("make_sum", sum_ty.clone());
    let block = b.f.entry;
    let x = b.param("x", int_facts());
    let op = InstOp::EnumNew {
        variant: 0,
        fields: vec![x],
    };
    let facts = result_facts(&op, sum_ty.clone(), Repr::Ref, None, None, Vec::new());
    let made = b.alloc("sum", facts);
    b.emit(block, Some(made), op);
    b.ret(block, made);
    verify(&b.f).unwrap();
    assert_eq!(
        eval(&b.f, &[EvalValue::Int(5)]).outcome,
        Outcome::Returned(EvalValue::Sum {
            variant: 0,
            fields: vec![EvalValue::Int(5)]
        })
    );

    let mut b = B::new("sum_field", Type::Int);
    let block = b.f.entry;
    let s = b.param("s", base_facts(sum_ty.clone(), Repr::Ref));
    let op = InstOp::EnumField {
        value: s,
        variant: 0,
        index: 0,
    };
    let field_facts = result_facts(
        &op,
        Type::Int,
        Repr::Scalar(Scalar::I32),
        None,
        None,
        Vec::new(),
    );
    let field = b.alloc("field", field_facts);
    b.emit(block, Some(field), op);
    b.ret(block, field);
    verify(&b.f).unwrap();
    assert_eq!(
        eval(
            &b.f,
            &[EvalValue::Sum {
                variant: 0,
                fields: vec![EvalValue::Int(9)]
            }]
        )
        .outcome,
        Outcome::Returned(EvalValue::Int(9))
    );
    let outcome = eval(
        &b.f,
        &[EvalValue::Sum {
            variant: 1,
            fields: vec![],
        }],
    )
    .outcome;
    assert!(matches!(outcome, Outcome::InvalidProgram(_)), "{outcome:?}");

    // A bad variant index and a non-Sum operand are rejected by the verifier.
    let mut bad = b.f.clone();
    bad.blocks[block].insts[0].op = InstOp::EnumField {
        value: s,
        variant: 3,
        index: 0,
    };
    let errors = verify(&bad).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.kind == ErrorKind::InvalidInstruction)
    );

    let mut b = B::new("pubn", Type::Int);
    let block = b.f.entry;
    let x = b.param("x", int_facts());
    let token = b.token();
    b.term(
        block,
        Terminator::Defect(Defect {
            kind: DefectKind::Panic,
            order: token,
            message: DefectMessage::Static(SmolStr::from("boom")),
        }),
    );
    verify(&b.f).unwrap();
    let out = eval(&b.f, &[EvalValue::Int(1)]);
    match out.outcome {
        Outcome::Defect { kind, message, .. } => {
            assert_eq!(kind, DefectKind::Panic);
            assert_eq!(message.as_deref(), Some("boom"));
        }
        other => panic!("expected Panic defect, got {other:?}"),
    }
    assert_eq!(out.counts.defects_raised, 1);
    let _ = x;
}
