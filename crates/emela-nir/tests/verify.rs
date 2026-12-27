use emela_nir::*;

#[test]
fn valid_module_and_dump() {
    let mut m = Module::default();
    let ext = m.declare_extern("puts", Sig::new([Ty::Ptr], Ty::I32));
    let data = m.add_data({
        let mut d = DataBuilder::new("msg", Linkage::Internal, 1);
        d.raw(b"hi\0");
        d.finish()
    });
    let mut fb = FunctionBuilder::new("main", Linkage::External, Sig::new([], Ty::I32));
    let p = fb.data(data);
    let r = fb.local(Ty::I32);
    fb.call(
        vec![r],
        Callee::Extern(ext),
        Sig::new([Ty::Ptr], Ty::I32),
        vec![Value::Local(p)],
    );
    let zero = fb.i32(0);
    fb.ret(vec![Value::Local(zero)]);
    m.add_function(fb.finish());

    verify(&m).unwrap();
    let text = dump(&m);
    assert!(text.contains("extern e0 puts"));
    assert!(text.contains("data d0"));
    assert!(text.contains("fn f0 external main"));
}

#[test]
fn rejects_type_mismatch() {
    let mut fb = FunctionBuilder::new("f", Linkage::Internal, Sig::new([], Ty::I32));
    let a = fb.i32(1);
    let b = fb.f64(0);
    fb.int_bin(IntBinOp::Add, Scalar::I32, Value::Local(a), Value::Local(b));
    let zero = fb.i32(0);
    fb.ret(vec![Value::Local(zero)]);
    let mut m = Module::default();
    m.add_function(fb.finish());
    assert!(verify(&m).is_err());
}

#[test]
fn rejects_duplicate_definition() {
    let mut fb = FunctionBuilder::new("f", Linkage::Internal, Sig::new([], Ty::I32));
    let a = fb.local(Ty::I32);
    fb.op(vec![a], Op::Const(Const::I32(1)));
    fb.op(vec![a], Op::Const(Const::I32(2)));
    fb.ret(vec![Value::Local(a)]);
    let mut m = Module::default();
    m.add_function(fb.finish());
    let errors = verify(&m).unwrap_err();
    assert!(errors.iter().any(|e| e.message.contains("more than once")));
}

#[test]
fn rejects_use_not_dominated_by_definition() {
    let mut fb = FunctionBuilder::new("f", Linkage::Internal, Sig::new([Ty::I32], Ty::I32));
    let arg = fb.param(0);
    let then_b = fb.block();
    let else_b = fb.block();
    let end_b = fb.block();
    fb.br_if(Value::Local(arg), then_b, else_b);
    let in_then = fb.local(Ty::I32);
    fb.at(then_b);
    fb.op(vec![in_then], Op::Const(Const::I32(1)));
    fb.br(end_b);
    fb.at(else_b);
    fb.br(end_b);
    fb.at(end_b);
    // `in_then` is only defined on the then-path and does not dominate `end_b`.
    fb.ret(vec![Value::Local(in_then)]);
    let mut m = Module::default();
    m.add_function(fb.finish());
    let errors = verify(&m).unwrap_err();
    assert!(
        errors
            .iter()
            .any(|e| e.message.contains("does not dominate"))
    );
}

#[test]
fn accepts_phi_at_merge_and_rejects_incomplete_phi() {
    let build = |complete: bool| {
        let mut fb = FunctionBuilder::new("f", Linkage::Internal, Sig::new([Ty::I32], Ty::I32));
        let arg = fb.param(0);
        let then_b = fb.block();
        let else_b = fb.block();
        let end_b = fb.block();
        fb.br_if(Value::Local(arg), then_b, else_b);
        fb.at(then_b);
        let a = fb.i32(1);
        fb.br(end_b);
        fb.at(else_b);
        let b = fb.i32(2);
        fb.br(end_b);
        fb.at(end_b);
        let mut incoming = vec![(then_b, Value::Local(a))];
        if complete {
            incoming.push((else_b, Value::Local(b)));
        }
        let merged = fb.phi(Ty::I32, incoming);
        fb.ret(vec![Value::Local(merged)]);
        let mut m = Module::default();
        m.add_function(fb.finish());
        m
    };
    verify(&build(true)).unwrap();
    assert!(verify(&build(false)).is_err());
}

#[test]
fn accepts_select_and_signed_division() {
    let mut fb = FunctionBuilder::new(
        "f",
        Linkage::Internal,
        Sig::new([Ty::I32, Ty::I64], Ty::I64),
    );
    let cond = fb.param(0);
    let x = fb.param(1);
    let one = fb.i64(1);
    let q = fb.int_bin(
        IntBinOp::SDiv,
        Scalar::I64,
        Value::Local(x),
        Value::Local(one),
    );
    let r = fb.int_bin(
        IntBinOp::SRem,
        Scalar::I64,
        Value::Local(x),
        Value::Local(one),
    );
    let s = fb.select(Value::Local(cond), Value::Local(q), Value::Local(r));
    fb.ret(vec![Value::Local(s)]);
    let mut m = Module::default();
    m.add_function(fb.finish());
    verify(&m).unwrap();
    let text = dump(&m);
    assert!(text.contains("select"));
    assert!(text.contains("sdiv.i64"));
    assert!(text.contains("srem.i64"));
}

#[test]
fn rejects_select_with_mismatched_arms() {
    let mut fb = FunctionBuilder::new("f", Linkage::Internal, Sig::new([Ty::I32], Ty::I32));
    let cond = fb.param(0);
    let a = fb.i32(1);
    let b = fb.f64(0);
    let s = fb.select(Value::Local(cond), Value::Local(a), Value::Local(b));
    fb.ret(vec![Value::Local(s)]);
    let mut m = Module::default();
    m.add_function(fb.finish());
    assert!(verify(&m).is_err());
}
