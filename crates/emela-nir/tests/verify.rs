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
