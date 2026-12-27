//! End-to-end tests that build verified NIR modules directly and run the emitted ELF objects.
//!
//! These exercise the Cranelift lowering independently of the shared LIR→NIR lowering.

use emela_codegen_cranelift::{EmitOptions, emit};
use emela_nir::{
    Callee, CmpOp, Const, DataBuilder, ExternId, F64BinOp, FunctionBuilder, IntBinOp, Linkage,
    Module, Op, Scalar, Sig, Symbol, Ty, UnOp, Value, VerifyError, verify,
};
use object::{Object, ObjectSymbol, SymbolScope};

const HELPER: &str = r#"
#include <stdio.h>
#include <stdint.h>
#include <stddef.h>
void check_pair(const unsigned char *p, size_t n) {
  printf("pair %zu %zu\n", (uintptr_t)p, n);
}
void check_word(long long x) { printf("word %lld\n", x); }
"#;

type Fb = FunctionBuilder;

fn call_ext(b: &mut Fb, dst: Vec<u32>, e: ExternId, sig: Sig, args: Vec<Value>) {
    b.op(
        dst,
        Op::Call {
            callee: Callee::Extern(e),
            sig,
            args,
        },
    );
}

fn call_direct(b: &mut Fb, dst: Vec<u32>, f: u32, sig: Sig, args: Vec<Value>) {
    b.op(
        dst,
        Op::Call {
            callee: Callee::Direct(f),
            sig,
            args,
        },
    );
}

fn call_indirect(b: &mut Fb, dst: Vec<u32>, p: Value, sig: Sig, args: Vec<Value>) {
    b.op(
        dst,
        Op::Call {
            callee: Callee::Indirect(p),
            sig,
            args,
        },
    );
}

fn add_sched(m: &mut Module) {
    let mut sched = DataBuilder::new("em_sched", Linkage::External, 8);
    sched.word(0);
    m.add_data(sched.finish());
}

fn link_and_run(module: &Module, helper: &str) -> (String, Vec<u8>) {
    if let Err(errors) = verify(module) {
        panic!("invalid NIR: {errors:#?}");
    }
    let obj_bytes = emit(module, &EmitOptions::default()).expect("emit");
    let dir = std::env::temp_dir().join(format!(
        "emela-cranelift-direct-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let obj = &dir.join("program.o");
    let helper_c = &dir.join("helper.c");
    let exe = &dir.join("program.bin");
    std::fs::write(obj, &obj_bytes).unwrap();
    std::fs::write(helper_c, helper).unwrap();
    let helper_str = helper_c.to_string_lossy().into_owned();
    emela_codegen_native::link(
        &dir,
        &[obj],
        &[],
        &[helper_str],
        exe,
        &[
            "-std=c11",
            "-pthread",
            "-g",
            "-O1",
            "-DEMELA_LEAK_CHECK",
            "-lm",
        ],
    )
    .expect("link");
    let out = std::process::Command::new(exe)
        .env("EMELA_LEAK_CHECK", "1")
        .output()
        .expect("run");
    assert!(
        out.status.success(),
        "exit {:?}: stdout={} stderr={}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (String::from_utf8_lossy(&out.stdout).into_owned(), obj_bytes)
}

#[test]
fn operations_calls_data_and_pair_return() {
    let mut m = Module::default();
    add_sched(&mut m);
    let printf = m.declare_extern(
        "printf",
        Sig::new([Ty::Ptr, Ty::I32, Ty::I64, Ty::F64], Ty::Void),
    );
    let puts = m.declare_extern("puts", Sig::new([Ty::Ptr], Ty::Void));
    let em_fmod = m.declare_extern("em_fmod", Sig::new([Ty::F64, Ty::F64], Ty::F64));
    let check_pair = m.declare_extern("check_pair", Sig::new([Ty::I64, Ty::I64], Ty::Void));
    let check_word = m.declare_extern("check_word", Sig::new([Ty::I64], Ty::Void));

    let mut fmt = DataBuilder::new("fmt", Linkage::Internal, 1);
    fmt.raw(b"%d %lld %.2f\n\0");
    let fmt = m.add_data(fmt.finish());

    let mut msg = DataBuilder::new("msg", Linkage::Internal, 1);
    msg.raw(b"hello cranelift\0");
    let msg = m.add_data(msg.finish());

    // Helper function called both directly and indirectly through a data relocation.
    let mut h = FunctionBuilder::new(
        "triple_plus_one",
        Linkage::Internal,
        Sig::new([Ty::I32], Ty::I32),
    );
    let p = h.param(0);
    let addr = h.local_addr(p);
    h.store(Scalar::I32, addr, 0, p);
    let p2 = h.local(Ty::I32);
    h.op(
        vec![p2],
        Op::Load {
            ty: Scalar::I32,
            base: Value::Local(addr),
            offset: 0,
        },
    );
    let three = h.const_(Const::I32(3));
    let prod = h.int_bin(
        IntBinOp::Mul,
        Scalar::I32,
        Value::Local(p2),
        Value::Local(three),
    );
    let one = h.const_(Const::I32(1));
    let res = h.int_bin(
        IntBinOp::Add,
        Scalar::I32,
        Value::Local(prod),
        Value::Local(one),
    );
    h.ret(vec![Value::Local(res)]);
    let helper = m.add_function(h.finish());

    let mut relocs = DataBuilder::new("ptrs", Linkage::Internal, 8);
    relocs.reloc8(Symbol::Data(msg), 0);
    relocs.reloc8(Symbol::Func(helper), 0);
    let ptrs = m.add_data(relocs.finish());

    // `em_bytes` pair return: two I64 values in rax:rdx on x86-64 System V.
    let mut pair = FunctionBuilder::new("make_pair", Linkage::Internal, Sig::new([], Ty::Pair));
    let a = pair.const_(Const::I64(0x31323334));
    let b = pair.const_(Const::I64(7));
    pair.ret(vec![Value::Local(a), Value::Local(b)]);
    let pair_fn = m.add_function(pair.finish());

    // An exported function (external linkage symbol) that the C side could call.
    let mut exported = FunctionBuilder::new(
        "cranelift_export_add",
        Linkage::External,
        Sig::new([Ty::I32, Ty::I32], Ty::I32),
    );
    let x = exported.param(0);
    let y = exported.param(1);
    let sum = exported.int_bin(IntBinOp::Add, Scalar::I32, Value::Local(x), Value::Local(y));
    exported.ret(vec![Value::Local(sum)]);
    m.add_function(exported.finish());

    let mut b = FunctionBuilder::new(
        "main",
        Linkage::External,
        Sig::new([Ty::I32, Ty::Ptr], Ty::I32),
    );
    let fmt_p = b.data(fmt);
    let msg_p = b.data(msg);
    call_ext(
        &mut b,
        Vec::new(),
        puts,
        Sig::new([Ty::Ptr], Ty::Void),
        vec![Value::Local(msg_p)],
    );

    // Data relocation: the first word of `ptrs` is the address of `msg`.
    let ptrs_p = b.data(ptrs);
    let reloaded_msg = b.load(Scalar::Ptr, Value::Local(ptrs_p), 0);
    call_ext(
        &mut b,
        Vec::new(),
        puts,
        Sig::new([Ty::Ptr], Ty::Void),
        vec![Value::Local(reloaded_msg)],
    );

    // Function relocation + indirect call through the function pointer.
    let fn_p = b.load(Scalar::Ptr, Value::Local(ptrs_p), 8);
    let indirect = b.local(Ty::I32);
    let five = b.const_(Const::I32(5));
    call_indirect(
        &mut b,
        vec![indirect],
        Value::Local(fn_p),
        Sig::new([Ty::I32], Ty::I32),
        vec![Value::Local(five)],
    );
    let ind_i64 = b.convert(Scalar::I64, Value::Local(indirect));
    call_ext(
        &mut b,
        Vec::new(),
        check_word,
        Sig::new([Ty::I64], Ty::Void),
        vec![Value::Local(ind_i64)],
    );

    // Direct call.
    let direct = b.local(Ty::I32);
    let ten = b.const_(Const::I32(10));
    call_direct(
        &mut b,
        vec![direct],
        helper,
        Sig::new([Ty::I32], Ty::I32),
        vec![Value::Local(ten)],
    );

    // Integer binary ops.
    let i7 = b.const_(Const::I32(7));
    let i3 = b.const_(Const::I32(3));
    let add = b.int_bin(
        IntBinOp::Add,
        Scalar::I32,
        Value::Local(direct),
        Value::Local(i7),
    );
    let sub = b.int_bin(
        IntBinOp::Sub,
        Scalar::I32,
        Value::Local(add),
        Value::Local(i3),
    );
    let mul = b.int_bin(
        IntBinOp::Mul,
        Scalar::I32,
        Value::Local(sub),
        Value::Local(i3),
    );
    let i100 = b.const_(Const::I32(100));
    let i_f0 = b.const_(Const::I32(0xf0));
    let i_3c = b.const_(Const::I32(0x3c));
    let i01 = b.const_(Const::I32(0x01));
    let i11 = b.const_(Const::I32(0x11));
    let i33 = b.const_(Const::I32(33));
    let i_neg16 = b.const_(Const::I32(-16));
    let i0 = b.const_(Const::I32(0));
    let udiv = b.int_bin(
        IntBinOp::UDiv,
        Scalar::I32,
        Value::Local(i100),
        Value::Local(i7),
    );
    let urem = b.int_bin(
        IntBinOp::URem,
        Scalar::I32,
        Value::Local(i100),
        Value::Local(i7),
    );
    let band = b.int_bin(
        IntBinOp::BitAnd,
        Scalar::I32,
        Value::Local(i_f0),
        Value::Local(i_3c),
    );
    let bor = b.int_bin(
        IntBinOp::BitOr,
        Scalar::I32,
        Value::Local(band),
        Value::Local(i01),
    );
    let bxor = b.int_bin(
        IntBinOp::BitXor,
        Scalar::I32,
        Value::Local(bor),
        Value::Local(i11),
    );
    let shl = b.int_bin(
        IntBinOp::Shl,
        Scalar::I32,
        Value::Local(i3),
        Value::Local(i33),
    );
    let shr = b.int_bin(
        IntBinOp::Shr,
        Scalar::I32,
        Value::Local(i_neg16),
        Value::Local(i3),
    );
    let ushr = b.int_bin(
        IntBinOp::UShr,
        Scalar::I32,
        Value::Local(i_neg16),
        Value::Local(i3),
    );
    let bnot = b.un(UnOp::BitNot, Scalar::I32, Value::Local(i7));
    let lnot = b.un(UnOp::LogNot, Scalar::I32, Value::Local(i0));

    // Convert, bitcast and float ops.
    let wide = b.convert(Scalar::I64, Value::Local(mul));
    let big = b.const_(Const::I64(0x1234_5678));
    let narrow = b.convert(Scalar::I32, Value::Local(big));
    let f = b.convert(Scalar::F64, Value::Local(narrow));
    let c_half = b.f64(f64::to_bits(0.5));
    let c_one = b.f64(f64::to_bits(1.0));
    let c_two = b.f64(f64::to_bits(2.0));
    let c_four = b.f64(f64::to_bits(4.0));
    let f2 = b.f64_bin(F64BinOp::Add, Value::Local(f), Value::Local(c_half));
    let f3 = b.f64_bin(F64BinOp::Sub, Value::Local(f2), Value::Local(c_one));
    let f4 = b.f64_bin(F64BinOp::Mul, Value::Local(f3), Value::Local(c_two));
    let f5 = b.f64_bin(F64BinOp::Div, Value::Local(f4), Value::Local(c_four));
    let bits = b.bitcast(Scalar::I64, Value::Local(f5));
    let back = b.bitcast(Scalar::F64, Value::Local(bits));
    let rem = b.local(Ty::F64);
    let c_75 = b.f64(f64::to_bits(7.5));
    let c_20 = b.f64(f64::to_bits(2.0));
    call_ext(
        &mut b,
        vec![rem],
        em_fmod,
        Sig::new([Ty::F64, Ty::F64], Ty::F64),
        vec![Value::Local(c_75), Value::Local(c_20)],
    );
    let neg = b.un(UnOp::Neg, Scalar::F64, Value::Local(rem));
    let _ = neg;
    let mut sum = b.int_bin(
        IntBinOp::Add,
        Scalar::I32,
        Value::Local(udiv),
        Value::Local(urem),
    );
    for v in [band, bxor, shl, shr, ushr, bnot, lnot] {
        sum = b.int_bin(
            IntBinOp::Add,
            Scalar::I32,
            Value::Local(sum),
            Value::Local(v),
        );
    }
    call_ext(
        &mut b,
        Vec::new(),
        printf,
        Sig::new([Ty::Ptr, Ty::I32, Ty::I64, Ty::F64], Ty::Void),
        vec![
            Value::Local(fmt_p),
            Value::Local(sum),
            Value::Local(wide),
            Value::Local(back),
        ],
    );
    call_ext(
        &mut b,
        Vec::new(),
        check_word,
        Sig::new([Ty::I64], Ty::Void),
        vec![Value::Local(bits)],
    );

    // Comparisons and Switch.
    let lt = b.cmp(CmpOp::Lt, Scalar::I32, Value::Local(i3), Value::Local(i7));
    let im1 = b.const_(Const::I64(-1));
    let i1_l = b.const_(Const::I64(1));
    let c100 = b.f64(f64::to_bits(100.0));
    let c_zero = b.f64(f64::to_bits(0.0));
    let lnot_f = b.un(UnOp::LogNot, Scalar::F64, Value::Local(c100));
    let lnot_f0 = b.un(UnOp::LogNot, Scalar::F64, Value::Local(c_zero));
    let i1 = b.const_(Const::I32(1));
    let ult = b.cmp(
        CmpOp::Ult,
        Scalar::I64,
        Value::Local(im1),
        Value::Local(i1_l),
    );
    let flt = b.cmp(
        CmpOp::Flt,
        Scalar::F64,
        Value::Local(back),
        Value::Local(c100),
    );
    let target = b.int_bin(
        IntBinOp::Add,
        Scalar::I32,
        Value::Local(lt),
        Value::Local(i1),
    );
    let target = b.int_bin(
        IntBinOp::Add,
        Scalar::I32,
        Value::Local(target),
        Value::Local(ult),
    );
    let target = b.int_bin(
        IntBinOp::Add,
        Scalar::I32,
        Value::Local(target),
        Value::Local(flt),
    );
    let target = b.int_bin(
        IntBinOp::Add,
        Scalar::I32,
        Value::Local(target),
        Value::Local(lnot_f),
    );
    let target = b.int_bin(
        IntBinOp::Add,
        Scalar::I32,
        Value::Local(target),
        Value::Local(lnot_f0),
    );
    let out = b.local(Ty::I32);
    let hdr = b.block();
    let c1_b = b.block();
    let c2_b = b.block();
    let c3_b = b.block();
    let dflt = b.block();
    let done = b.block();
    let yes = b.block();
    let no = b.block();
    let finish = b.block();
    b.at(0);
    b.br(hdr);
    b.at(hdr);
    b.switch(
        Value::Local(target),
        Scalar::I32,
        vec![(1, c1_b), (2, c2_b), (3, c3_b)],
        dflt,
    );
    for (blk, val) in [(c1_b, 20), (c2_b, 30), (c3_b, 40), (dflt, 99)] {
        b.at(blk);
        let v = b.const_(Const::I32(val));
        b.op(vec![out], Op::Copy(Value::Local(v)));
        b.br(done);
    }
    b.at(done);
    b.br_if(Value::Local(out), yes, no);
    for (blk, add) in [(yes, 100), (no, 0)] {
        b.at(blk);
        let v = b.const_(Const::I32(add));
        b.op(vec![out], Op::Copy(Value::Local(v)));
        b.br(finish);
    }
    b.at(finish);

    // Pair return through two integer registers.
    let pr0 = b.local(Ty::I64);
    let pr1 = b.local(Ty::I64);
    call_direct(
        &mut b,
        vec![pr0, pr1],
        pair_fn,
        Sig::new([], Ty::Pair),
        Vec::new(),
    );
    call_ext(
        &mut b,
        Vec::new(),
        check_pair,
        Sig::new([Ty::I64, Ty::I64], Ty::Void),
        vec![Value::Local(pr0), Value::Local(pr1)],
    );
    let z = b.const_(Const::I32(0));
    b.ret(vec![Value::Local(z)]);
    m.add_function(b.finish());

    let (stdout, obj) = link_and_run(&m, HELPER);
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines[0], "hello cranelift");
    assert_eq!(lines[1], "hello cranelift");
    assert_eq!(lines[2], "word 16");
    // direct(10) = 31; 31 + 7 - 3 = 35; 35 * 3 = 105.
    let band = 0xf0i32 & 0x3c;
    let bxor = (band | 0x01) ^ 0x11;
    let shl = 3i32 << (33 & 31);
    let shr = -16i32 >> 3;
    let ushr = ((-16i32 as u32) >> 3) as i32;
    let bnot = !7i32;
    let lnot = i32::from(0 == 0);
    let expected: i32 = 14i32
        .wrapping_add(2)
        .wrapping_add(band)
        .wrapping_add(bxor)
        .wrapping_add(shl)
        .wrapping_add(shr)
        .wrapping_add(ushr)
        .wrapping_add(bnot)
        .wrapping_add(lnot);
    let f = 0x1234_5678u32 as f64;
    let f5 = ((f + 0.5) - 1.0) * 2.0 / 4.0;
    assert_eq!(lines[3], format!("{expected} 105 {f5:.2}"));
    assert_eq!(lines[4], format!("word {}", f5.to_bits() as i64));
    assert_eq!(lines[5], format!("pair {} 7", 0x3132_3334u64));

    // External linkage symbol check.
    let file = object::File::parse(&obj[..]).unwrap();
    let sym = file
        .symbols()
        .find(|s| s.name() == Ok("cranelift_export_add"))
        .expect("exported symbol");
    assert_eq!(sym.scope(), SymbolScope::Dynamic);
}

#[test]
fn switch_i64_and_unreachable() {
    let mut m = Module::default();
    add_sched(&mut m);
    let puts = m.declare_extern("puts", Sig::new([Ty::Ptr], Ty::Void));
    let mut msg = DataBuilder::new("msg", Linkage::Internal, 1);
    msg.raw(b"switch-ok\0");
    let msg = m.add_data(msg.finish());

    let mut b = FunctionBuilder::new(
        "main",
        Linkage::External,
        Sig::new([Ty::I32, Ty::Ptr], Ty::I32),
    );
    let hdr = b.block();
    let one = b.block();
    let two = b.block();
    let dflt = b.block();
    let done = b.block();
    b.func.entry = hdr;
    b.at(hdr);
    let key = b.const_(Const::I64(7));
    b.switch(
        Value::Local(key),
        Scalar::I64,
        vec![(7, one), (9, two)],
        dflt,
    );
    b.at(one);
    let p = b.data(msg);
    call_ext(
        &mut b,
        Vec::new(),
        puts,
        Sig::new([Ty::Ptr], Ty::Void),
        vec![Value::Local(p)],
    );
    b.br(done);
    b.at(two);
    b.unreachable();
    b.at(dflt);
    b.unreachable();
    b.at(done);
    let z = b.const_(Const::I32(0));
    b.ret(vec![Value::Local(z)]);
    m.add_function(b.finish());

    let (stdout, _) = link_and_run(&m, "");
    assert_eq!(stdout.trim_end(), "switch-ok");
}

#[test]
fn rejects_invalid_module_without_panicking() {
    let mut m = Module::default();
    let mut b = FunctionBuilder::new("bad", Linkage::Internal, Sig::new([], Ty::I32));
    let x = b.local(Ty::I32);
    b.op(
        vec![x],
        Op::PtrAdd {
            base: Value::Null,
            offset: Value::Const(Const::I64(1)),
        },
    );
    b.ret(vec![Value::Local(x)]);
    m.add_function(b.finish());
    assert!(verify(&m).is_err());
    let _: &[VerifyError] = &[];
}
