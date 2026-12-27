//! End-to-end tests of the LLVM NIR backend.
//!
//! The first group uses the shared native test kit (Core → NIR → ELF object → linked executable)
//! and compares with the corpus `.expected` files or exact stdout/stderr of small programs.
//!
//! The second group constructs NIR modules directly with [`emela_nir`] builders, emits them with
//! [`emit`] and links them with the fixed runtime and a small C host. This covers the whole NIR
//! instruction set (branches, switches, loops, all arithmetic, pair ABI, data relocations, extern
//! functions and extern globals) independently of the Core → NIR lowerer.
//!
//! At commit 69f59b8e of the shared crates, `emela-nir-lower` emits broken CFGs for `Stmt::If`,
//! `Stmt::Loop`, `Stmt::Switch` and `Stmt::Let` with landings (branches are written into the wrong
//! basic block, leaving reachable blocks with `Term::Unreachable`). Corpus programs containing any
//! of those constructs therefore cannot be exercised through the shared test kit here; the direct
//! NIR tests cover the backend's handling of those very constructs.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Once;

use emela_codegen_llvm::{EmitError, EmitOptions, OptLevel, emit};
use emela_codegen_native::testkit::{self, PRELUDE, RunResult};
use emela_codegen_native::{Entry, Options};
use emela_nir::{
    Callee, DataBuilder, DataObject, FunctionBuilder, IntBinOp, Linkage, LocalId, Module, Op,
    Scalar, Sig, Symbol, Ty, UnOp, Value,
};

/// `testkit::build` links with `cc` but does not add `-lm`, which the fixed runtime needs for
/// `fmod` and `round`. Keep the shared test kit unmodified by wrapping `cc` on `PATH`.
static LIBM_CC: Once = Once::new();

fn ensure_libm() {
    LIBM_CC.call_once(|| {
        let real = Command::new("sh")
            .arg("-c")
            .arg("command -v cc")
            .output()
            .expect("find cc");
        let real = String::from_utf8(real.stdout)
            .expect("cc path")
            .trim()
            .to_owned();
        assert!(!real.is_empty(), "cc not found");
        let dir = std::env::temp_dir().join(format!("emela-llvm-cc-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let wrapper = dir.join("cc");
        std::fs::write(&wrapper, format!("#!/bin/sh\nexec {real} \"$@\" -lm\n")).unwrap();
        std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
        let path = format!(
            "{}:{}",
            dir.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        unsafe { std::env::set_var("PATH", path) };
    });
}

fn programs_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../emela-codegen-c/tests/programs")
}

struct Expected {
    code: i32,
    stdout: String,
    stderr: String,
}

fn parse_expected(text: &str) -> Expected {
    let (head, rest) = text
        .split_once("\n--- stdout\n")
        .expect("an exit line and stdout section");
    let (stdout, stderr) = rest.split_once("--- stderr\n").expect("a stderr section");
    let code = head
        .trim_start_matches("exit")
        .trim_start_matches([':', ' '])
        .parse()
        .expect("an exit code");
    Expected {
        code,
        stdout: stdout.to_owned(),
        stderr: stderr.to_owned(),
    }
}

fn check_result(got: &RunResult, expected: &Expected, name: &str) {
    assert_eq!(
        (got.code, got.stdout.as_str(), got.stderr.as_str()),
        (
            expected.code,
            expected.stdout.as_str(),
            expected.stderr.as_str()
        ),
        "{name}: expected exit {}\nstdout:\n{}\nstderr:\n{}\ngot exit {}\nstdout:\n{}\nstderr:\n{}",
        expected.code,
        expected.stdout,
        expected.stderr,
        got.code,
        got.stdout,
        got.stderr
    );
}

/// Builds and runs a corpus program against its `.expected` file with the shared test kit.
fn corpus(name: &str) {
    ensure_libm();
    let path = programs_dir().join(format!("{name}.emel"));
    let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    // The test kit supplies `emela_test_print` through its own `HELPER`.
    let src = src.replace(
        "@external(c, \"./print.c\", \"emela_test_print\")",
        "@external(c, \"emela_test_print\")",
    );
    let expected = parse_expected(
        &std::fs::read_to_string(path.with_extension("expected"))
            .unwrap_or_else(|e| panic!("{name}.expected: {e}")),
    );
    let core = testkit::to_core(&src);
    let built = testkit::build(&core, &Entry::Main, Options::default(), |nir| {
        emela_nir::verify(nir).unwrap();
        emit(nir, &EmitOptions::default())
    })
    .unwrap_or_else(|e| panic!("{name}: build failed: {e:#?}"));
    let got = testkit::run(&built.exe);
    check_result(&got, &expected, name);
}

/// Builds and runs an inline program (with `PRELUDE`), asserting exact stdout and stderr.
fn inline(name: &str, src: &str, expected_stdout: &str, expected_stderr: &str) {
    ensure_libm();
    let core = testkit::to_core(&format!("{PRELUDE}{src}"));
    let built = testkit::build(&core, &Entry::Main, Options::default(), |nir| {
        emela_nir::verify(nir).unwrap();
        emit(nir, &EmitOptions::default())
    })
    .unwrap_or_else(|e| panic!("{name}: build failed: {e:#?}"));
    let got = testkit::run(&built.exe);
    assert_eq!(
        (got.code, got.stdout.as_str(), got.stderr.as_str()),
        (0, expected_stdout, expected_stderr),
        "{name}: got exit {} stdout {:?} stderr {:?}",
        got.code,
        got.stdout,
        got.stderr
    );
}

/// Links a hand-built NIR module with the fixed C runtime and `host_c`, and runs it.

/// Allocates locals for a call's results and emits the call, returning the destination locals.
fn call(fb: &mut FunctionBuilder, callee: Callee, sig: Sig, args: Vec<Value>) -> Vec<LocalId> {
    let tys: Vec<Ty> = match sig.ret {
        Ty::Void => Vec::new(),
        Ty::Pair => vec![Ty::I64, Ty::I64],
        t => vec![t],
    };
    let dst: Vec<LocalId> = tys.iter().map(|&t| fb.local(t)).collect();
    fb.call(dst.clone(), callee, sig, args);
    dst
}

fn run_nir(name: &str, nir: &Module, host_c: &str, opt: OptLevel) -> RunResult {
    let bytes = emela_nir::verify(nir)
        .map_err(|e| format!("{name}: invalid NIR: {e:?}"))
        .and_then(|()| {
            emit(nir, &EmitOptions { opt })
                .map_err(|e: EmitError| format!("{name}: emit failed: {e}"))
        })
        .unwrap();
    assert!(bytes.starts_with(b"\x7fELF"), "{name}: not an ELF object");

    let dir = std::env::temp_dir().join(format!(
        "emela-llvm-nir-{}-{}-{}",
        std::process::id(),
        opt as u8,
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let obj = dir.join("program.o");
    let host = dir.join("host.c");
    let exe = dir.join("program.bin");
    std::fs::write(&obj, &bytes).unwrap();
    std::fs::write(&host, host_c).unwrap();
    emela_codegen_native::link(
        &dir,
        &[&obj],
        &[],
        &[host.to_string_lossy().into_owned()],
        &exe,
        &[
            "-std=c11",
            "-pthread",
            "-g",
            "-O1",
            "-DEMELA_LEAK_CHECK",
            "-lm",
        ],
    )
    .unwrap_or_else(|e| panic!("{name}: link failed: {e}"));
    testkit::run(&exe)
}

// ---- Shared test kit (Core → NIR → LLVM object) ---------------------------------------------

#[test]
fn hello_print_and_string_concat_via_dbg() {
    inline(
        "hello-dbg-concat",
        r##"
fn main() {
  dbg("hello, world")
  dbg(String.append("foo", "bar"))
  a = "A"
  dbg("#{a}#{1 + 2}")
}
"##,
        "",
        "\"hello, world\"\n\"foobar\"\n\"A3\"\n",
    );
    corpus("unused_generic_handler_capability_field");
}

#[test]
fn integer_record_closure() {
    inline(
        "int-record-closure",
        r##"
type Point(x: Int, y: Int)
fn main() {
  p = Point(17, 25)
  f = |n: Int| n * 2 + 1
  dbg(f(p.x + p.y))
  dbg(Int64.from_int(3) + 4)
  dbg(1.5 + 2.25)
}
"##,
        "",
        "85\n7\n3.75\n",
    );
    corpus("exit_code_discarded");
}

#[test]
fn corpus_rc_and_abi_regressions() {
    // Cover the shared lowering bugs of loop `recur` parallel assignment, `ArrayMapRange`'s
    // defect length slot, `EM_REPR_*` codes, and unsigned shifts, plus LLVM's IEEE `!=`.
    for name in [
        "array",
        "suspend_resume",
        "array_compose",
        "array_map_range_defect",
        "array_map_range_defect_edges",
        "core_numeric",
        "unsigned",
    ] {
        corpus(name);
    }
}

// ---- Hand-built NIR modules -----------------------------------------------------------------

/// Builds a module with every category of NIR operation and tests it under all optimisation
/// levels, verifying that `emit` runs the LLVM verifier and produces working code.
fn full_ops_module() -> Module {
    let mut m = Module::default();
    let host_add = m.declare_extern("host_add", Sig::new([Ty::I32, Ty::I32], Ty::I32));
    let host_greet = m.declare_extern("host_greet", Sig::new([], Ty::Ptr));
    let host_print = m.declare_extern("host_print", Sig::new([Ty::Ptr], Ty::Void));
    let em_desc_array_val = m.declare_extern("em_desc_array_val", Sig::new([], Ty::Void));
    let em_nrt_suspending = m.declare_extern("em_nrt_suspending", Sig::new([], Ty::I32));
    let em_suspending = m.declare_extern("em_suspending", Sig::new([], Ty::Void));

    // d0: a C string literal with no relocations.
    let d0 = m.add_data({
        let mut b = DataBuilder::new("data_lit", Linkage::Internal, 1);
        b.raw(b"data-ok\0");
        b.finish()
    });
    // d1: relocations to data, extern global, function, and data + addend.
    let d1 = m.add_data({
        let mut b = DataBuilder::new("data_relocs", Linkage::Internal, 8);
        b.reloc8(Symbol::Data(d0), 0);
        b.reloc8(Symbol::Extern(em_desc_array_val), 0);
        b.reloc8(Symbol::Func(0), 0); // exported_int
        b.reloc8(Symbol::Data(d0), 5); // "ok\0"
        b.finish()
    });
    // d2: external `em_sched` (the runtime reads this pointer).
    let d2 = m.add_data(DataObject {
        name: "em_sched".into(),
        linkage: Linkage::External,
        align: 8,
        bytes: vec![0; 8],
        relocs: vec![],
    });
    let _ = d2;

    // f0: exported_int(a, b) -> host_add(a, b) + 1
    {
        let mut fb = FunctionBuilder::new(
            "exported_int",
            Linkage::External,
            Sig::new([Ty::I32, Ty::I32], Ty::I32),
        );
        let a = fb.param(0);
        let b = fb.param(1);
        let sum = call(
            &mut fb,
            Callee::Extern(host_add),
            Sig::new([Ty::I32, Ty::I32], Ty::I32),
            vec![a.into(), b.into()],
        )[0];
        let one = fb.i32(1);
        let r = fb.int_bin(IntBinOp::Add, Scalar::I32, sum, one);
        fb.ret(vec![r.into()]);
        m.add_function(fb.finish());
    }
    // f1: exported_greet() calls an extern returning a String (C pointer) and prints it.
    {
        let mut fb =
            FunctionBuilder::new("exported_greet", Linkage::External, Sig::new([], Ty::Void));
        let s = call(
            &mut fb,
            Callee::Extern(host_greet),
            Sig::new([], Ty::Ptr),
            vec![],
        )[0];
        call(
            &mut fb,
            Callee::Extern(host_print),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![s.into()],
        );
        fb.ret(vec![]);
        m.add_function(fb.finish());
    }
    // f2: exported_pair(a, b) -> { data: &data_lit, len: a + b } (Pair ABI: rax:rdx)
    {
        let mut fb = FunctionBuilder::new(
            "exported_pair",
            Linkage::External,
            Sig::new([Ty::I32, Ty::I32], Ty::Pair),
        );
        let a = fb.param(0);
        let b = fb.param(1);
        let sum = fb.int_bin(IntBinOp::Add, Scalar::I32, a, b);
        let len = fb.convert(Scalar::I64, sum);
        let ptr = fb.data(d0);
        let ptr_word = fb.bitcast(Scalar::I64, ptr);
        fb.ret(vec![ptr_word.into(), len.into()]);
        m.add_function(fb.finish());
    }
    // f3: exported_data() returns the address stored at d1+0 (relocation to data).
    {
        let mut fb =
            FunctionBuilder::new("exported_data", Linkage::External, Sig::new([], Ty::Ptr));
        let base = fb.data(d1);
        let p = fb.load(Scalar::Ptr, base, 0);
        fb.ret(vec![p.into()]);
        m.add_function(fb.finish());
    }
    // f4: exported_extern_desc_addr() == &em_desc_array_val (relocation to extern global).
    {
        let mut fb = FunctionBuilder::new(
            "exported_extern_desc_addr",
            Linkage::External,
            Sig::new([], Ty::Ptr),
        );
        let base = fb.data(d1);
        let p = fb.load(Scalar::Ptr, base, 8);
        fb.ret(vec![p.into()]);
        m.add_function(fb.finish());
    }
    // f5: exported_data_addend() returns d1+24 ("ok\0").
    {
        let mut fb = FunctionBuilder::new(
            "exported_data_addend",
            Linkage::External,
            Sig::new([], Ty::Ptr),
        );
        let base = fb.data(d1);
        let p = fb.load(Scalar::Ptr, base, 24);
        fb.ret(vec![p.into()]);
        m.add_function(fb.finish());
    }
    // f6: exported_indirect calls a function pointer loaded from d1+16.
    {
        let mut fb = FunctionBuilder::new(
            "exported_indirect",
            Linkage::External,
            Sig::new([Ty::I32, Ty::I32], Ty::I32),
        );
        let a = fb.param(0);
        let b = fb.param(1);
        let base = fb.data(d1);
        let fp = fb.load(Scalar::Ptr, base, 16);
        let r = call(
            &mut fb,
            Callee::Indirect(fp.into()),
            Sig::new([Ty::I32, Ty::I32], Ty::I32),
            vec![a.into(), b.into()],
        )[0];
        fb.ret(vec![r.into()]);
        m.add_function(fb.finish());
    }
    // f7: exported_switch(x) with Term::Switch on i32.
    {
        let mut fb = FunctionBuilder::new(
            "exported_switch",
            Linkage::External,
            Sig::new([Ty::I32], Ty::I32),
        );
        let x = fb.param(0);
        let b_neg = fb.block();
        let b_zero = fb.block();
        let b_one = fb.block();
        let b_seven = fb.block();
        let b_default = fb.block();
        fb.at(0);
        fb.switch(
            x.into(),
            Scalar::I32,
            vec![(-1, b_neg), (0, b_zero), (1, b_one), (7, b_seven)],
            b_default,
        );
        fb.at(b_neg);
        let c1 = fb.i32(-10);
        fb.ret(vec![c1.into()]);
        fb.at(b_zero);
        let c2 = fb.i32(100);
        fb.ret(vec![c2.into()]);
        fb.at(b_one);
        let c3 = fb.i32(200);
        fb.ret(vec![c3.into()]);
        fb.at(b_seven);
        let c4 = fb.i32(700);
        fb.ret(vec![c4.into()]);
        fb.at(b_default);
        let c5 = fb.i32(-1);
        fb.ret(vec![c5.into()]);
        m.add_function(fb.finish());
    }
    // f8: exported_loop(n) sums 1..n with Term::Br / BrIf and local stores.
    {
        let mut fb = FunctionBuilder::new(
            "exported_loop",
            Linkage::External,
            Sig::new([Ty::I32], Ty::I32),
        );
        let n = fb.param(0);
        let i0 = fb.i32(1);
        let acc0 = fb.i32(0);
        let head = fb.block();
        let body = fb.block();
        let done = fb.block();
        let sum = fb.local(Ty::I32);
        let next = fb.local(Ty::I32);
        let i = fb.local(Ty::I32);
        let acc = fb.local(Ty::I32);
        fb.at(0);
        fb.br(head);
        fb.at(head);
        fb.op(vec![i], Op::Phi(vec![(0, i0.into()), (body, next.into())]));
        fb.op(
            vec![acc],
            Op::Phi(vec![(0, acc0.into()), (body, sum.into())]),
        );
        let gt = fb.cmp(emela_nir::CmpOp::Gt, Scalar::I32, i, n);
        fb.br_if(gt.into(), done, body);
        fb.at(body);
        let s = fb.int_bin(IntBinOp::Add, Scalar::I32, acc, i);
        let c6 = fb.i32(1);
        let nx = fb.int_bin(IntBinOp::Add, Scalar::I32, i, c6);
        fb.op(vec![sum], Op::Copy(s.into()));
        fb.op(vec![next], Op::Copy(nx.into()));
        fb.br(head);
        fb.at(done);
        fb.ret(vec![acc.into()]);
        m.add_function(fb.finish());
    }
    // f9: exported_susp_abi() exercises extern function vs extern global, switch, ptradd,
    // load/store/AddrOfLocal, Convert, Bitcast, Un, Cmp, F64Bin and IntBin variants.
    {
        let mut fb = FunctionBuilder::new(
            "exported_susp_abi",
            Linkage::External,
            Sig::new([], Ty::I32),
        );
        let addr = fb.ins(Ty::Ptr, Op::AddrOfExtern(em_suspending));
        let flag = fb.load(Scalar::I32, addr, 0);
        let mask = fb.i32(1);
        let flag = fb.int_bin(IntBinOp::BitAnd, Scalar::I32, flag, mask);
        let susp = call(
            &mut fb,
            Callee::Extern(em_nrt_suspending),
            Sig::new([], Ty::I32),
            vec![],
        )[0];
        let a = fb.i32(13);
        let b = fb.i32(4);
        let add = fb.int_bin(IntBinOp::Add, Scalar::I32, a, b); // 17
        let sub = fb.int_bin(IntBinOp::Sub, Scalar::I32, add, b); // 13
        let c7 = fb.i32(3);
        let mul = fb.int_bin(IntBinOp::Mul, Scalar::I32, sub, c7); // 39
        let div = fb.int_bin(IntBinOp::UDiv, Scalar::I32, mul, b); // 9
        let rem = fb.int_bin(IntBinOp::URem, Scalar::I32, mul, b); // 3
        let c8 = fb.i32(0x0f);
        let and = fb.int_bin(IntBinOp::BitAnd, Scalar::I32, mul, c8); // 7
        let c9 = fb.i32(0x10);
        let or = fb.int_bin(IntBinOp::BitOr, Scalar::I32, and, c9); // 23
        let c10 = fb.i32(1);
        let xor = fb.int_bin(IntBinOp::BitXor, Scalar::I32, or, c10); // 22
        let c11 = fb.i32(33);
        let c12 = fb.i32(1);
        let shl = fb.int_bin(IntBinOp::Shl, Scalar::I32, c12, c11); // 2 (masked)
        let c13 = fb.i32(33);
        let c14 = fb.i32(-8);
        let shr = fb.int_bin(IntBinOp::Shr, Scalar::I32, c14, c13); // -4
        let c15 = fb.i32(1);
        let c16 = fb.i32(-8);
        let ushr = fb.int_bin(IntBinOp::UShr, Scalar::I32, c16, c15); // 0x7fffffff
        let neg = fb.un(UnOp::Neg, Scalar::I32, shl); // -2
        let bnot = fb.un(UnOp::BitNot, Scalar::I32, neg);
        let lnot = fb.un(UnOp::LogNot, Scalar::I32, bnot); // 0
        let c17 = fb.i32(9);
        let eq = fb.cmp(emela_nir::CmpOp::Eq, Scalar::I32, div, c17);
        let c18 = fb.i32(1);
        let c19 = fb.i32(-1);
        let ult = fb.cmp(emela_nir::CmpOp::Ult, Scalar::I32, c19, c18);
        let c20 = fb.i32(0);
        let ge = fb.cmp(emela_nir::CmpOp::Ge, Scalar::I32, ushr, c20);
        let f = fb.f64(3.5f64.to_bits());
        let f_two = fb.f64(2.0f64.to_bits());
        let f2 = fb.f64_bin(emela_nir::F64BinOp::Mul, f, f_two);
        let f_six = fb.f64(6.0f64.to_bits());
        let fc = fb.cmp(emela_nir::CmpOp::Fgt, Scalar::F64, f2, f_six);
        let fbits = fb.bitcast(Scalar::I64, f2);
        let fback = fb.bitcast(Scalar::F64, fbits);
        let f_seven = fb.f64(7.0f64.to_bits());
        let fcmp2 = fb.cmp(emela_nir::CmpOp::Fle, Scalar::F64, fback, f_seven);
        let loaded = fbits;
        let i64const = fb.i64(7);
        let lsub = fb.int_bin(IntBinOp::Sub, Scalar::I64, loaded, i64const);
        let l32 = fb.convert(Scalar::I32, lsub);
        let p = fb.data(d0);
        let c21 = fb.i64(4);
        let plus4 = fb.ptr_add(p, c21);
        let p_i64 = fb.bitcast(Scalar::I64, plus4);
        let p_back = fb.bitcast(Scalar::Ptr, p_i64);
        let null = fb.null();
        let p_ne = fb.cmp(emela_nir::CmpOp::Ne, Scalar::Ptr, p_back, null);
        let sum1 = fb.int_bin(IntBinOp::Add, Scalar::I32, rem, or);
        let sum2 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum1, xor);
        let sum3 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum2, shr);
        let sum4 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum3, lnot);
        let sum5 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum4, eq);
        let sum6 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum5, ult);
        let sum7 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum6, ge);
        let sum8 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum7, fc);
        let sum9 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum8, fcmp2);
        let sum10 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum9, l32);
        let sum11 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum10, p_ne);
        let sum12 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum11, flag);
        let sum13 = fb.int_bin(IntBinOp::Add, Scalar::I32, sum12, susp);
        // A switch with an i64 scrutinee as well.
        let sw_a = fb.block();
        let sw_b = fb.block();
        let done = fb.block();
        fb.at(0);
        fb.switch(lsub.into(), Scalar::I64, vec![(7, sw_a)], sw_b);
        fb.at(sw_a);
        fb.br(done);
        fb.at(sw_b);
        fb.br(done);
        fb.at(done);
        fb.ret(vec![sum13.into()]);
        m.add_function(fb.finish());
    }
    m
}

const FULL_OPS_HOST_C: &str = r#"
#include <stdio.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include "emela_runtime.h"

int32_t host_add(int32_t a, int32_t b) { return a + b; }
const char *host_greet(void) { return "host-ok"; }

extern int32_t exported_int(int32_t, int32_t);
extern void exported_greet(void);
extern struct em_bytes exported_pair(int32_t, int32_t);
extern const char *exported_data(void);
extern const void *exported_extern_desc_addr(void);
extern const char *exported_data_addend(void);
extern int32_t exported_indirect(int32_t, int32_t);
extern int32_t exported_switch(int32_t);
extern int32_t exported_loop(int32_t);
extern int32_t exported_susp_abi(void);

void host_print(const char *s) { printf("%s\n", s); }

int main(void) {
  em_start(0, NULL);
  printf("int=%d\n", exported_int(20, 22));
  exported_greet();
  struct em_bytes p = exported_pair(7, 9);
  printf("pair=%s:%zu\n", (const char *)p.data, p.len);
  printf("data=%s\n", exported_data());
  printf("desc=%d\n", exported_extern_desc_addr() == &em_desc_array_val);
  printf("addend=%s\n", exported_data_addend());
  printf("indirect=%d\n", exported_indirect(3, 4));
  printf("switch=%d,%d,%d,%d,%d\n", exported_switch(-1), exported_switch(0),
         exported_switch(1), exported_switch(7), exported_switch(3));
  printf("loop=%d\n", exported_loop(10));
  printf("susp=%d\n", exported_susp_abi());
  return em_exit(NULL);
}
"#;

#[test]
fn full_nir_backend_all_opt_levels() {
    let m = full_ops_module();
    let expected = concat!(
        "int=43\n",
        "host-ok\n",
        "pair=data-ok:16\n",
        "data=data-ok\n",
        "desc=1\n",
        "addend=ok\n",
        "indirect=8\n",
        "switch=-10,100,200,700,-1\n",
        "loop=55\n",
        "susp=42\n"
    );
    for opt in [
        OptLevel::None,
        OptLevel::Less,
        OptLevel::Default,
        OptLevel::Aggressive,
    ] {
        let got = run_nir("full_ops", &m, FULL_OPS_HOST_C, opt);
        assert_eq!(
            (got.code, got.stdout.as_str(), got.stderr.as_str()),
            (0, expected, ""),
            "opt {opt:?}: got exit {} stdout {:?} stderr {:?}",
            got.code,
            got.stdout,
            got.stderr
        );
    }
}

/// Tests reference counting and runtime heap objects (the ABI used by RC, lists and arrays).
#[test]
fn rc_list_array_runtime_objects() {
    let mut m = Module::default();
    let desc = m.declare_extern("em_desc_box_val", Sig::new([], Ty::Void));
    let array_desc = m.declare_extern("em_desc_array_val", Sig::new([], Ty::Void));
    let alloc = m.declare_extern("em_nrt_alloc", Sig::new([Ty::Ptr, Ty::I64], Ty::Ptr));
    let drop = m.declare_extern("em_nrt_drop", Sig::new([Ty::Ptr], Ty::Void));
    let dup = m.declare_extern("em_nrt_dup", Sig::new([Ty::Ptr], Ty::Void));
    let cons = m.declare_extern(
        "em_nrt_cons",
        Sig::new([Ty::I64, Ty::I32, Ty::Ptr], Ty::Ptr),
    );
    let array_get = m.declare_extern(
        "em_nrt_array_get_or",
        Sig::new([Ty::Ptr, Ty::I32, Ty::I32, Ty::I64], Ty::I64),
    );
    let array_from_list =
        m.declare_extern("em_array_from_list", Sig::new([Ty::Ptr, Ty::Ptr], Ty::Ptr));
    let array_size = m.declare_extern("em_nrt_array_size", Sig::new([Ty::Ptr], Ty::I32));
    let _sched = m.add_data({
        let mut b = DataBuilder::new("em_sched", Linkage::External, 8);
        b.word(0);
        b.finish()
    });

    // exported_cons_rc() allocates a 2-word value object, dups and drops it, then builds a cons
    // list with the value; returns the head word of the list after dropping the list.
    {
        let mut fb =
            FunctionBuilder::new("exported_cons_rc", Linkage::External, Sig::new([], Ty::I64));
        let d = fb.ins(Ty::Ptr, Op::AddrOfExtern(desc));
        let n = fb.i64(1);
        let obj = call(
            &mut fb,
            Callee::Extern(alloc),
            Sig::new([Ty::Ptr, Ty::I64], Ty::Ptr),
            vec![d.into(), n.into()],
        )[0];
        let c22 = fb.i64(1234);
        fb.store(Scalar::I64, obj, 16, c22);
        call(
            &mut fb,
            Callee::Extern(dup),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![obj.into()],
        );
        call(
            &mut fb,
            Callee::Extern(drop),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![obj.into()],
        );
        let head = fb.load(Scalar::I64, obj, 16);
        let tail = fb.null();
        let zero = fb.i32(0);
        let cell = call(
            &mut fb,
            Callee::Extern(cons),
            Sig::new([Ty::I64, Ty::I32, Ty::Ptr], Ty::Ptr),
            vec![head.into(), zero.into(), tail.into()],
        )[0];
        let head2 = fb.load(Scalar::I64, cell, 16);
        call(
            &mut fb,
            Callee::Extern(drop),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![cell.into()],
        );
        call(
            &mut fb,
            Callee::Extern(drop),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![obj.into()],
        );
        fb.ret(vec![head2.into()]);
        m.add_function(fb.finish());
    }
    // exported_array() builds [10, 20, 30] as a list of boxed Int64 values, converts it to an
    // array and returns its size and element at index 2.
    {
        let mut fb =
            FunctionBuilder::new("exported_array", Linkage::External, Sig::new([], Ty::Pair));
        let ad = fb.ins(Ty::Ptr, Op::AddrOfExtern(array_desc));
        let c23 = fb.null();
        let c24 = fb.i32(0);
        let c25 = fb.i64(30);
        let tail1 = call(
            &mut fb,
            Callee::Extern(cons),
            Sig::new([Ty::I64, Ty::I32, Ty::Ptr], Ty::Ptr),
            vec![c25.into(), c24.into(), c23.into()],
        )[0];
        let c26 = fb.i32(0);
        let c27 = fb.i64(20);
        let tail2 = call(
            &mut fb,
            Callee::Extern(cons),
            Sig::new([Ty::I64, Ty::I32, Ty::Ptr], Ty::Ptr),
            vec![c27.into(), c26.into(), tail1.into()],
        )[0];
        let c28 = fb.i32(0);
        let c29 = fb.i64(10);
        let list = call(
            &mut fb,
            Callee::Extern(cons),
            Sig::new([Ty::I64, Ty::I32, Ty::Ptr], Ty::Ptr),
            vec![c29.into(), c28.into(), tail2.into()],
        )[0];
        let arr = call(
            &mut fb,
            Callee::Extern(array_from_list),
            Sig::new([Ty::Ptr, Ty::Ptr], Ty::Ptr),
            vec![list.into(), ad.into()],
        )[0];
        call(
            &mut fb,
            Callee::Extern(drop),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![list.into()],
        );
        let size = call(
            &mut fb,
            Callee::Extern(array_size),
            Sig::new([Ty::Ptr], Ty::I32),
            vec![arr.into()],
        )[0];
        let c30 = fb.i64(-1);
        let c31 = fb.i32(0);
        let c32 = fb.i32(2);
        let item = call(
            &mut fb,
            Callee::Extern(array_get),
            Sig::new([Ty::Ptr, Ty::I32, Ty::I32, Ty::I64], Ty::I64),
            vec![arr.into(), c32.into(), c31.into(), c30.into()],
        )[0];
        call(
            &mut fb,
            Callee::Extern(drop),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![arr.into()],
        );
        let size64 = fb.convert(Scalar::I64, size);
        fb.ret(vec![size64.into(), item.into()]);
        m.add_function(fb.finish());
    }
    let host = r#"
#include <stdio.h>
#include <stdint.h>
#include "emela_runtime.h"
extern int64_t exported_cons_rc(void);
extern struct em_bytes exported_array(void);
int main(void) {
  em_start(0, NULL);
  printf("cons=%lld\n", (long long)exported_cons_rc());
  struct em_bytes b = exported_array();
  printf("array=%lld,%lld\n", (long long)b.data, (long long)b.len);
  return em_exit(NULL);
}
"#;
    let got = run_nir("rc", &m, host, OptLevel::Default);
    assert_eq!(
        (got.code, got.stdout.as_str(), got.stderr.as_str()),
        (0, "cons=1234\narray=3,30\n", ""),
        "got exit {} stdout {:?} stderr {:?}",
        got.code,
        got.stdout,
        got.stderr
    );
}

/// Exercises the runtime defect global (`em_defect`, an extern global variable) and the defect
/// exit path from a runtime wrapper.
#[test]
fn defect_via_runtime_global() {
    let mut m = Module::default();
    let defect = m.declare_extern("em_defect", Sig::new([], Ty::Void));
    let raise_cstr = m.declare_extern("em_raise_cstr", Sig::new([Ty::Ptr], Ty::Void));
    let exit = m.declare_extern("em_exit", Sig::new([Ty::Ptr], Ty::I32));
    let _ = m.add_data(DataObject {
        name: "em_sched".into(),
        linkage: Linkage::External,
        align: 8,
        bytes: vec![0; 8],
        relocs: vec![],
    });
    let msg = m.add_data({
        let mut b = DataBuilder::new("defect_msg", Linkage::Internal, 1);
        b.raw(b"nir defect\0");
        b.finish()
    });
    let mut fb = FunctionBuilder::new("exported_defect", Linkage::External, Sig::new([], Ty::I32));
    let text = fb.data(msg);
    call(
        &mut fb,
        Callee::Extern(raise_cstr),
        Sig::new([Ty::Ptr], Ty::Void),
        vec![text.into()],
    );
    let g = fb.ins(Ty::Ptr, Op::AddrOfExtern(defect));
    let d = fb.load(Scalar::Ptr, g, 0);
    let null = fb.null();
    let has_defect = fb.cmp(emela_nir::CmpOp::Ne, Scalar::Ptr, d, null);
    let done = fb.block();
    let no_defect = fb.block();
    fb.at(0);
    fb.br_if(has_defect.into(), done, no_defect);
    fb.at(no_defect);
    let z = fb.i32(0);
    fb.ret(vec![z.into()]);
    fb.at(done);
    let r = call(
        &mut fb,
        Callee::Extern(exit),
        Sig::new([Ty::Ptr], Ty::I32),
        vec![null.into()],
    )[0];
    fb.ret(vec![r.into()]);
    m.add_function(fb.finish());

    let host = r#"
#include <stdio.h>
#include <stdint.h>
#include "emela_runtime.h"
extern int32_t exported_defect(void);
int main(void) { em_start(0, NULL); return exported_defect(); }
"#;
    let got = run_nir("defect", &m, host, OptLevel::Default);
    assert_eq!(got.code, 101, "stderr: {}", got.stderr);
    assert!(
        got.stderr.contains("defect:"),
        "expected a defect message, got {:?}",
        got.stderr
    );
}

/// Exercises suspending-runtime externs (global `em_suspending` and function
/// `em_nrt_suspending`) and an i64 `Term::Switch` state-machine-style dispatch.
#[test]
fn suspending_runtime_abi() {
    let mut m = Module::default();
    let susp_flag = m.declare_extern("em_suspending", Sig::new([], Ty::Void));
    let susp_call = m.declare_extern("em_nrt_suspending", Sig::new([], Ty::I32));
    let _ = m.add_data(DataObject {
        name: "em_sched".into(),
        linkage: Linkage::External,
        align: 8,
        bytes: vec![0; 8],
        relocs: vec![],
    });
    let mut fb = FunctionBuilder::new(
        "exported_sm_state",
        Linkage::External,
        Sig::new([Ty::I64], Ty::I32),
    );
    let state = fb.param(0);
    let b0 = fb.block();
    let b1 = fb.block();
    let b_def = fb.block();
    fb.at(0);
    fb.switch(state.into(), Scalar::I64, vec![(0, b0), (42, b1)], b_def);
    fb.at(b0);
    let addr = fb.ins(Ty::Ptr, Op::AddrOfExtern(susp_flag));
    let flag = fb.load(Scalar::I32, addr, 0);
    let one = fb.i32(1);
    let flag = fb.int_bin(IntBinOp::BitAnd, Scalar::I32, flag, one);
    fb.ret(vec![flag.into()]);
    fb.at(b1);
    let susp = call(
        &mut fb,
        Callee::Extern(susp_call),
        Sig::new([], Ty::I32),
        vec![],
    )[0];
    fb.ret(vec![susp.into()]);
    fb.at(b_def);
    let d = fb.i32(-7);
    fb.ret(vec![d.into()]);
    m.add_function(fb.finish());

    let host = r#"
#include <stdio.h>
#include <stdbool.h>
#include "emela_runtime.h"
extern int32_t exported_sm_state(int64_t);
int main(void) {
  em_start(0, NULL);
  printf("state=%d,%d,%d\n", exported_sm_state(0), exported_sm_state(42),
         exported_sm_state(9));
  return em_exit(NULL);
}
"#;
    let got = run_nir("susp", &m, host, OptLevel::Default);
    assert_eq!(
        (got.code, got.stdout.as_str(), got.stderr.as_str()),
        (0, "state=0,0,-7\n", ""),
        "got exit {} stdout {:?} stderr {:?}",
        got.code,
        got.stdout,
        got.stderr
    );
}
