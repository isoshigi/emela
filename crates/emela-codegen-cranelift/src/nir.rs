//! Lowering from the verified SSA Emela NIR to Cranelift IR and an ELF object file.
//!
//! Decisions made here (all observable behavior belongs in `spec/`):
//!
//! - NIR is already in SSA form: every local is defined exactly once and dominates its uses. Each
//!   SSA value is mapped directly to a Cranelift `ir::Value` (no stack slots or loads/stores for
//!   locals), and each NIR `Op::Phi` becomes one Cranelift block parameter with the incoming
//!   values passed on the corresponding branch.
//! - `Ptr` is represented as `types::I64` (64-bit host) and `Ty::Pair` as two `types::I64` results,
//!   matching the x86-64 System V C ABI for `em_bytes` (rax:rdx).
//! - Externs referenced only by address (`Op::AddrOfExtern` or a data relocation) are declared as
//!   imported data objects; externs called through `Callee::Extern` are declared as imported
//!   functions. Unused externs are not declared at all, so a name defined by this module is never
//!   turned into an import.

use cranelift_codegen::ir::{
    self, BlockArg, InstBuilder, MemFlagsData, TrapCode,
    condcodes::{FloatCC, IntCC},
    types,
};
use cranelift_codegen::isa::{self, CallConv};
use cranelift_codegen::settings::Configurable;
use cranelift_codegen::verifier;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, Linkage, Module as ClModule};
use cranelift_object::{ObjectBuilder, ObjectModule};
use emela_nir::{
    BlockId, Callee, Const, ExternId, Inst, IntBinOp, Linkage as NirLinkage, Module, Op, Scalar,
    Sig, Symbol, Term, Ty, UnOp, Value,
};

use crate::{EmitError, EmitOptions};

fn internal(msg: impl Into<String>) -> EmitError {
    EmitError::Internal(msg.into())
}

fn unsupported(feature: impl Into<String>, detail: impl Into<String>) -> EmitError {
    EmitError::Unsupported {
        feature: feature.into(),
        detail: detail.into(),
    }
}

/// Unaligned, trapping memory access: NIR byte offsets include unaligned byte slots.
const MEM: MemFlagsData = MemFlagsData::new();

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExternKind {
    Data,
    Func,
}

/// Compile a verified NIR module to an x86-64 Linux ELF object file.
pub fn emit(module: &Module, options: &EmitOptions) -> Result<Vec<u8>, EmitError> {
    let isa = target_isa(options.opt)?;
    let triple = isa.triple().clone();
    let call_conv = CallConv::triple_default(&triple);
    let builder = ObjectBuilder::new(
        isa.clone(),
        "emela-codegen-cranelift",
        cranelift_module::default_libcall_names(),
    )
    .map_err(|e| internal(format!("creating ObjectBuilder: {e}")))?;
    let mut cl = ObjectModule::new(builder);

    let extern_kinds = classify_externs(module)?;

    // Declare every function and data object first, so forward references and data relocations
    // resolve. External NIR linkage becomes an ELF global symbol (including `main`, host exports
    // and `em_sched`).
    let func_ids: Vec<cranelift_module::FuncId> = module
        .functions
        .iter()
        .map(|f| {
            cl.declare_function(
                &f.name,
                cl_linkage(f.linkage),
                &signature(module, &f.sig, call_conv),
            )
            .map_err(|e| internal(format!("declaring function `{}`: {e}", f.name)))
        })
        .collect::<Result<_, _>>()?;
    let data_ids: Vec<cranelift_module::DataId> = module
        .data
        .iter()
        .map(|d| {
            // NIR has no read-only flag: constant cells and `em_sched` are written at run time,
            // so all data objects live in writable storage (which also relocates cleanly in PIE).
            cl.declare_data(&d.name, cl_linkage(d.linkage), true, false)
                .map_err(|e| internal(format!("declaring data `{}`: {e}", d.name)))
        })
        .collect::<Result<_, _>>()?;

    let mut ext_func_ids: Vec<Option<cranelift_module::FuncId>> = vec![None; module.externs.len()];
    let mut ext_data_ids: Vec<Option<cranelift_module::DataId>> = vec![None; module.externs.len()];
    for (e, ext) in module.externs.iter().enumerate() {
        match extern_kinds[e] {
            Some(ExternKind::Func) => {
                let sig = signature(module, &ext.sig, call_conv);
                let id = if let Some(i) = module.functions.iter().position(|f| f.name == ext.name) {
                    if module.functions[i].sig != ext.sig {
                        return Err(internal(format!(
                            "conflicting declaration of function `{}`",
                            ext.name
                        )));
                    }
                    func_ids[i]
                } else {
                    cl.declare_function(&ext.name, Linkage::Import, &sig)
                        .map_err(|err| {
                            internal(format!("declaring extern `{}`: {err}", ext.name))
                        })?
                };
                ext_func_ids[e] = Some(id);
            }
            Some(ExternKind::Data) => {
                let id = if let Some(i) = module.data.iter().position(|d| d.name == ext.name) {
                    data_ids[i]
                } else {
                    cl.declare_data(&ext.name, Linkage::Import, true, false)
                        .map_err(|err| {
                            internal(format!("declaring extern `{}`: {err}", ext.name))
                        })?
                };
                ext_data_ids[e] = Some(id);
            }
            None => {}
        }
    }

    let mut builder_ctx = FunctionBuilderContext::new();
    for (i, f) in module.functions.iter().enumerate() {
        if f.blocks.is_empty() {
            continue;
        }
        let fid = func_ids[i];
        let mut ctx = cl.make_context();
        ctx.func.name = ir::UserFuncName::user(0, fid.as_u32());
        ctx.func.signature = signature(module, &f.sig, call_conv);
        lower_function(
            f,
            module,
            &func_ids,
            &data_ids,
            &ext_func_ids,
            &ext_data_ids,
            call_conv,
            isa.frontend_config(),
            &mut ctx.func,
            &mut builder_ctx,
            &mut cl,
        )?;
        verifier::verify_function(&ctx.func, isa.as_ref())
            .map_err(|e| internal(format!("Cranelift verifier rejected fn `{}`: {e}", f.name)))?;
        cl.define_function(fid, &mut ctx)
            .map_err(|e| internal(format!("defining `{}`: {e}", f.name)))?;
    }

    for (i, d) in module.data.iter().enumerate() {
        let mut desc = DataDescription::new();
        desc.define(d.bytes.clone().into_boxed_slice());
        desc.set_align(d.align as u64);
        for r in &d.relocs {
            let offset = r.offset;
            match r.target {
                Symbol::Data(target) => {
                    let gv = cl.declare_data_in_data(data_ids[target as usize], &mut desc);
                    desc.write_data_addr(offset, gv, r.addend);
                }
                Symbol::Func(target) => {
                    if r.addend != 0 {
                        return Err(unsupported(
                            "function relocation addend",
                            format!("data `{}`: addend {}", d.name, r.addend),
                        ));
                    }
                    let fr = cl.declare_func_in_data(func_ids[target as usize], &mut desc);
                    desc.write_function_addr(offset, fr);
                }
                Symbol::Extern(target) => {
                    let idx = target as usize;
                    match extern_kinds[idx] {
                        Some(ExternKind::Data) => {
                            let gv = cl.declare_data_in_data(
                                ext_data_ids[idx].ok_or_else(|| {
                                    internal(format!("extern #{} has no data declaration", idx))
                                })?,
                                &mut desc,
                            );
                            desc.write_data_addr(offset, gv, r.addend);
                        }
                        Some(ExternKind::Func) => {
                            if r.addend != 0 {
                                return Err(unsupported(
                                    "function relocation addend",
                                    format!("data `{}`: addend {}", d.name, r.addend),
                                ));
                            }
                            let fr = cl.declare_func_in_data(
                                ext_func_ids[idx].ok_or_else(|| {
                                    internal(format!("extern #{} has no func declaration", idx))
                                })?,
                                &mut desc,
                            );
                            desc.write_function_addr(offset, fr);
                        }
                        None => {
                            return Err(internal(format!(
                                "data `{}` relocates to unused extern #{}",
                                d.name, idx
                            )));
                        }
                    }
                }
            }
        }
        cl.define_data(data_ids[i], &desc)
            .map_err(|e| internal(format!("defining data `{}`: {e}", d.name)))?;
    }

    cl.finish()
        .emit()
        .map_err(|e| internal(format!("emitting ELF object: {e}")))
}

fn target_isa(opt: crate::OptLevel) -> Result<isa::OwnedTargetIsa, EmitError> {
    let mut flags = settings();
    flags
        .set("opt_level", opt.setting())
        .map_err(|e| internal(format!("setting opt_level: {e}")))?;
    let isa = cranelift_native::builder()
        .map_err(|e| internal(format!("no Cranelift backend for the host: {e}")))?
        .finish(cranelift_codegen::settings::Flags::new(flags))
        .map_err(|e| internal(format!("configuring the host ISA: {e}")))?;
    Ok(isa)
}

fn settings() -> cranelift_codegen::settings::Builder {
    cranelift_codegen::settings::builder()
}

fn cl_linkage(l: NirLinkage) -> Linkage {
    match l {
        NirLinkage::Internal => Linkage::Local,
        NirLinkage::External => Linkage::Export,
    }
}

fn cl_type(ty: Ty) -> Option<types::Type> {
    match ty {
        Ty::I32 => Some(types::I32),
        Ty::I64 | Ty::Ptr => Some(types::I64),
        Ty::F64 => Some(types::F64),
        Ty::Void | Ty::Pair | Ty::Agg(_) => None,
    }
}

fn cl_scalar(ty: Scalar) -> types::Type {
    cl_type(ty.ty()).expect("scalar has a value type")
}

/// The Cranelift value types of `ty`, one per NIR leaf.
fn cl_leaves(module: &Module, ty: Ty) -> Vec<types::Type> {
    match ty {
        Ty::Void | Ty::Pair => Vec::new(),
        Ty::Agg(id) => module.aggs[id as usize]
            .leaves
            .iter()
            .map(|&s| cl_scalar(s))
            .collect(),
        t => vec![cl_type(t).expect("non-void scalar type")],
    }
}

fn signature(module: &Module, sig: &Sig, call_conv: CallConv) -> ir::Signature {
    let mut out = ir::Signature::new(call_conv);
    for &p in &sig.params {
        for leaf in cl_leaves(module, p) {
            out.params.push(ir::AbiParam::new(leaf));
        }
    }
    for leaf in cl_leaves(module, sig.ret) {
        out.returns.push(ir::AbiParam::new(leaf));
    }
    if sig.ret == Ty::Pair {
        out.returns.push(ir::AbiParam::new(types::I64));
        out.returns.push(ir::AbiParam::new(types::I64));
    }
    out
}

fn classify_externs(module: &Module) -> Result<Vec<Option<ExternKind>>, EmitError> {
    let mut kinds = vec![None; module.externs.len()];
    let mut record = |e: ExternId, kind: ExternKind| -> Result<(), EmitError> {
        let slot = &mut kinds[e as usize];
        match *slot {
            None => *slot = Some(kind),
            Some(k) if k == kind => {}
            Some(_) => {
                return Err(unsupported(
                    "extern used as both function and data",
                    format!("extern `{}`", module.externs[e as usize].name),
                ));
            }
        }
        Ok(())
    };
    let mut values = Vec::new();
    for f in &module.functions {
        for block in &f.blocks {
            for inst in &block.insts {
                let Inst::Assign { op, .. } = inst;
                if let Op::Call {
                    callee: Callee::Extern(e),
                    ..
                } = op
                {
                    record(*e, ExternKind::Func)?;
                }
                if let Op::AddrOfExtern(e) = op {
                    record(*e, ExternKind::Data)?;
                }
                values.clear();
                op_values(op, &mut values);
                for v in &values {
                    if let Value::Extern(e) = *v {
                        record(e, ExternKind::Data)?;
                    }
                }
            }
            values.clear();
            term_values(&block.term, &mut values);
            for v in &values {
                if let Value::Extern(e) = *v {
                    record(e, ExternKind::Data)?;
                }
            }
        }
    }
    for d in &module.data {
        for r in &d.relocs {
            if let Symbol::Extern(e) = r.target {
                record(e, ExternKind::Data)?;
            }
        }
    }
    Ok(kinds)
}

fn op_values(op: &Op, out: &mut Vec<Value>) {
    match op {
        Op::Agg(args) => out.extend_from_slice(args),
        Op::AggGet { base, .. } => out.push(*base),
        Op::Copy(v)
        | Op::Convert { value: v, .. }
        | Op::Bitcast { value: v, .. }
        | Op::Load { base: v, .. }
        | Op::Un { a: v, .. } => out.push(*v),
        Op::Select { cond, then_, else_ } => out.extend([*cond, *then_, *else_]),
        Op::PtrAdd { base, offset } => out.extend([*base, *offset]),
        Op::IntBin { a, b, .. } | Op::F64Bin { a, b, .. } | Op::Cmp { a, b, .. } => {
            out.extend([*a, *b])
        }
        Op::Store { base, value, .. } => out.extend([*base, *value]),
        Op::Call {
            callee: Callee::Indirect(v),
            args,
            ..
        } => {
            out.push(*v);
            out.extend_from_slice(args);
        }
        Op::Call { args, .. } => out.extend_from_slice(args),
        Op::Phi(incoming) => out.extend(incoming.iter().map(|&(_, v)| v)),
        Op::Const(_)
        | Op::Null
        | Op::AggZero(_)
        | Op::AddrOfData(_)
        | Op::AddrOfFunc(_)
        | Op::AddrOfExtern(_) => {}
    }
}

fn term_values(term: &Term, out: &mut Vec<Value>) {
    match term {
        Term::BrIf { cond, .. } => out.push(*cond),
        Term::Switch { on, .. } => out.push(*on),
        Term::Return(values) => out.extend_from_slice(values),
        Term::Br(_) | Term::Unreachable => {}
    }
}

struct Lowerer<'a> {
    f: &'a emela_nir::Function,
    f_module: &'a Module,
    /// The Cranelift leaves of each SSA local, populated at its single definition.
    values: Vec<Option<Vec<ir::Value>>>,
    blocks: Vec<ir::Block>,
    cur_block: BlockId,
    func_ids: &'a [cranelift_module::FuncId],
    data_ids: &'a [cranelift_module::DataId],
    ext_func_ids: &'a [Option<cranelift_module::FuncId>],
    ext_data_ids: &'a [Option<cranelift_module::DataId>],
    call_conv: CallConv,
    cl: &'a mut ObjectModule,
    fmod_id: Option<cranelift_module::FuncId>,
}

impl<'a> Lowerer<'a> {
    fn value_leaves(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        v: Value,
    ) -> Result<Vec<ir::Value>, EmitError> {
        Ok(match v {
            Value::Local(l) => self
                .values
                .get(l as usize)
                .and_then(|v| v.clone())
                .ok_or_else(|| {
                    internal(format!(
                        "fn `{}`: local #{l} has no definition",
                        self.f.name
                    ))
                })?,
            Value::Const(c) => vec![self.constant(b, c)],
            Value::Null => vec![b.ins().iconst(types::I64, 0)],
            Value::Data(d) => {
                let gv = self
                    .cl
                    .declare_data_in_func(self.data_ids[d as usize], b.func);
                vec![b.ins().symbol_value(types::I64, gv)]
            }
            Value::Func(g) => {
                let fr = self
                    .cl
                    .declare_func_in_func(self.func_ids[g as usize], b.func);
                vec![b.ins().func_addr(types::I64, fr)]
            }
            Value::Extern(e) => {
                let idx = e as usize;
                if let Some(id) = self.ext_data_ids[idx] {
                    let gv = self.cl.declare_data_in_func(id, b.func);
                    vec![b.ins().symbol_value(types::I64, gv)]
                } else if let Some(id) = self.ext_func_ids[idx] {
                    let fr = self.cl.declare_func_in_func(id, b.func);
                    vec![b.ins().func_addr(types::I64, fr)]
                } else {
                    return Err(internal(format!(
                        "fn `{}`: extern #{} has no declaration",
                        self.f.name, idx
                    )));
                }
            }
        })
    }

    fn value(&mut self, b: &mut FunctionBuilder<'_>, v: Value) -> Result<ir::Value, EmitError> {
        let mut leaves = self.value_leaves(b, v)?;
        if leaves.len() != 1 {
            return Err(internal("expected a scalar value"));
        }
        Ok(leaves.pop().unwrap())
    }

    fn constant(&self, b: &mut FunctionBuilder<'_>, c: Const) -> ir::Value {
        match c {
            Const::I32(n) => b.ins().iconst(types::I32, n as i64),
            Const::I64(n) => b.ins().iconst(types::I64, n),
            Const::F64Bits(bits) => b.ins().f64const(f64::from_bits(bits)),
        }
    }

    fn value_ty(&self, v: Value) -> Result<Ty, EmitError> {
        let ty = match v {
            Value::Local(l) => self.f.local_ty(l).ok_or_else(|| {
                internal(format!("fn `{}`: local #{l} out of range", self.f.name))
            })?,
            Value::Const(c) => c.ty(),
            Value::Null | Value::Data(_) | Value::Func(_) | Value::Extern(_) => Ty::Ptr,
        };
        Ok(ty)
    }

    fn load_store_addr(
        &self,
        b: &mut FunctionBuilder<'_>,
        base: ir::Value,
        offset: i64,
    ) -> (ir::Value, i32) {
        if let Ok(off) = i32::try_from(offset) {
            (base, off)
        } else {
            (b.ins().iadd_imm_s(base, offset), 0)
        }
    }

    fn fmod(&mut self, b: &mut FunctionBuilder<'_>, a: ir::Value, c: ir::Value) -> ir::Value {
        if self.fmod_id.is_none() {
            let mut sig = ir::Signature::new(self.call_conv);
            sig.params.push(ir::AbiParam::new(types::F64));
            sig.params.push(ir::AbiParam::new(types::F64));
            sig.returns.push(ir::AbiParam::new(types::F64));
            self.fmod_id = Some(
                self.cl
                    .declare_function("em_fmod", Linkage::Import, &sig)
                    .expect("declaring em_fmod"),
            );
        }
        let fr = self.cl.declare_func_in_func(self.fmod_id.unwrap(), b.func);
        let inst = b.ins().call(fr, &[a, c]);
        b.inst_results(inst)[0]
    }

    fn lower_inst(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        dst: &[u32],
        op: &Op,
    ) -> Result<(), EmitError> {
        let mut results: Vec<ir::Value> = Vec::with_capacity(dst.len());
        match op {
            Op::Phi(_) => return Ok(()),
            Op::AggZero(id) => {
                for &s in &self.f_module.aggs[*id as usize].leaves {
                    let ty = cl_scalar(s);
                    let zero = if ty == types::F64 {
                        b.ins().f64const(0.0)
                    } else {
                        b.ins().iconst(ty, 0)
                    };
                    results.push(zero);
                }
            }
            Op::Const(c) => results.push(self.constant(b, *c)),
            Op::Null => results.push(b.ins().iconst(types::I64, 0)),
            Op::AddrOfData(d) => {
                let gv = self
                    .cl
                    .declare_data_in_func(self.data_ids[*d as usize], b.func);
                results.push(b.ins().symbol_value(types::I64, gv));
            }
            Op::AddrOfFunc(g) => {
                let fr = self
                    .cl
                    .declare_func_in_func(self.func_ids[*g as usize], b.func);
                results.push(b.ins().func_addr(types::I64, fr));
            }
            Op::AddrOfExtern(e) => results.push(self.value(b, Value::Extern(*e))?),
            Op::Agg(values) => {
                for &v in values {
                    results.push(self.value(b, v)?);
                }
            }
            Op::AggGet { base, index } => {
                let leaves = self.value_leaves(b, *base)?;
                let v = *leaves
                    .get(*index as usize)
                    .ok_or_else(|| internal("agg_get index out of range"))?;
                results.push(v);
            }
            Op::Copy(v) => results.extend(self.value_leaves(b, *v)?),
            Op::Select { cond, then_, else_ } => {
                let c = self.value(b, *cond)?;
                let t = self.value_leaves(b, *then_)?;
                let f = self.value_leaves(b, *else_)?;
                if t.len() != f.len() {
                    return Err(internal("select arms have different leaf counts"));
                }
                for (t, f) in t.into_iter().zip(f) {
                    results.push(b.ins().select(c, t, f));
                }
            }
            Op::Convert { value, to } => {
                let v = self.value(b, *value)?;
                let src_ty = self.value_ty(*value)?;
                let src_cl = cl_type(src_ty).ok_or_else(|| internal("convert of void value"))?;
                let dst_cl = cl_scalar(*to);
                let out = if src_cl == dst_cl {
                    v
                } else {
                    match (src_cl, dst_cl) {
                        (types::I32, types::I64) => b.ins().uextend(dst_cl, v),
                        (types::I64, types::I32) => b.ins().ireduce(dst_cl, v),
                        (types::I32 | types::I64, types::F64) => b.ins().fcvt_from_sint(dst_cl, v),
                        _ => {
                            return Err(unsupported(
                                "Op::Convert",
                                format!("{} -> {}", src_ty.name(), to.name()),
                            ));
                        }
                    }
                };
                results.push(out);
            }
            Op::Bitcast { value, to } => {
                let v = self.value(b, *value)?;
                let dst_cl = cl_scalar(*to);
                let out = if b.func.dfg.value_type(v) == dst_cl {
                    v
                } else {
                    b.ins().bitcast(dst_cl, MEM, v)
                };
                results.push(out);
            }
            Op::PtrAdd { base, offset } => {
                let a = self.value(b, *base)?;
                let o = self.value(b, *offset)?;
                results.push(b.ins().iadd(a, o));
            }
            Op::IntBin { op, ty, a, b: rhs } => {
                let cl_ty = cl_scalar(*ty);
                let lhs = self.value(b, *a)?;
                let mut r = self.value(b, *rhs)?;
                if matches!(op, IntBinOp::Shl | IntBinOp::Shr | IntBinOp::UShr) {
                    r = b.ins().band_imm_s(r, (cl_ty.bits() - 1) as i64);
                }
                let out = match op {
                    IntBinOp::Add => b.ins().iadd(lhs, r),
                    IntBinOp::Sub => b.ins().isub(lhs, r),
                    IntBinOp::Mul => b.ins().imul(lhs, r),
                    IntBinOp::SDiv => b.ins().sdiv(lhs, r),
                    IntBinOp::SRem => b.ins().srem(lhs, r),
                    IntBinOp::UDiv => b.ins().udiv(lhs, r),
                    IntBinOp::URem => b.ins().urem(lhs, r),
                    IntBinOp::BitAnd => b.ins().band(lhs, r),
                    IntBinOp::BitOr => b.ins().bor(lhs, r),
                    IntBinOp::BitXor => b.ins().bxor(lhs, r),
                    IntBinOp::Shl => b.ins().ishl(lhs, r),
                    IntBinOp::Shr => b.ins().sshr(lhs, r),
                    IntBinOp::UShr => b.ins().ushr(lhs, r),
                };
                results.push(out);
            }
            Op::F64Bin { op, a, b: rhs } => {
                let lhs = self.value(b, *a)?;
                let r = self.value(b, *rhs)?;
                let out = match op {
                    emela_nir::F64BinOp::Add => b.ins().fadd(lhs, r),
                    emela_nir::F64BinOp::Sub => b.ins().fsub(lhs, r),
                    emela_nir::F64BinOp::Mul => b.ins().fmul(lhs, r),
                    emela_nir::F64BinOp::Div => b.ins().fdiv(lhs, r),
                    emela_nir::F64BinOp::Rem => self.fmod(b, lhs, r),
                };
                results.push(out);
            }
            Op::Un { op, ty, a } => {
                let v = self.value(b, *a)?;
                let out = match op {
                    UnOp::Neg => {
                        if cl_scalar(*ty) == types::F64 {
                            b.ins().fneg(v)
                        } else {
                            b.ins().ineg(v)
                        }
                    }
                    UnOp::BitNot => b.ins().bnot(v),
                    UnOp::LogNot => {
                        // `!x` is `x == 0` for integers and `x == 0.0` (ordered) for floats.
                        let cmp = if cl_scalar(*ty) == types::F64 {
                            let zero = b.ins().f64const(0.0);
                            b.ins().fcmp(FloatCC::Equal, v, zero)
                        } else {
                            b.ins().icmp_imm_s(IntCC::Equal, v, 0)
                        };
                        b.ins().uextend(types::I32, cmp)
                    }
                };
                results.push(out);
            }
            Op::Cmp { op, ty, a, b: rhs } => {
                use emela_nir::CmpOp;
                let lhs = self.value(b, *a)?;
                let r = self.value(b, *rhs)?;
                let cmp = if cl_scalar(*ty) == types::F64 {
                    let cc = match op {
                        CmpOp::Eq => FloatCC::Equal,
                        CmpOp::Ne => FloatCC::NotEqual,
                        CmpOp::Flt | CmpOp::Lt => FloatCC::LessThan,
                        CmpOp::Fle | CmpOp::Le => FloatCC::LessThanOrEqual,
                        CmpOp::Fgt | CmpOp::Gt => FloatCC::GreaterThan,
                        CmpOp::Fge | CmpOp::Ge => FloatCC::GreaterThanOrEqual,
                        _ => {
                            return Err(unsupported("Op::Cmp", format!("{op:?} on f64")));
                        }
                    };
                    b.ins().fcmp(cc, lhs, r)
                } else {
                    let cc = match op {
                        CmpOp::Eq => IntCC::Equal,
                        CmpOp::Ne => IntCC::NotEqual,
                        CmpOp::Lt => IntCC::SignedLessThan,
                        CmpOp::Le => IntCC::SignedLessThanOrEqual,
                        CmpOp::Gt => IntCC::SignedGreaterThan,
                        CmpOp::Ge => IntCC::SignedGreaterThanOrEqual,
                        CmpOp::Ult => IntCC::UnsignedLessThan,
                        CmpOp::Ule => IntCC::UnsignedLessThanOrEqual,
                        CmpOp::Ugt => IntCC::UnsignedGreaterThan,
                        CmpOp::Uge => IntCC::UnsignedGreaterThanOrEqual,
                        _ => {
                            return Err(unsupported("Op::Cmp", format!("{op:?} on integer")));
                        }
                    };
                    b.ins().icmp(cc, lhs, r)
                };
                results.push(b.ins().uextend(types::I32, cmp));
            }
            Op::Load { ty, base, offset } => {
                let base = self.value(b, *base)?;
                let (addr, off) = self.load_store_addr(b, base, *offset);
                results.push(b.ins().load(cl_scalar(*ty), MEM, addr, off));
            }
            Op::Store {
                ty: _,
                base,
                offset,
                value,
            } => {
                let base = self.value(b, *base)?;
                let val = self.value(b, *value)?;
                let (addr, off) = self.load_store_addr(b, base, *offset);
                b.ins().store(MEM, val, addr, off);
            }
            Op::Call { callee, sig, args } => {
                if args.len() != sig.params.len() {
                    return Err(internal(format!(
                        "fn `{}`: call passes {} args, expected {}",
                        self.f.name,
                        args.len(),
                        sig.params.len()
                    )));
                }
                let mut arg_vals = Vec::new();
                for &a in args {
                    arg_vals.extend(self.value_leaves(b, a)?);
                }
                let inst = match callee {
                    Callee::Direct(g) => {
                        let fr = self
                            .cl
                            .declare_func_in_func(self.func_ids[*g as usize], b.func);
                        b.ins().call(fr, &arg_vals)
                    }
                    Callee::Extern(e) => {
                        let idx = *e as usize;
                        let id = self.ext_func_ids[idx].ok_or_else(|| {
                            internal(format!(
                                "fn `{}`: extern #{} is not a function",
                                self.f.name, idx
                            ))
                        })?;
                        let fr = self.cl.declare_func_in_func(id, b.func);
                        b.ins().call(fr, &arg_vals)
                    }
                    Callee::Indirect(v) => {
                        let callee_val = self.value(b, *v)?;
                        let sig_ref =
                            b.func
                                .import_signature(signature(self.f_module, sig, self.call_conv));
                        b.ins().call_indirect(sig_ref, callee_val, &arg_vals)
                    }
                };
                results.extend_from_slice(b.inst_results(inst));
            }
        }
        let mut results = results.into_iter();
        for &local in dst {
            let n = cl_leaves(
                self.f_module,
                self.f.local_ty(local).expect("local in range"),
            )
            .len();
            let leaves = (0..n)
                .map(|_| {
                    results
                        .next()
                        .ok_or_else(|| internal("instruction has too few results"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            self.values[local as usize] = Some(leaves);
        }
        if results.next().is_some() {
            return Err(internal("instruction has too many results"));
        }
        Ok(())
    }

    /// Branch arguments for the phis at `target`, taken from the current block's incoming values.
    fn phi_args(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        target: BlockId,
    ) -> Result<Vec<BlockArg>, EmitError> {
        let f = self.f;
        let mut args = Vec::new();
        for inst in &f.blocks[target as usize].insts {
            let Inst::Assign {
                op: Op::Phi(incoming),
                ..
            } = inst
            else {
                break;
            };
            let Some(&(_, val)) = incoming.iter().find(|(pred, _)| *pred == self.cur_block) else {
                return Err(internal(format!(
                    "fn `{}`: phi in b{target} missing incoming from b{}",
                    f.name, self.cur_block
                )));
            };
            for leaf in self.value_leaves(b, val)? {
                args.push(BlockArg::Value(leaf));
            }
        }
        Ok(args)
    }

    fn lower_term(&mut self, b: &mut FunctionBuilder<'_>, term: &Term) -> Result<(), EmitError> {
        match term {
            Term::Br(t) => {
                let args = self.phi_args(b, *t)?;
                b.ins().jump(self.blocks[*t as usize], &args);
            }
            Term::BrIf { cond, then_, else_ } => {
                let c = self.value(b, *cond)?;
                let then_args = self.phi_args(b, *then_)?;
                let else_args = self.phi_args(b, *else_)?;
                b.ins().brif(
                    c,
                    self.blocks[*then_ as usize],
                    &then_args,
                    self.blocks[*else_ as usize],
                    &else_args,
                );
            }
            Term::Switch {
                on,
                ty,
                cases,
                default,
            } => {
                let scrutinee = self.value(b, *on)?;
                if cl_scalar(*ty) != b.func.dfg.value_type(scrutinee) {
                    return Err(internal(format!(
                        "fn `{}`: switch type mismatch",
                        self.f.name
                    )));
                }
                // Linear comparison chain; works for both i32 and i64 and for sparse keys.
                for &(key, target) in cases {
                    let cmp = b.ins().icmp_imm_s(IntCC::Equal, scrutinee, key);
                    let args = self.phi_args(b, target)?;
                    let next = b.create_block();
                    b.ins()
                        .brif(cmp, self.blocks[target as usize], &args, next, &[]);
                    b.switch_to_block(next);
                }
                let args = self.phi_args(b, *default)?;
                b.ins().jump(self.blocks[*default as usize], &args);
            }
            Term::Return(values) => {
                let mut vals = Vec::new();
                for &v in values {
                    vals.extend(self.value_leaves(b, v)?);
                }
                b.ins().return_(&vals);
            }
            Term::Unreachable => {
                b.ins().trap(TrapCode::user(1).expect("user trap code 1"));
            }
        }
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_function(
    f: &emela_nir::Function,
    f_module: &Module,
    func_ids: &[cranelift_module::FuncId],
    data_ids: &[cranelift_module::DataId],
    ext_func_ids: &[Option<cranelift_module::FuncId>],
    ext_data_ids: &[Option<cranelift_module::DataId>],
    call_conv: CallConv,
    frontend_config: isa::TargetFrontendConfig,
    func: &mut ir::Function,
    builder_ctx: &mut FunctionBuilderContext,
    cl: &mut ObjectModule,
) -> Result<(), EmitError> {
    let mut builder = FunctionBuilder::new(func, builder_ctx);
    // Create the NIR entry first so it is Cranelift's `block0`, carrying the signature parameters.
    // Each phi at a block start becomes one Cranelift block parameter.
    let entry = f.entry;
    let mut block_ids: Vec<Option<ir::Block>> = vec![None; f.blocks.len()];
    block_ids[entry as usize] = Some(builder.create_block());
    for slot in &mut block_ids {
        if slot.is_none() {
            *slot = Some(builder.create_block());
        }
    }
    let blocks: Vec<ir::Block> = block_ids.into_iter().map(Option::unwrap).collect();
    builder.append_block_params_for_function_params(blocks[entry as usize]);
    let func_params: Vec<ir::Value> = builder.block_params(blocks[entry as usize]).to_vec();
    let mut values: Vec<Option<Vec<ir::Value>>> = vec![None; f.locals.len()];
    for (bi, block) in f.blocks.iter().enumerate() {
        for inst in &block.insts {
            let Inst::Assign {
                dst,
                op: Op::Phi(_),
            } = inst
            else {
                break;
            };
            let params: Vec<ir::Value> =
                cl_leaves(f_module, f.local_ty(dst[0]).expect("phi local in range"))
                    .into_iter()
                    .map(|ty| builder.append_block_param(blocks[bi], ty))
                    .collect();
            values[dst[0] as usize] = Some(params);
        }
    }

    let mut lower = Lowerer {
        f,
        f_module,
        values,
        blocks: blocks.clone(),
        cur_block: entry,
        func_ids,
        data_ids,
        ext_func_ids,
        ext_data_ids,
        call_conv,
        cl,
        fmod_id: None,
    };

    // Emit blocks in dominator-tree preorder so that every dominating definition is lowered before
    // any of its uses (NIR block indices need not follow the dominator order, e.g. state-machine
    // resume blocks are created before the dispatch blocks that dominate them).
    let order = emela_nir::dom_preorder(f);
    for &bi in &order {
        let block = &f.blocks[bi as usize];
        let cl_block = blocks[bi as usize];
        lower.cur_block = bi;
        builder.switch_to_block(cl_block);
        if bi == entry {
            // NIR invariant: parameters are locals `0..sig.params.len()`, flattened per leaf.
            let mut pi = 0;
            for (i, &ty) in f.sig.params.iter().enumerate() {
                let n = cl_leaves(f_module, ty).len();
                lower.values[i] = Some(func_params[pi..pi + n].to_vec());
                pi += n;
            }
        }
        for inst in &block.insts {
            let Inst::Assign { dst, op } = inst;
            lower.lower_inst(&mut builder, dst, op)?;
        }
        lower.lower_term(&mut builder, &block.term)?;
    }
    builder.seal_all_blocks();
    builder.finalize(frontend_config);
    Ok(())
}
