//! Lowers the supported subset of [`emela_lir::Module`] to LLVM IR.
//!
//! The lowering is intentionally direct: LIR is already in ANF with explicit structured control
//! flow, so each statement maps to a short sequence of LLVM instructions. All LIR variables are
//! held in entry-block `alloca`s and accessed with `load` / `store` (see the crate rustdoc for why
//! this avoids phi construction). [`OptLevel::Less`](crate::OptLevel::Less) and above promote them
//! with `mem2reg`.

use std::collections::HashMap;

use emela_lir::{
    Callee, Const, Function as LirFunction, LabelId, Module as LirModule, Operand, PrimOp, PrimTy,
    Repr, Seq, SeqId, Stmt, Term, Value, VarId, repr_of,
};
use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::{Linkage, Module};
use inkwell::types::{BasicMetadataTypeEnum, BasicType, BasicTypeEnum, FunctionType};
use inkwell::values::{
    BasicMetadataValueEnum, BasicValueEnum, FunctionValue, GlobalValue, IntValue, PointerValue,
    ValueKind,
};
use la_arena::Idx;

use crate::Error;

fn unsupported(feature: &str, detail: impl Into<String>) -> Error {
    Error::Unsupported {
        feature: feature.to_owned(),
        detail: detail.into(),
    }
}

fn internal(detail: impl Into<String>) -> Error {
    Error::Internal(detail.into())
}

pub(super) fn lower_module<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    lir: &LirModule,
) -> Result<(usize, usize), Error> {
    let mut lower = Lowerer {
        context,
        module,
        builder: context.create_builder(),
        lir,
        functions: HashMap::new(),
        strings: HashMap::new(),
        trap: None,
        allocas: Vec::new(),
        fn_value: None,
        controls: Control::default(),
        total_stmts: 0,
    };
    lower.declare_all()?;
    let mut total_functions = 0;
    for (id, f) in lir.functions.iter() {
        if f.body.is_none() {
            continue;
        }
        total_functions += 1;
        lower.lower_function(id, f)?;
    }
    Ok((total_functions, lower.total_stmts))
}

/// Where `Term::Yield` and `Term::Break` send their value.
#[derive(Default)]
struct Control<'ctx> {
    /// `(merge_block, dst_var)` for the innermost sequence that can be left with `yield`.
    yield_to: Option<(BasicBlock<'ctx>, Option<VarId>)>,
    loops: Vec<LoopCtx<'ctx>>,
    blocks: Vec<BlockCtx<'ctx>>,
}

struct LoopCtx<'ctx> {
    header: BasicBlock<'ctx>,
    vars: Vec<VarId>,
}

struct BlockCtx<'ctx> {
    label: LabelId,
    merge: BasicBlock<'ctx>,
    dst: Option<VarId>,
}

struct Lowerer<'ctx, 'm, 'a> {
    context: &'ctx Context,
    module: &'m Module<'ctx>,
    builder: Builder<'ctx>,
    lir: &'a LirModule,
    functions: HashMap<Idx<LirFunction>, FunctionValue<'ctx>>,
    strings: HashMap<String, GlobalValue<'ctx>>,
    trap: Option<FunctionValue<'ctx>>,
    /// Per-function state, indexed by the raw index of a `VarId`.
    allocas: Vec<PointerValue<'ctx>>,
    fn_value: Option<FunctionValue<'ctx>>,
    controls: Control<'ctx>,
    total_stmts: usize,
}

impl<'ctx, 'm, 'a> Lowerer<'ctx, 'm, 'a> {
    fn ptr_type(&self) -> inkwell::types::PointerType<'ctx> {
        self.context.ptr_type(inkwell::AddressSpace::default())
    }

    fn basic_type(&self, repr: Repr, what: &str) -> Result<BasicTypeEnum<'ctx>, Error> {
        Ok(match repr {
            Repr::I32 => self.context.i32_type().into(),
            Repr::I64 => self.context.i64_type().into(),
            Repr::F64 => self.context.f64_type().into(),
            Repr::Ref => self.ptr_type().into(),
            Repr::Void => {
                return Err(unsupported(
                    what,
                    format!("type with no representation: {repr}"),
                ));
            }
        })
    }

    fn fn_type(&self, f: &LirFunction) -> Result<FunctionType<'ctx>, Error> {
        let mut params: Vec<BasicMetadataTypeEnum<'ctx>> = Vec::with_capacity(f.params.len());
        for &v in &f.params {
            let repr = f.vars[v].repr;
            params.push(self.basic_type(repr, "function parameter")?.into());
        }
        let ret_repr = repr_of(&self.lir.core, f.ret);
        Ok(match ret_repr {
            Repr::Void => self.context.void_type().fn_type(&params, false),
            repr => self
                .basic_type(repr, "function return")?
                .fn_type(&params, false),
        })
    }

    /// The symbol name of an LIR function. External declarations use the host name from their
    /// `@external` binding when there is one for the native/C target.
    fn symbol_name(&self, f: &LirFunction) -> String {
        if f.body.is_none() {
            if let Some(ext) = &f.external {
                let binding = ext
                    .binding("c")
                    .or_else(|| ext.binding("native"))
                    .or_else(|| ext.bindings.first());
                if let Some(binding) = binding {
                    return match &binding.host {
                        emela_core::HostRef::Global(name) => name.clone(),
                        emela_core::HostRef::Import { name, .. } => name.clone(),
                    };
                }
            }
        }
        f.name.clone()
    }

    fn declare_all(&mut self) -> Result<(), Error> {
        for (id, f) in self.lir.functions.iter() {
            if f.suspends {
                return Err(unsupported(
                    "suspends",
                    format!("function `{}` is suspending", f.name),
                ));
            }
            let fn_type = self.fn_type(f)?;
            let name = self.symbol_name(f);
            let linkage = if f.body.is_some() {
                if f.exported {
                    Linkage::External
                } else {
                    Linkage::Internal
                }
            } else {
                Linkage::External
            };
            let value = self.module.add_function(&name, fn_type, Some(linkage));
            self.functions.insert(id, value);
        }
        Ok(())
    }

    fn lower_function(&mut self, id: Idx<LirFunction>, f: &LirFunction) -> Result<(), Error> {
        let value = self.functions[&id];
        self.fn_value = Some(value);
        self.allocas.clear();
        self.controls = Control::default();

        let entry = self.context.append_basic_block(value, "entry");
        self.builder.position_at_end(entry);

        // Entry-block allocas for every variable of the function.
        for (idx, var) in f.vars.iter() {
            let ty = self.basic_type(var.repr, "variable")?;
            let ptr = self
                .builder
                .build_alloca(ty, &format!("{}.addr", var.hint))
                .map_err(|e| internal(format!("alloca for `{}`: {e}", var.hint)))?;
            let slot = u32::from(idx.into_raw()) as usize;
            if slot >= self.allocas.len() {
                self.allocas.resize(slot + 1, ptr);
            }
            self.allocas[slot] = ptr;
        }
        for (i, &v) in f.params.iter().enumerate() {
            let param = value
                .get_nth_param(i as u32)
                .ok_or_else(|| internal(format!("missing parameter {i} of `{}`", f.name)))?;
            param.set_name(&f.vars[v].hint);
            self.builder
                .build_store(self.alloca_for(v), param)
                .map_err(|e| internal(format!("storing parameter: {e}")))?;
        }

        let body = f
            .body
            .ok_or_else(|| unsupported("external function", format!("`{}` has no body", f.name)))?;
        self.emit_seq(f, body)?;

        // A well-formed LIR body always ends with a terminator; if the insertion block is still
        // open (e.g. an empty unreachable merge block), close it.
        if self
            .builder
            .get_insert_block()
            .is_some_and(|b| b.get_terminator().is_none())
        {
            if repr_of(&self.lir.core, f.ret) == Repr::Void {
                self.builder
                    .build_return(None)
                    .map_err(|e| internal(format!("ret void: {e}")))?;
            } else {
                self.builder
                    .build_unreachable()
                    .map_err(|e| internal(format!("unreachable: {e}")))?;
            }
        }
        Ok(())
    }

    fn alloca_for(&self, v: VarId) -> PointerValue<'ctx> {
        self.allocas[u32::from(v.into_raw()) as usize]
    }

    fn position(&self, bb: BasicBlock<'ctx>) {
        self.builder.position_at_end(bb);
    }

    fn load_var(&self, f: &LirFunction, v: VarId) -> Result<BasicValueEnum<'ctx>, Error> {
        let var = &f.vars[v];
        let ty = self.basic_type(var.repr, "variable load")?;
        self.builder
            .build_load(ty, self.alloca_for(v), &var.hint)
            .map_err(|e| internal(format!("load `{}`: {e}", var.hint)))
    }

    fn lower_operand(
        &mut self,
        f: &LirFunction,
        op: &Operand,
        expected: Repr,
    ) -> Result<BasicValueEnum<'ctx>, Error> {
        let value = match op {
            Operand::Var(v) => self.load_var(f, *v)?,
            Operand::Const(c) => self.lower_const(c)?,
        };
        let actual = value_repr(value);
        if actual != expected {
            return Err(internal(format!(
                "operand repr mismatch: expected {expected}, got {actual}"
            )));
        }
        Ok(value)
    }

    fn lower_const(&mut self, c: &Const) -> Result<BasicValueEnum<'ctx>, Error> {
        Ok(match c {
            Const::Int(n) => self.context.i32_type().const_int(*n as u64, true).into(),
            Const::Int64(n) => self.context.i64_type().const_int(*n as u64, true).into(),
            Const::Float(x) => self.context.f64_type().const_float(*x).into(),
            Const::Bool(b) => self
                .context
                .i32_type()
                .const_int(u64::from(*b), false)
                .into(),
            Const::String(s) => self.string_global(s).as_pointer_value().into(),
            Const::Unit => return Err(unsupported("Const::Unit", "unit has no SSA value")),
        })
    }

    fn string_global(&mut self, s: &str) -> GlobalValue<'ctx> {
        if let Some(g) = self.strings.get(s) {
            return *g;
        }
        let bytes = self.context.const_string(s.as_bytes(), true);
        let ty = bytes.get_type();
        let name = format!(".str.{}", self.strings.len());
        let g = self
            .module
            .add_global(ty, Some(inkwell::AddressSpace::default()), &name);
        g.set_initializer(&bytes);
        g.set_constant(true);
        g.set_linkage(Linkage::Private);
        self.strings.insert(s.to_owned(), g);
        g
    }

    fn trap_function(&mut self) -> FunctionValue<'ctx> {
        if let Some(f) = self.trap {
            return f;
        }
        let f = self.module.add_function(
            "llvm.trap",
            self.context.void_type().fn_type(&[], false),
            None,
        );
        self.trap = Some(f);
        f
    }

    fn emit_store(&self, v: VarId, value: BasicValueEnum<'ctx>) -> Result<(), Error> {
        self.builder
            .build_store(self.alloca_for(v), value)
            .map_err(|e| internal(format!("store: {e}")))?;
        Ok(())
    }

    fn emit_seq(&mut self, f: &LirFunction, seq_id: SeqId) -> Result<(), Error> {
        let seq: &Seq = &f.seqs[seq_id];
        for &stmt_id in &seq.stmts {
            self.total_stmts += 1;
            self.emit_stmt(f, &f.stmts[stmt_id])?;
        }
        self.emit_term(f, &seq.term)
    }

    fn emit_stmt(&mut self, f: &LirFunction, stmt: &Stmt) -> Result<(), Error> {
        match stmt {
            Stmt::Let {
                dst,
                value,
                on_defect,
                on_suspend,
            } => {
                if on_defect.is_some() {
                    return Err(unsupported(
                        "on_defect",
                        "defect landings are not implemented",
                    ));
                }
                if on_suspend.is_some() {
                    return Err(unsupported(
                        "on_suspend",
                        "suspension edges are not implemented",
                    ));
                }
                let result = self.emit_value(f, value, *dst)?;
                if let (Some(dst), Some(value)) = (dst, result) {
                    self.emit_store(*dst, value)?;
                }
                Ok(())
            }
            Stmt::If {
                dst,
                cond,
                then,
                else_,
            } => {
                let cond = self.lower_operand(f, cond, Repr::I32)?.into_int_value();
                let zero = self.context.i32_type().const_zero();
                let test = self
                    .builder
                    .build_int_compare(inkwell::IntPredicate::NE, cond, zero, "if.cond")
                    .map_err(|e| internal(format!("if condition: {e}")))?;
                let fn_val = self.fn_value.expect("no current function");
                let then_bb = self.context.append_basic_block(fn_val, "if.then");
                let else_bb = self.context.append_basic_block(fn_val, "if.else");
                let merge_bb = self.context.append_basic_block(fn_val, "if.end");
                self.builder
                    .build_conditional_branch(test, then_bb, else_bb)
                    .map_err(|e| internal(format!("if branch: {e}")))?;

                let saved = self.controls.yield_to;
                self.controls.yield_to = Some((merge_bb, *dst));
                self.position(then_bb);
                self.emit_seq(f, *then)?;
                self.branch_if_open(merge_bb)?;
                self.position(else_bb);
                self.emit_seq(f, *else_)?;
                self.branch_if_open(merge_bb)?;
                self.controls.yield_to = saved;
                self.position(merge_bb);
                Ok(())
            }
            Stmt::Loop {
                dst,
                vars,
                inits,
                body,
            } => {
                if vars.len() != inits.len() {
                    return Err(internal("loop variables and inits differ in length"));
                }
                for (v, op) in vars.iter().zip(inits) {
                    let repr = f.vars[*v].repr;
                    let val = self.lower_operand(f, op, repr)?;
                    self.emit_store(*v, val)?;
                }
                let fn_val = self.fn_value.expect("no current function");
                let header = self.context.append_basic_block(fn_val, "loop.body");
                let merge = self.context.append_basic_block(fn_val, "loop.end");
                self.builder
                    .build_unconditional_branch(header)
                    .map_err(|e| internal(format!("loop entry branch: {e}")))?;
                self.position(header);

                let saved_yield = self.controls.yield_to;
                self.controls.yield_to = Some((merge, *dst));
                self.controls.loops.push(LoopCtx {
                    header,
                    vars: vars.clone(),
                });
                self.emit_seq(f, *body)?;
                self.branch_if_open(header)?;
                self.controls.loops.pop();
                self.controls.yield_to = saved_yield;
                self.position(merge);
                Ok(())
            }
            Stmt::Block { dst, label, body } => {
                let fn_val = self.fn_value.expect("no current function");
                let merge = self.context.append_basic_block(fn_val, "block.end");
                let saved_yield = self.controls.yield_to;
                self.controls.yield_to = Some((merge, *dst));
                self.controls.blocks.push(BlockCtx {
                    label: *label,
                    merge,
                    dst: *dst,
                });
                self.emit_seq(f, *body)?;
                self.branch_if_open(merge)?;
                self.controls.blocks.pop();
                self.controls.yield_to = saved_yield;
                self.position(merge);
                Ok(())
            }
            Stmt::Switch { .. } => Err(unsupported("Stmt::Switch", "switch is not implemented")),
            Stmt::Protect { .. } => Err(unsupported("Stmt::Protect", "protect is not implemented")),
            Stmt::Dup(_) => Err(unsupported(
                "Stmt::Dup",
                "reference counting is not implemented",
            )),
            Stmt::Drop(_) => Err(unsupported(
                "Stmt::Drop",
                "reference counting is not implemented",
            )),
        }
    }

    fn branch_if_open(&self, target: BasicBlock<'ctx>) -> Result<(), Error> {
        if self
            .builder
            .get_insert_block()
            .is_some_and(|b| b.get_terminator().is_none())
        {
            self.builder
                .build_unconditional_branch(target)
                .map_err(|e| internal(format!("branch: {e}")))?;
        }
        Ok(())
    }

    fn emit_value(
        &mut self,
        f: &LirFunction,
        value: &Value,
        dst: Option<VarId>,
    ) -> Result<Option<BasicValueEnum<'ctx>>, Error> {
        match value {
            Value::Const(c) => Ok(match c {
                Const::Unit => None,
                _ => Some(self.lower_const(c)?),
            }),
            Value::Prim { op, ty, args } => Ok(Some(self.emit_prim(f, *op, *ty, args)?)),
            Value::Call {
                callee,
                args,
                suspends,
                on_fail,
            } => {
                if *suspends {
                    return Err(unsupported(
                        "suspends",
                        "suspending calls are not implemented",
                    ));
                }
                if on_fail.is_some() {
                    return Err(unsupported(
                        "on_fail",
                        "failure edges (OnFail) are not implemented",
                    ));
                }
                let id = match callee {
                    Callee::Direct(id) => *id,
                    Callee::Indirect(_) => {
                        return Err(unsupported(
                            "Callee::Indirect",
                            "indirect calls are not implemented",
                        ));
                    }
                    Callee::Op { .. } => {
                        return Err(unsupported(
                            "Callee::Op",
                            "handler operation calls are not implemented",
                        ));
                    }
                };
                let callee_f = &self.lir.functions[id];
                let callee_val = self.functions[&id];
                if args.len() != callee_f.params.len() {
                    return Err(internal(format!(
                        "call to `{}` has {} arguments, expected {}",
                        callee_f.name,
                        args.len(),
                        callee_f.params.len()
                    )));
                }
                let mut call_args: Vec<BasicMetadataValueEnum<'ctx>> =
                    Vec::with_capacity(args.len());
                for (op, &v) in args.iter().zip(&callee_f.params) {
                    let repr = callee_f.vars[v].repr;
                    call_args.push(self.lower_operand(f, op, repr)?.into());
                }
                let site = self
                    .builder
                    .build_call(callee_val, &call_args, &callee_f.name)
                    .map_err(|e| internal(format!("call `{}`: {e}", callee_f.name)))?;
                Ok(match site.try_as_basic_value() {
                    ValueKind::Basic(v) => Some(v),
                    ValueKind::Instruction(_) => None,
                })
            }
            Value::Coerce(v) => {
                let src = &f.vars[*v];
                let dst_repr = dst.map(|d| f.vars[d].repr).unwrap_or(src.repr);
                if src.repr != dst_repr {
                    return Err(unsupported(
                        "Value::Coerce",
                        format!("representation change {} -> {dst_repr}", src.repr),
                    ));
                }
                Ok(Some(self.load_var(f, *v)?))
            }
            other => Err(unsupported_value(other)),
        }
    }

    fn emit_prim(
        &mut self,
        f: &LirFunction,
        op: PrimOp,
        ty: PrimTy,
        args: &[Operand],
    ) -> Result<BasicValueEnum<'ctx>, Error> {
        if ty == PrimTy::String {
            return Err(unsupported(
                "PrimTy::String",
                "string primitives are not implemented",
            ));
        }
        if args.len() != op.arity() {
            return Err(internal(format!(
                "prim {} has {} arguments, expected {}",
                op.symbol(),
                args.len(),
                op.arity()
            )));
        }
        let repr = ty.repr();
        let a = self.lower_operand(f, &args[0], repr)?;
        let name = format!("{}[{}]", op.symbol(), ty.name());

        if op == PrimOp::Not {
            if ty != PrimTy::I32 {
                return Err(unsupported(
                    "PrimOp::Not",
                    format!("not defined on {}", ty.name()),
                ));
            }
            let eq_zero = self
                .builder
                .build_int_compare(
                    inkwell::IntPredicate::EQ,
                    a.into_int_value(),
                    self.context.i32_type().const_zero(),
                    "not",
                )
                .map_err(|e| internal(format!("prim {name}: {e}")))?;
            return Ok(self
                .builder
                .build_int_z_extend(eq_zero, self.context.i32_type(), "not.i32")
                .map_err(|e| internal(format!("prim {name}: {e}")))?
                .into());
        }
        if op == PrimOp::Neg {
            return Ok(match repr {
                Repr::I32 | Repr::I64 => {
                    let mut v = self
                        .builder
                        .build_int_neg(a.into_int_value(), "neg")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?;
                    if ty == PrimTy::U8 {
                        v = self.mask_u8(v)?;
                    }
                    v.into()
                }
                Repr::F64 => self
                    .builder
                    .build_float_neg(a.into_float_value(), "fneg")
                    .map_err(|e| internal(format!("prim {name}: {e}")))?
                    .into(),
                _ => return Err(unsupported("PrimOp::Neg", format!("on {repr}"))),
            });
        }

        let b = self.lower_operand(f, &args[1], repr)?;
        if op.is_comparison() {
            let cmp = match repr {
                Repr::I32 | Repr::I64 => {
                    let signed = !matches!(ty, PrimTy::U32 | PrimTy::U64);
                    let pred = int_predicate(op, signed);
                    self.builder
                        .build_int_compare(pred, a.into_int_value(), b.into_int_value(), "cmp")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?
                }
                Repr::F64 => {
                    let pred = float_predicate(op);
                    self.builder
                        .build_float_compare(
                            pred,
                            a.into_float_value(),
                            b.into_float_value(),
                            "fcmp",
                        )
                        .map_err(|e| internal(format!("prim {name}: {e}")))?
                }
                _ => return Err(unsupported("comparison", format!("on {repr}"))),
            };
            return Ok(self
                .builder
                .build_int_z_extend(cmp, self.context.i32_type(), "cmp.i32")
                .map_err(|e| internal(format!("prim {name}: {e}")))?
                .into());
        }

        match repr {
            Repr::I32 | Repr::I64 => {
                let lhs = a.into_int_value();
                let rhs = b.into_int_value();
                let mut result = match op {
                    PrimOp::Add => self
                        .builder
                        .build_int_add(lhs, rhs, "add")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?,
                    PrimOp::Sub => self
                        .builder
                        .build_int_sub(lhs, rhs, "sub")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?,
                    PrimOp::Mul => self
                        .builder
                        .build_int_mul(lhs, rhs, "mul")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?,
                    PrimOp::Div | PrimOp::Rem => {
                        let signed = !matches!(ty, PrimTy::U32 | PrimTy::U64);
                        self.emit_int_div_rem(op, ty, lhs, rhs, signed, &name)?
                    }
                    _ => return Err(unsupported("PrimOp", format!("{name} on integers"))),
                };
                if ty == PrimTy::U8 {
                    result = self.mask_u8(result)?;
                }
                Ok(result.into())
            }
            Repr::F64 => {
                let lhs = a.into_float_value();
                let rhs = b.into_float_value();
                match op {
                    PrimOp::Add => Ok(self
                        .builder
                        .build_float_add(lhs, rhs, "fadd")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?
                        .into()),
                    PrimOp::Sub => Ok(self
                        .builder
                        .build_float_sub(lhs, rhs, "fsub")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?
                        .into()),
                    PrimOp::Mul => Ok(self
                        .builder
                        .build_float_mul(lhs, rhs, "fmul")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?
                        .into()),
                    PrimOp::Div => Ok(self
                        .builder
                        .build_float_div(lhs, rhs, "fdiv")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?
                        .into()),
                    PrimOp::Rem => Ok(self
                        .builder
                        .build_float_rem(lhs, rhs, "frem")
                        .map_err(|e| internal(format!("prim {name}: {e}")))?
                        .into()),
                    _ => Err(unsupported("PrimOp", format!("{name} on f64"))),
                }
            }
            _ => Err(unsupported("PrimOp", format!("{name} on {repr}"))),
        }
    }

    fn mask_u8(&self, v: IntValue<'ctx>) -> Result<IntValue<'ctx>, Error> {
        let mask = v.get_type().const_int(0xff, false);
        self.builder
            .build_and(v, mask, "u8.mask")
            .map_err(|e| internal(format!("u8 mask: {e}")))
    }

    /// Integer division/remainder traps on a zero divisor (and on the signed `INT_MIN / -1`
    /// overflow), matching the LIR rule that integer division by zero is a defect rather than
    /// yielding LLVM poison.
    fn emit_int_div_rem(
        &mut self,
        op: PrimOp,
        ty: PrimTy,
        lhs: IntValue<'ctx>,
        rhs: IntValue<'ctx>,
        signed: bool,
        name: &str,
    ) -> Result<IntValue<'ctx>, Error> {
        let t = lhs.get_type();
        let zero = t.const_zero();
        let is_zero = self
            .builder
            .build_int_compare(inkwell::IntPredicate::EQ, rhs, zero, "div.zero")
            .map_err(|e| internal(format!("prim {name}: {e}")))?;
        let mut bad = is_zero;
        if signed {
            let min = t.const_int(1 << (t.get_bit_width() - 1), false);
            let neg_one = t.const_all_ones();
            let is_min = self
                .builder
                .build_int_compare(inkwell::IntPredicate::EQ, lhs, min, "div.min")
                .map_err(|e| internal(format!("prim {name}: {e}")))?;
            let is_neg_one = self
                .builder
                .build_int_compare(inkwell::IntPredicate::EQ, rhs, neg_one, "div.neg1")
                .map_err(|e| internal(format!("prim {name}: {e}")))?;
            let overflow = self
                .builder
                .build_and(is_min, is_neg_one, "div.overflow")
                .map_err(|e| internal(format!("prim {name}: {e}")))?;
            bad = self
                .builder
                .build_or(is_zero, overflow, "div.bad")
                .map_err(|e| internal(format!("prim {name}: {e}")))?;
        }
        let fn_val = self.fn_value.expect("no current function");
        let trap_bb = self.context.append_basic_block(fn_val, "div.trap");
        let ok_bb = self.context.append_basic_block(fn_val, "div.ok");
        self.builder
            .build_conditional_branch(bad, trap_bb, ok_bb)
            .map_err(|e| internal(format!("prim {name}: {e}")))?;

        self.position(trap_bb);
        let trap = self.trap_function();
        self.builder
            .build_call(trap, &[], "")
            .map_err(|e| internal(format!("llvm.trap: {e}")))?;
        self.builder
            .build_unreachable()
            .map_err(|e| internal(format!("div trap unreachable: {e}")))?;

        self.position(ok_bb);
        let signed = signed || ty == PrimTy::U8;
        match (op, signed) {
            (PrimOp::Div, true) => self
                .builder
                .build_int_signed_div(lhs, rhs, "sdiv")
                .map_err(|e| internal(format!("prim {name}: {e}"))),
            (PrimOp::Div, false) => self
                .builder
                .build_int_unsigned_div(lhs, rhs, "udiv")
                .map_err(|e| internal(format!("prim {name}: {e}"))),
            (PrimOp::Rem, true) => self
                .builder
                .build_int_signed_rem(lhs, rhs, "srem")
                .map_err(|e| internal(format!("prim {name}: {e}"))),
            (PrimOp::Rem, false) => self
                .builder
                .build_int_unsigned_rem(lhs, rhs, "urem")
                .map_err(|e| internal(format!("prim {name}: {e}"))),
            _ => Err(internal("emit_int_div_rem called with a non-div/rem op")),
        }
    }

    fn emit_term(&mut self, f: &LirFunction, term: &Term) -> Result<(), Error> {
        match term {
            Term::Return(op) => {
                if let Some(op) = op {
                    let repr = repr_of(&self.lir.core, f.ret);
                    if repr == Repr::Void {
                        return Err(internal("return with a value from a void function"));
                    }
                    let v = self.lower_operand(f, op, repr)?;
                    self.builder
                        .build_return(Some(&v))
                        .map_err(|e| internal(format!("return: {e}")))?;
                } else {
                    self.builder
                        .build_return(None)
                        .map_err(|e| internal(format!("ret void: {e}")))?;
                }
                Ok(())
            }
            Term::Yield(op) => {
                let (merge, dst) = self.controls.yield_to.ok_or_else(|| {
                    unsupported("Term::Yield", "yield outside a yielding sequence")
                })?;
                if let (Some(op), Some(dst)) = (op, dst) {
                    let repr = f.vars[dst].repr;
                    let v = self.lower_operand(f, op, repr)?;
                    self.emit_store(dst, v)?;
                }
                self.builder
                    .build_unconditional_branch(merge)
                    .map_err(|e| internal(format!("yield branch: {e}")))?;
                Ok(())
            }
            Term::Break { label, value } => {
                let ctx = self
                    .controls
                    .blocks
                    .iter()
                    .rev()
                    .find(|b| b.label == *label)
                    .ok_or_else(|| unsupported("Term::Break", "break has no enclosing block"))?;
                let (merge, dst) = (ctx.merge, ctx.dst);
                if let (Some(op), Some(dst)) = (value, dst) {
                    let repr = f.vars[dst].repr;
                    let v = self.lower_operand(f, op, repr)?;
                    self.emit_store(dst, v)?;
                }
                self.builder
                    .build_unconditional_branch(merge)
                    .map_err(|e| internal(format!("break branch: {e}")))?;
                Ok(())
            }
            Term::Recur(args) => {
                let ctx = self
                    .controls
                    .loops
                    .last()
                    .ok_or_else(|| unsupported("Term::Recur", "recur outside a loop"))?;
                let (header, vars) = (ctx.header, ctx.vars.clone());
                if args.len() != vars.len() {
                    return Err(internal(format!(
                        "recur has {} arguments, loop has {} variables",
                        args.len(),
                        vars.len()
                    )));
                }
                for (op, v) in args.iter().zip(&vars) {
                    let repr = f.vars[*v].repr;
                    let val = self.lower_operand(f, op, repr)?;
                    self.emit_store(*v, val)?;
                }
                self.builder
                    .build_unconditional_branch(header)
                    .map_err(|e| internal(format!("recur branch: {e}")))?;
                Ok(())
            }
            Term::Unreachable => {
                self.builder
                    .build_unreachable()
                    .map_err(|e| internal(format!("unreachable: {e}")))?;
                Ok(())
            }
            Term::Fail(_) => Err(unsupported(
                "Term::Fail",
                "error propagation is not implemented",
            )),
            Term::Defect(_, _) => Err(unsupported("Term::Defect", "defects are not implemented")),
            Term::Unwind => Err(unsupported(
                "Term::Unwind",
                "defect unwinding is not implemented",
            )),
        }
    }
}

fn value_repr(value: BasicValueEnum<'_>) -> Repr {
    match value {
        BasicValueEnum::IntValue(v) => match v.get_type().get_bit_width() {
            64 => Repr::I64,
            _ => Repr::I32,
        },
        BasicValueEnum::FloatValue(_) => Repr::F64,
        BasicValueEnum::PointerValue(_) => Repr::Ref,
        _ => Repr::Void,
    }
}

fn int_predicate(op: PrimOp, signed: bool) -> inkwell::IntPredicate {
    use inkwell::IntPredicate;
    match (op, signed) {
        (PrimOp::Eq, _) => IntPredicate::EQ,
        (PrimOp::Ne, _) => IntPredicate::NE,
        (PrimOp::Lt, true) => IntPredicate::SLT,
        (PrimOp::Lt, false) => IntPredicate::ULT,
        (PrimOp::Le, true) => IntPredicate::SLE,
        (PrimOp::Le, false) => IntPredicate::ULE,
        (PrimOp::Gt, true) => IntPredicate::SGT,
        (PrimOp::Gt, false) => IntPredicate::UGT,
        (PrimOp::Ge, true) => IntPredicate::SGE,
        (PrimOp::Ge, false) => IntPredicate::UGE,
        _ => unreachable!("not an integer comparison"),
    }
}

fn float_predicate(op: PrimOp) -> inkwell::FloatPredicate {
    use inkwell::FloatPredicate;
    match op {
        PrimOp::Eq => FloatPredicate::OEQ,
        PrimOp::Ne => FloatPredicate::UNE,
        PrimOp::Lt => FloatPredicate::OLT,
        PrimOp::Le => FloatPredicate::OLE,
        PrimOp::Gt => FloatPredicate::OGT,
        PrimOp::Ge => FloatPredicate::OGE,
        _ => unreachable!("not a float comparison"),
    }
}

fn unsupported_value(value: &Value) -> Error {
    let (feature, detail) = match value {
        Value::Builtin { op, .. } => ("Value::Builtin", format!("{op:?}")),
        Value::Make { ctor, .. } => ("Value::Make", format!("ctor {ctor:?}")),
        Value::Field { index, .. } => ("Value::Field", format!("field {index}")),
        Value::Tag(_) => ("Value::Tag", "enum tag".into()),
        Value::Tuple(_) => ("Value::Tuple", "tuple allocation".into()),
        Value::TupleGet { index, .. } => ("Value::TupleGet", format!("index {index}")),
        Value::List { .. } => ("Value::List", "list allocation".into()),
        Value::ListIsEmpty(_) => ("Value::ListIsEmpty", "list check".into()),
        Value::ListHead(_) => ("Value::ListHead", "list head".into()),
        Value::ListTail(_) => ("Value::ListTail", "list tail".into()),
        Value::FnRef(_) => ("Value::FnRef", "function reference".into()),
        Value::Closure(_) => ("Value::Closure", "nested closure".into()),
        Value::MakeClosure { .. } => ("Value::MakeClosure", "closure record".into()),
        Value::EnvGet { .. } => ("Value::EnvGet", "closure environment".into()),
        Value::EvLookup { .. } => ("Value::EvLookup", "effect evidence".into()),
        Value::EvExtend { .. } => ("Value::EvExtend", "effect evidence".into()),
        Value::Handler { .. } => ("Value::Handler", "handler value".into()),
        Value::Fiber { op, .. } => ("Value::Fiber", format!("{op:?}")),
        Value::IsError { .. } => ("Value::IsError", "error discrimination".into()),
        Value::AsError { .. } => ("Value::AsError", "error cast".into()),
        Value::Runtime { op, .. } => ("Value::Runtime", format!("{op:?}")),
        _ => unreachable!("supported values are handled above"),
    };
    unsupported(feature, detail)
}
