//! Lowering from the Emela LIR to Cranelift IR.
//!
//! Decisions made by this prototype (all observable behavior belongs in `spec/`, not here):
//!
//! - `Repr::Ref` is represented as `types::I64`, i.e. a raw 64-bit pointer. No heap objects,
//!   reference counting or host runtime are implemented, so any LIR value that actually needs a
//!   heap object (`String`, `Make`, `Tuple`, `List`, closures, evidence tables, ...) is rejected
//!   with [`Error::Unsupported`]. Passing a `ref` parameter through a function and calling a
//!   `Callee::Direct` with `ref` arguments does work, however.
//! - Signed integer operations (`sdiv`, `srem`, `slt`, ...) are used for `PrimTy::I32`,
//!   `PrimTy::Pos`, `PrimTy::I64` and `PrimTy::U8`; unsigned ones (`udiv`, `urem`, `ult`, ...)
//!   for `PrimTy::U32` and `PrimTy::U64`. `Pos` need not avoid wrapping; wrapping is fine.
//!   `U8` masks the low 8 bits after `Add`/`Sub`/`Mul` and otherwise behaves as `I32`.
//! - Integer division by zero and `MIN / -1` trap using Cranelift's `sdiv`/`udiv` instructions;
//!   the Emela defect semantics of `div`/`rem` is not implemented.
//! - LIR variables are mapped one-to-one to `cranelift_frontend::Variable`s. Structured control
//!   flow (`If`, `Loop`, `Block`) uses a per-statement join `Block` as the destination of
//!   `Term::Yield` (and, for a `Block`, of `Term::Break`); `Loop` variables are redefined at
//!   the loop header on `Term::Recur`. All blocks are sealed once at the end of the function via
//!   `FunctionBuilder::seal_all_blocks`, which is simple but less precise than eager sealing.

use cranelift_codegen::ir::{
    self, InstBuilder,
    condcodes::{FloatCC, IntCC},
    types,
};
use cranelift_codegen::isa::{self, CallConv};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use emela_core::{External, HostRef};
use emela_lir::{
    Callee, Const, FnId, Function, Module, Operand, PrimOp, PrimTy, Repr, Seq, SeqId, Stmt, Term,
    Value, VarId, repr_of,
};

use crate::{Error, internal, ix, unsupported};

/// Map a LIR representation to its Cranelift value type.
pub(crate) fn cl_type(repr: Repr) -> Option<types::Type> {
    match repr {
        Repr::I32 => Some(types::I32),
        Repr::I64 => Some(types::I64),
        Repr::F64 => Some(types::F64),
        // A reference is a raw host pointer in this prototype.
        Repr::Ref => Some(types::I64),
        Repr::Void => None,
    }
}

fn prim_cl_type(ty: PrimTy) -> Result<types::Type, Error> {
    if ty == PrimTy::String {
        return Err(unsupported(
            "PrimTy::String",
            "string contents and string comparisons need a heap representation",
        ));
    }
    cl_type(ty.repr())
        .ok_or_else(|| internal(format!("primitive type {} has void repr", ty.name())))
}

/// Linker symbol of a LIR function. External declarations may name a host symbol explicitly;
/// otherwise the LIR name is used verbatim.
pub(crate) fn symbol_name(f: &Function) -> String {
    if let Some(external) = &f.external
        && let Some(name) = external_host_name(external)
    {
        return name;
    }
    f.name.clone()
}

fn external_host_name(external: &External) -> Option<String> {
    let binding = external
        .binding("native")
        .or_else(|| external.binding("c"))
        .or_else(|| external.binding("wasm"))
        .or_else(|| external.binding("js"))?;
    match &binding.host {
        HostRef::Global(name) => Some(name.clone()),
        HostRef::Import { name, .. } => Some(name.clone()),
    }
}

/// Cranelift signature of every LIR function, indexed by `FnId`.
pub(crate) fn signatures(
    module: &Module,
    call_conv: CallConv,
) -> Result<Vec<ir::Signature>, Error> {
    let mut result = Vec::with_capacity(module.functions.len());
    for (_, f) in module.functions.iter() {
        let mut sig = ir::Signature::new(call_conv);
        for &var in &f.params {
            let v = &f.vars[var];
            let ty = cl_type(v.repr).ok_or_else(|| {
                internal(format!(
                    "fn {}: parameter `{}` has void repr",
                    f.name, v.hint
                ))
            })?;
            sig.params.push(ir::AbiParam::new(ty));
        }
        if let Some(ret) = cl_type(repr_of(&module.core, f.ret)) {
            sig.returns.push(ir::AbiParam::new(ret));
        }
        result.push(sig);
    }
    Ok(result)
}

/// Build one Cranelift `ir::Function` from a LIR `Function`.
///
/// `declare_callee` returns a `FuncRef` for a direct LIR callee and registers its signature in
/// `func`; the caller supplies it so that this lowering can be shared between object emission
/// (through `cranelift_module::Module::declare_func_in_func`) and IR dumping.
pub(crate) fn lower_function(
    module: &Module,
    f: &Function,
    signatures: &[ir::Signature],
    frontend_config: isa::TargetFrontendConfig,
    func: &mut ir::Function,
    builder_ctx: &mut FunctionBuilderContext,
    mut declare_callee: impl FnMut(FnId, &mut ir::Function) -> ir::FuncRef,
) -> Result<(), Error> {
    if f.suspends {
        return Err(unsupported(
            "suspending functions",
            format!("fn {} may suspend", f.name),
        ));
    }
    if f.defects {
        return Err(unsupported(
            "defects",
            format!("fn {} may raise a defect", f.name),
        ));
    }
    if f.env.is_some() {
        return Err(unsupported(
            "lifted closures",
            format!("fn {} has a closure environment", f.name),
        ));
    }
    let body = f
        .body
        .ok_or_else(|| internal(format!("fn {} has no body", f.name)))?;

    let mut var_types = Vec::with_capacity(f.vars.len());
    for (_, v) in f.vars.iter() {
        var_types.push(cl_type(v.repr).ok_or_else(|| {
            internal(format!(
                "fn {}: variable `{}` has void repr",
                f.name, v.hint
            ))
        })?);
    }

    let mut builder = FunctionBuilder::new(func, builder_ctx);
    let vars: Vec<Variable> = var_types
        .iter()
        .map(|&ty| builder.declare_var(ty))
        .collect();
    let labels = vec![None; f.labels.len()];

    let mut lower = Lowerer {
        module,
        f,
        signatures,
        var_types,
        vars,
        labels,
        yield_stack: Vec::new(),
        targeted: std::collections::HashSet::new(),
    };
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    for (i, &param) in f.params.iter().enumerate() {
        let val = builder.block_params(entry)[i];
        builder.def_var(lower.vars[ix(param)], val);
    }
    lower.lower_seq(body, &mut builder, &mut declare_callee)?;
    builder.seal_all_blocks();
    builder.finalize(frontend_config);
    Ok(())
}

#[derive(Clone, Copy)]
struct YieldTarget<'a> {
    block: ir::Block,
    /// The variable to define with the yielded value (at the statement's `dst`, if any).
    dst: Option<VarId>,
    /// Enclosing loop information, inherited through `If` and `Block` for `Term::Recur`.
    loop_header: Option<ir::Block>,
    loop_vars: Option<&'a [VarId]>,
}

#[derive(Clone, Copy)]
struct LabelTarget {
    block: ir::Block,
    dst: Option<VarId>,
}

struct Lowerer<'a> {
    module: &'a Module,
    f: &'a Function,
    signatures: &'a [ir::Signature],
    var_types: Vec<types::Type>,
    vars: Vec<Variable>,
    /// Join block of each `Stmt::Block`, by `LabelId`.
    labels: Vec<Option<LabelTarget>>,
    /// Join destinations of enclosing compound statements, innermost last.
    yield_stack: Vec<YieldTarget<'a>>,
    /// Blocks that have at least one predecessor jump emitted by this lowering.
    targeted: std::collections::HashSet<ir::Block>,
}

/// Whether control can still fall through the current Cranelift block.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Flow {
    Reachable,
    Diverged,
}

impl<'a> Lowerer<'a> {
    fn jump_to(&mut self, b: &mut FunctionBuilder<'_>, target: ir::Block) {
        self.targeted.insert(target);
        b.ins().jump(target, &[]);
    }

    /// Switch to a compound statement's join block. If nothing jumps there, fill it with a trap
    /// and report that control has diverged, so the enclosing sequence's dead tail is skipped.
    fn finish_join(&mut self, b: &mut FunctionBuilder<'_>, join: ir::Block) -> Flow {
        b.switch_to_block(join);
        if self.targeted.contains(&join) {
            Flow::Reachable
        } else {
            b.ins()
                .trap(ir::TrapCode::user(1).expect("user trap code 1"));
            Flow::Diverged
        }
    }

    fn use_operand(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        op: &Operand,
    ) -> Result<Option<ir::Value>, Error> {
        match op {
            Operand::Var(v) => Ok(Some(b.use_var(self.vars[ix(*v)]))),
            Operand::Const(c) => self.lower_const(b, c),
        }
    }

    fn operand_value(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        op: &Operand,
        what: &str,
    ) -> Result<ir::Value, Error> {
        self.use_operand(b, op)?
            .ok_or_else(|| internal(format!("fn {}: void constant used as {what}", self.f.name)))
    }

    fn lower_const(
        &mut self,
        b: &mut FunctionBuilder<'_>,
        c: &Const,
    ) -> Result<Option<ir::Value>, Error> {
        let val = match c {
            Const::Int(i) => b.ins().iconst(types::I32, *i as i64),
            Const::Int64(i) => b.ins().iconst(types::I64, *i),
            Const::Float(f) => b.ins().f64const(*f),
            Const::Bool(flag) => b.ins().iconst(types::I32, i64::from(*flag)),
            Const::Unit => return Ok(None),
            Const::String(s) => {
                return Err(unsupported(
                    "string constants",
                    format!("string literal {s:?} needs a heap representation"),
                ));
            }
        };
        Ok(Some(val))
    }

    fn lower_seq(
        &mut self,
        seq: SeqId,
        b: &mut FunctionBuilder<'_>,
        declare_callee: &mut impl FnMut(FnId, &mut ir::Function) -> ir::FuncRef,
    ) -> Result<Flow, Error> {
        let Seq { stmts, term } = &self.f.seqs[seq];
        for &stmt_id in stmts {
            if self.lower_stmt(stmt_id, b, declare_callee)? == Flow::Diverged {
                // Everything after a diverging statement is unreachable.
                return Ok(Flow::Diverged);
            }
        }
        self.lower_term(term, b)?;
        Ok(Flow::Diverged)
    }

    fn push_yield(&mut self, block: ir::Block, dst: Option<VarId>) {
        let enclosing = self.yield_stack.last().copied();
        self.yield_stack.push(YieldTarget {
            block,
            dst,
            loop_header: enclosing.and_then(|e| e.loop_header),
            loop_vars: enclosing.and_then(|e| e.loop_vars),
        });
    }

    fn lower_stmt(
        &mut self,
        stmt_id: emela_lir::StmtId,
        b: &mut FunctionBuilder<'_>,
        declare_callee: &mut impl FnMut(FnId, &mut ir::Function) -> ir::FuncRef,
    ) -> Result<Flow, Error> {
        match &self.f.stmts[stmt_id] {
            Stmt::Let {
                dst,
                value,
                on_defect,
                on_suspend,
            } => {
                if on_defect.is_some() {
                    return Err(unsupported("defect landings", "Let.on_defect"));
                }
                if on_suspend.is_some() {
                    return Err(unsupported("suspend landings", "Let.on_suspend"));
                }
                let expected_repr = dst.map(|d| self.f.vars[d].repr);
                let val = self.lower_value(value, b, declare_callee, expected_repr)?;
                if let Some(dst) = *dst {
                    let val = val.ok_or_else(|| {
                        internal(format!(
                            "fn {}: void value bound to a variable",
                            self.f.name
                        ))
                    })?;
                    if self.var_types[ix(dst)] != b.func.dfg.value_type(val) {
                        return Err(internal(format!(
                            "fn {}: type mismatch in Let for variable {}",
                            self.f.name, self.f.vars[dst].hint
                        )));
                    }
                    b.def_var(self.vars[ix(dst)], val);
                }
            }
            Stmt::If {
                dst,
                cond,
                then,
                else_,
            } => {
                let cond = self.operand_value(b, cond, "if condition")?;
                if b.func.dfg.value_type(cond) != types::I32 {
                    return Err(internal(format!(
                        "fn {}: if condition is not i32",
                        self.f.name
                    )));
                }
                let then_block = b.create_block();
                let else_block = b.create_block();
                let join = b.create_block();
                b.ins().brif(cond, then_block, &[], else_block, &[]);

                self.push_yield(join, *dst);
                b.switch_to_block(then_block);
                self.lower_seq(*then, b, declare_callee)?;
                b.switch_to_block(else_block);
                self.lower_seq(*else_, b, declare_callee)?;
                self.yield_stack.pop();
                return Ok(self.finish_join(b, join));
            }
            Stmt::Loop {
                dst,
                vars,
                inits,
                body,
            } => {
                if vars.len() != inits.len() {
                    return Err(internal(format!(
                        "fn {}: loop vars/inits length mismatch",
                        self.f.name
                    )));
                }
                // Evaluate all initializers before defining any loop variable.
                let init_vals = inits
                    .iter()
                    .map(|op| self.operand_value(b, op, "loop initializer"))
                    .collect::<Result<Vec<_>, _>>()?;
                for (&v, &val) in vars.iter().zip(&init_vals) {
                    if self.var_types[ix(v)] != b.func.dfg.value_type(val) {
                        return Err(internal(format!(
                            "fn {}: loop initializer type mismatch for {}",
                            self.f.name, self.f.vars[v].hint
                        )));
                    }
                    b.def_var(self.vars[ix(v)], val);
                }
                let header = b.create_block();
                let exit = b.create_block();
                self.jump_to(b, header);

                self.yield_stack.push(YieldTarget {
                    block: exit,
                    dst: *dst,
                    loop_header: Some(header),
                    loop_vars: Some(vars.as_slice()),
                });
                b.switch_to_block(header);
                self.lower_seq(*body, b, declare_callee)?;
                self.yield_stack.pop();
                return Ok(self.finish_join(b, exit));
            }
            Stmt::Block { dst, label, body } => {
                let join = b.create_block();
                if self.labels[ix(*label)].is_some() {
                    return Err(internal(format!(
                        "fn {}: label {} defined twice",
                        self.f.name, self.f.labels[*label].hint
                    )));
                }
                self.labels[ix(*label)] = Some(LabelTarget {
                    block: join,
                    dst: *dst,
                });
                self.push_yield(join, *dst);
                self.lower_seq(*body, b, declare_callee)?;
                self.yield_stack.pop();
                return Ok(self.finish_join(b, join));
            }
            Stmt::Switch {
                dst,
                on,
                cases,
                default,
            } => {
                return self.lower_switch(*dst, on, cases, *default, b, declare_callee);
            }
            Stmt::Protect { .. } => {
                return Err(unsupported("Stmt::Protect", "cleanups are not implemented"));
            }
            Stmt::Dup(_) => {
                return Err(unsupported(
                    "Stmt::Dup",
                    "reference counting is not implemented",
                ));
            }
            Stmt::Drop(_) => {
                return Err(unsupported(
                    "Stmt::Drop",
                    "reference counting is not implemented",
                ));
            }
        }
        Ok(Flow::Reachable)
    }

    /// Lower a `Stmt::Switch` as a linear chain of equality tests, sharing the Cranelift block
    /// for cases whose bodies are the same LIR `SeqId`.
    fn lower_switch(
        &mut self,
        dst: Option<VarId>,
        on: &emela_lir::SwitchOn,
        cases: &[emela_lir::Case],
        default: Option<SeqId>,
        b: &mut FunctionBuilder<'_>,
        declare_callee: &mut impl FnMut(FnId, &mut ir::Function) -> ir::FuncRef,
    ) -> Result<Flow, Error> {
        use emela_lir::{CaseKey, SwitchOn};
        let join = b.create_block();
        let (scrutinee, scrut_ty) = match *on {
            SwitchOn::Lit(v) => (b.use_var(self.vars[ix(v)]), self.var_types[ix(v)]),
            SwitchOn::Tag(v) => {
                if self.var_types[ix(v)] != types::I32 {
                    return Err(unsupported(
                        "Stmt::Switch::Tag on a heap enum",
                        "tag of a Ref enum needs enum memory layout",
                    ));
                }
                (b.use_var(self.vars[ix(v)]), types::I32)
            }
        };

        // Canonical switch cases with identical bodies use distinct `SeqId`s holding equal
        // `Seq`s; share one Cranelift block for them.
        let mut body_blocks: Vec<(SeqId, ir::Block)> = Vec::new();
        for case in cases {
            if !body_blocks
                .iter()
                .any(|(seq, _)| self.f.seqs[*seq] == self.f.seqs[case.body])
            {
                body_blocks.push((case.body, b.create_block()));
            }
        }
        let default_block = default.map(|_| b.create_block());
        let block_of = |seq: SeqId| -> ir::Block {
            body_blocks
                .iter()
                .find(|(s, _)| self.f.seqs[*s] == self.f.seqs[seq])
                .map(|(_, blk)| *blk)
                .expect("every case body has a block")
        };

        // `(key value, body block)` pairs in case order.
        let mut checks: Vec<(ir::Value, ir::Block)> = Vec::new();
        for case in cases {
            for key in &case.keys {
                let key_val = match (*on, key) {
                    (SwitchOn::Lit(_), CaseKey::Lit(Const::Int(i))) => {
                        b.ins().iconst(scrut_ty, *i as i64)
                    }
                    (SwitchOn::Lit(_), CaseKey::Lit(Const::Int64(i))) => {
                        b.ins().iconst(scrut_ty, *i)
                    }
                    (SwitchOn::Lit(_), CaseKey::Lit(Const::Bool(flag))) => {
                        b.ins().iconst(scrut_ty, i64::from(*flag))
                    }
                    (SwitchOn::Tag(_), CaseKey::Variant(idx)) => {
                        b.ins().iconst(types::I32, *idx as i64)
                    }
                    _ => {
                        return Err(internal(format!(
                            "fn {}: unsupported switch key {key:?}",
                            self.f.name
                        )));
                    }
                };
                checks.push((key_val, block_of(case.body)));
            }
        }

        for (key_val, target) in &checks {
            let cmp = b.ins().icmp(IntCC::Equal, scrutinee, *key_val);
            let next = b.create_block();
            b.ins().brif(cmp, *target, &[], next, &[]);
            b.switch_to_block(next);
        }
        if let Some(default_block) = default_block {
            self.jump_to(b, default_block);
        } else {
            // An exhaustive switch without default cannot reach this point.
            b.ins()
                .trap(ir::TrapCode::user(1).expect("user trap code 1"));
        }

        self.push_yield(join, dst);
        for (seq, block) in &body_blocks {
            b.switch_to_block(*block);
            self.lower_seq(*seq, b, declare_callee)?;
        }
        if let Some(seq) = default {
            b.switch_to_block(default_block.expect("default has a block"));
            self.lower_seq(seq, b, declare_callee)?;
        }
        self.yield_stack.pop();
        Ok(self.finish_join(b, join))
    }

    fn lower_term(&mut self, term: &Term, b: &mut FunctionBuilder<'_>) -> Result<(), Error> {
        match term {
            Term::Return(None) => {
                b.ins().return_(&[]);
            }
            Term::Return(Some(op)) => {
                let val = self.operand_value(b, op, "return value")?;
                b.ins().return_(&[val]);
            }
            Term::Yield(op) => {
                let target = *self.yield_stack.last().ok_or_else(|| {
                    internal(format!(
                        "fn {}: Yield outside a compound statement",
                        self.f.name
                    ))
                })?;
                if let Some(dst) = target.dst {
                    let val = op
                        .as_ref()
                        .map(|o| self.operand_value(b, o, "yield value"))
                        .transpose()?;
                    let val = val.ok_or_else(|| {
                        internal(format!(
                            "fn {}: Yield without value for a statement with dst",
                            self.f.name
                        ))
                    })?;
                    b.def_var(self.vars[ix(dst)], val);
                }
                self.jump_to(b, target.block);
            }
            Term::Break { label, value } => {
                let target = self.labels[ix(*label)].ok_or_else(|| {
                    internal(format!("fn {}: Break to undefined label", self.f.name))
                })?;
                if let Some(dst) = target.dst {
                    let val = value
                        .as_ref()
                        .map(|o| self.operand_value(b, o, "break value"))
                        .transpose()?;
                    let val = val.ok_or_else(|| {
                        internal(format!(
                            "fn {}: Break without value for a block with dst",
                            self.f.name
                        ))
                    })?;
                    b.def_var(self.vars[ix(dst)], val);
                }
                self.jump_to(b, target.block);
            }
            Term::Recur(args) => {
                let target = *self
                    .yield_stack
                    .last()
                    .ok_or_else(|| internal(format!("fn {}: Recur outside a loop", self.f.name)))?;
                let header = target
                    .loop_header
                    .ok_or_else(|| internal(format!("fn {}: Recur outside a loop", self.f.name)))?;
                let vars = target
                    .loop_vars
                    .ok_or_else(|| internal(format!("fn {}: Recur outside a loop", self.f.name)))?;
                if vars.len() != args.len() {
                    return Err(internal(format!(
                        "fn {}: Recur arity mismatch",
                        self.f.name
                    )));
                }
                // Evaluate all operands before redefining loop variables.
                let vals = args
                    .iter()
                    .map(|op| self.operand_value(b, op, "recur argument"))
                    .collect::<Result<Vec<_>, _>>()?;
                for (&v, &val) in vars.iter().zip(&vals) {
                    if self.var_types[ix(v)] != b.func.dfg.value_type(val) {
                        return Err(internal(format!(
                            "fn {}: Recur argument type mismatch for {}",
                            self.f.name, self.f.vars[v].hint
                        )));
                    }
                    b.def_var(self.vars[ix(v)], val);
                }
                self.jump_to(b, header);
            }
            Term::Unreachable => {
                // User trap code 1 stands for "unreachable" until Cranelift defines a reserved one.
                b.ins()
                    .trap(ir::TrapCode::user(1).expect("user trap code 1"));
            }
            Term::Fail(_) => {
                return Err(unsupported(
                    "Term::Fail",
                    "error propagation is not implemented",
                ));
            }
            Term::Defect(_, _) => {
                return Err(unsupported("Term::Defect", "defects are not implemented"));
            }
            Term::Unwind => {
                return Err(unsupported(
                    "Term::Unwind",
                    "defect unwinding is not implemented",
                ));
            }
        }
        Ok(())
    }

    fn lower_value(
        &mut self,
        value: &Value,
        b: &mut FunctionBuilder<'_>,
        declare_callee: &mut impl FnMut(FnId, &mut ir::Function) -> ir::FuncRef,
        expected_repr: Option<Repr>,
    ) -> Result<Option<ir::Value>, Error> {
        match value {
            Value::Const(c) => self.lower_const(b, c),
            Value::Prim { op, ty, args } => self.lower_prim(*op, *ty, args, b).map(Some),
            Value::Call {
                callee,
                args,
                suspends,
                on_fail,
            } => {
                if *suspends {
                    return Err(unsupported("suspending calls", "Value::Call.suspends"));
                }
                if on_fail.is_some() {
                    return Err(unsupported("failure edges", "Value::Call.on_fail"));
                }
                let fid = match callee {
                    Callee::Direct(fid) => *fid,
                    Callee::Indirect(_) => {
                        return Err(unsupported("indirect calls", "Callee::Indirect"));
                    }
                    Callee::Op { .. } => {
                        return Err(unsupported("effect operation calls", "Callee::Op"));
                    }
                };
                let sig = &self.signatures[ix(fid)];
                if args.len() != sig.params.len() {
                    return Err(internal(format!(
                        "fn {}: call to {} passes {} args, expected {}",
                        self.f.name,
                        self.module.functions[fid].name,
                        args.len(),
                        sig.params.len()
                    )));
                }
                let arg_vals = args
                    .iter()
                    .map(|op| self.operand_value(b, op, "call argument"))
                    .collect::<Result<Vec<_>, _>>()?;
                let func_ref = declare_callee(fid, b.func);
                let inst = b.ins().call(func_ref, &arg_vals);
                Ok(b.inst_results(inst).first().copied())
            }
            Value::Coerce(v) => {
                // In this prototype coercions with matching representations are identity;
                // coercions involving `Any` (boxing/unboxing) are rejected.
                if let Some(expected) = expected_repr
                    && self.f.vars[*v].repr != expected
                {
                    return Err(unsupported(
                        "representation-changing Coerce",
                        format!(
                            "fn {}: coercion from {} to {} (Any boxing)",
                            self.f.name, self.f.vars[*v].repr, expected
                        ),
                    ));
                }
                Ok(Some(b.use_var(self.vars[ix(*v)])))
            }
            Value::Builtin { op, .. } => Err(unsupported("Value::Builtin", format!("{op:?}"))),
            Value::Make { ctor, .. } => Err(unsupported("Value::Make", format!("{ctor:?}"))),
            Value::Field { .. } => Err(unsupported("Value::Field", "enum field access")),
            Value::Tag(_) => Err(unsupported("Value::Tag", "enum tag access")),
            Value::Tuple(_) => Err(unsupported("Value::Tuple", "tuple construction")),
            Value::TupleGet { .. } => Err(unsupported("Value::TupleGet", "tuple element access")),
            Value::List { .. } => Err(unsupported("Value::List", "list construction")),
            Value::ListIsEmpty(_) => Err(unsupported("Value::ListIsEmpty", "list test")),
            Value::ListHead(_) => Err(unsupported("Value::ListHead", "list head")),
            Value::ListTail(_) => Err(unsupported("Value::ListTail", "list tail")),
            Value::FnRef(_) => Err(unsupported(
                "Value::FnRef",
                "first-class function reference",
            )),
            Value::Closure(_) => Err(unsupported("Value::Closure", "nested closure")),
            Value::MakeClosure { .. } => Err(unsupported("Value::MakeClosure", "closure record")),
            Value::EnvGet { .. } => Err(unsupported("Value::EnvGet", "closure capture")),
            Value::EvLookup { .. } => Err(unsupported("Value::EvLookup", "evidence lookup")),
            Value::EvExtend { .. } => Err(unsupported("Value::EvExtend", "evidence table")),
            Value::Handler { .. } => Err(unsupported("Value::Handler", "effect handler")),
            Value::Fiber { op, .. } => Err(unsupported("Value::Fiber", format!("{op:?}"))),
            Value::IsError { .. } => Err(unsupported("Value::IsError", "error tag test")),
            Value::AsError { .. } => Err(unsupported("Value::AsError", "error cast")),
            Value::Runtime { op, .. } => Err(unsupported("Value::Runtime", op.name())),
        }
    }

    fn lower_prim(
        &mut self,
        op: PrimOp,
        ty: PrimTy,
        args: &[Operand],
        b: &mut FunctionBuilder<'_>,
    ) -> Result<ir::Value, Error> {
        if args.len() != op.arity() {
            return Err(internal(format!(
                "fn {}: prim `{}` on {} got {} args, expected {}",
                self.f.name,
                op.symbol(),
                ty.name(),
                args.len(),
                op.arity()
            )));
        }
        let cl_ty = prim_cl_type(ty)?;
        let is_float = cl_ty == types::F64;
        let is_unsigned = matches!(ty, PrimTy::U32 | PrimTy::U64);
        let mask_u8 = ty == PrimTy::U8 && matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul);

        let lhs = self.operand_value(b, &args[0], "prim operand")?;
        let rhs = if args.len() == 2 {
            Some(self.operand_value(b, &args[1], "prim operand")?)
        } else {
            None
        };
        let rhs = || rhs.expect("binary prim has two operands");
        let result = match op {
            PrimOp::Add => {
                if is_float {
                    b.ins().fadd(lhs, rhs())
                } else {
                    b.ins().iadd(lhs, rhs())
                }
            }
            PrimOp::Sub => {
                if is_float {
                    b.ins().fsub(lhs, rhs())
                } else {
                    b.ins().isub(lhs, rhs())
                }
            }
            PrimOp::Mul => {
                if is_float {
                    b.ins().fmul(lhs, rhs())
                } else {
                    b.ins().imul(lhs, rhs())
                }
            }
            PrimOp::Div => {
                if is_float {
                    b.ins().fdiv(lhs, rhs())
                } else if is_unsigned {
                    b.ins().udiv(lhs, rhs())
                } else {
                    b.ins().sdiv(lhs, rhs())
                }
            }
            PrimOp::Rem => {
                if is_float {
                    return Err(unsupported(
                        "floating-point Rem",
                        "Cranelift has no frem instruction",
                    ));
                } else if is_unsigned {
                    b.ins().urem(lhs, rhs())
                } else {
                    b.ins().srem(lhs, rhs())
                }
            }
            PrimOp::Neg => {
                if is_float {
                    b.ins().fneg(lhs)
                } else {
                    b.ins().ineg(lhs)
                }
            }
            PrimOp::Not => {
                if cl_ty != types::I32 {
                    return Err(internal(format!("fn {}: Not on non-i32", self.f.name)));
                }
                let cmp = b.ins().icmp_imm_s(IntCC::Equal, lhs, 0);
                b.ins().uextend(types::I32, cmp)
            }
            PrimOp::Eq | PrimOp::Ne | PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge => {
                let cmp = if is_float {
                    b.ins().fcmp(float_comparison_cond(op), lhs, rhs())
                } else {
                    b.ins()
                        .icmp(int_comparison_cond(op, is_unsigned), lhs, rhs())
                };
                // Scalar comparisons return an I8 truthy value; LIR comparisons give an i32.
                b.ins().uextend(types::I32, cmp)
            }
        };
        Ok(if mask_u8 {
            b.ins().band_imm_u(result, 0xff)
        } else {
            result
        })
    }
}

fn int_comparison_cond(op: PrimOp, is_unsigned: bool) -> IntCC {
    match (op, is_unsigned) {
        (PrimOp::Eq, _) => IntCC::Equal,
        (PrimOp::Ne, _) => IntCC::NotEqual,
        (PrimOp::Lt, true) => IntCC::UnsignedLessThan,
        (PrimOp::Le, true) => IntCC::UnsignedLessThanOrEqual,
        (PrimOp::Gt, true) => IntCC::UnsignedGreaterThan,
        (PrimOp::Ge, true) => IntCC::UnsignedGreaterThanOrEqual,
        (PrimOp::Lt, false) => IntCC::SignedLessThan,
        (PrimOp::Le, false) => IntCC::SignedLessThanOrEqual,
        (PrimOp::Gt, false) => IntCC::SignedGreaterThan,
        (PrimOp::Ge, false) => IntCC::SignedGreaterThanOrEqual,
        _ => unreachable!("not an integer comparison: {op:?}"),
    }
}

fn float_comparison_cond(op: PrimOp) -> FloatCC {
    match op {
        PrimOp::Eq => FloatCC::Equal,
        PrimOp::Ne => FloatCC::NotEqual,
        PrimOp::Lt => FloatCC::LessThan,
        PrimOp::Le => FloatCC::LessThanOrEqual,
        PrimOp::Gt => FloatCC::GreaterThan,
        PrimOp::Ge => FloatCC::GreaterThanOrEqual,
        _ => unreachable!("not a float comparison: {op:?}"),
    }
}
