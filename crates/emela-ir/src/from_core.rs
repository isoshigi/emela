//! Lowering a monomorphic Core IR subset into the fact-preserving SSA fragment.
//!
//! The subset covers the real hot functions of the fannkuch-redux and n-body
//! benchmarks after Core lowering, loopification and the Array fusion passes:
//! scalar Int/Bool/Float arithmetic and comparisons, strict Float negation and
//! external `sqrt`, records and tuples, single-variant and multi-variant enums,
//! direct calls (inlined), loops with `Recur`, `if`/`match`, array allocation,
//! guarded reads, and `Array.set` lowered to a bounds guard plus an explicit
//! ownership-discriminated copy-on-write branch.
//!
//! Lowering preserves Core evaluation order (call by value, left to right),
//! strict Float operation order, defect order and conditional evaluation. A
//! recognized Core bounds-check shape (`if 0 <= i && i < Array.size(a) { let
//! x = load_unchecked(a, i); x } else { panic(..) }`) becomes an explicit
//! `Guard` terminator, a defect block and `ArrayGet` behind that guard. Every
//! `Array.set` becomes a bounds `Guard` feeding an `OwnershipUnique` branch
//! whose arms are `ArraySetUnique` and `ArraySetCopy`, joining through an
//! explicit block parameter.
//!
//! The lowering never invents proof facts. It attaches the mandatory type,
//! representation and provenance, the deterministic element layout of every
//! array type, `Unique` only on results whose contract establishes it (`alloc`,
//! `ArraySetUnique`, `ArraySetCopy`), `Shared` on input array parameters, array
//! values extracted from aggregates or arrays, and `Share` results, `Owned` on
//! other array tokens, and the contract effects and defect rows. It does not
//! attach index range facts, static sizes beyond the allocation contracts, or
//! prove indexed reads with `ArrayGetProven`.
//!
//! Unsupported recursion, indirect/effect calls, other external functions,
//! failures, handlers, closures, lists, and unguarded `load_unchecked` calls
//! return structured [`LowerError`]s.

use std::fmt;

use emela_core::{
    Builtin, Callee as CoreCallee, Expr, FnId, HostRef, Lit, Local, Module as CoreModule, Pat,
    Type as CoreType, TypeId as CoreTypeId, Typer,
};
use rustc_hash::FxHashMap;
use smol_str::SmolStr;

use crate::facts::*;
use crate::ir::*;

/// The category of a lowering failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LowerErrorKind {
    /// A Core construct or type outside the supported monomorphic subset.
    UnsupportedFeature,
    /// A direct or mutual recursion cycle remains after Core loopification.
    RecursiveCall,
    /// The input Core module is inconsistent with the expected typing or shape.
    InvalidCore,
    /// The Core value type and the expected SSA operand type disagree.
    TypeMismatch,
}

/// A structured error from lowering Core into the fact-preserving SSA fragment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowerError {
    /// The function being lowered when the error was reported.
    pub function: SmolStr,
    pub kind: LowerErrorKind,
    /// What failed, naming the Core construct or value when available.
    pub message: String,
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "fn {}: {}", self.function, self.message)
    }
}

impl std::error::Error for LowerError {}

/// Lowers one monomorphic Core function, inlining its non-recursive direct
/// callees. Returns a verified-shaped [`Function`] or a structured error.
pub fn lower_function(core: &CoreModule, root: FnId) -> Result<Function, Vec<LowerError>> {
    Lowerer::new(core, root)
        .and_then(|mut l| l.run(root))
        .map_err(|e| vec![e])
}

/// Lowers each root function independently, in root order. If any root fails,
/// every collected error is returned and no partial result is produced.
pub fn lower_monomorphic(
    core: &CoreModule,
    roots: &[FnId],
) -> Result<Vec<Function>, Vec<LowerError>> {
    let mut out = Vec::with_capacity(roots.len());
    let mut errors = Vec::new();
    for &root in roots {
        match lower_function(core, root) {
            Ok(function) => out.push(function),
            Err(mut e) => errors.append(&mut e),
        }
    }
    if errors.is_empty() {
        Ok(out)
    } else {
        Err(errors)
    }
}

/// A loop currently being lowered; `Recur` branches back to its header block.
struct LoopTarget {
    header: BlockId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UseCtx {
    /// The value is only inspected or borrowed.
    Value,
    /// The value's owning token is transferred to the consumer.
    Consume,
}

fn ix<T>(id: la_arena::Idx<T>) -> usize {
    u32::from(id.into_raw()) as usize
}

struct Lowerer<'a> {
    core: &'a CoreModule,
    typer: Typer<'a>,
    root_name: SmolStr,
    f: Function,
    cur: Option<BlockId>,
    next_token: u32,
    next_block: usize,
    next_value: usize,
    locals: FxHashMap<Local, ValueId>,
    local_depth: FxHashMap<Local, usize>,
    remaining_uses: FxHashMap<Local, usize>,
    call_stack: Vec<FnId>,
    loop_stack: Vec<LoopTarget>,
}

impl<'a> Lowerer<'a> {
    fn new(core: &'a CoreModule, root: FnId) -> Result<Self, LowerError> {
        let name = core.functions[root].name.clone();
        Ok(Lowerer {
            core,
            typer: Typer::new(core),
            root_name: SmolStr::from(name.as_str()),
            f: Function::new(name, Type::Int),
            cur: None,
            next_token: 0,
            next_block: 0,
            next_value: 0,
            locals: FxHashMap::default(),
            local_depth: FxHashMap::default(),
            remaining_uses: FxHashMap::default(),
            call_stack: Vec::new(),
            loop_stack: Vec::new(),
        })
    }

    fn current_name(&self) -> SmolStr {
        self.call_stack
            .last()
            .map(|f| SmolStr::from(self.core.functions[*f].name.as_str()))
            .unwrap_or_else(|| self.root_name.clone())
    }

    fn err(&self, kind: LowerErrorKind, message: impl Into<String>) -> LowerError {
        LowerError {
            function: self.current_name(),
            kind,
            message: message.into(),
        }
    }

    fn err_at<T>(&self, kind: LowerErrorKind, message: impl Into<String>) -> Result<T, LowerError> {
        Err(self.err(kind, message))
    }

    fn run(&mut self, root: FnId) -> Result<Function, LowerError> {
        let func = &self.core.functions[root];
        if func.external.is_some() {
            return self.err_at(
                LowerErrorKind::UnsupportedFeature,
                format!(
                    "external function `{}` cannot be a lowering root",
                    func.name
                ),
            );
        }
        if func.fails || func.suspends || func.constant {
            return self.err_at(
                LowerErrorKind::UnsupportedFeature,
                format!(
                    "function `{}` has failure, suspension or constant semantics outside the supported subset",
                    func.name
                ),
            );
        }
        let ret_core_ty = func.ret;
        let ret_ty = if ret_core_ty == CoreTypeId::NEVER {
            return self.err_at(
                LowerErrorKind::UnsupportedFeature,
                format!("function `{}` returns Never", func.name),
            );
        } else {
            self.core_type(ret_core_ty)?
        };
        self.f.ret_ty = ret_ty;

        let body: &'a Expr = &func.body;
        self.reset_use_counts(body);
        let params = func.params.clone();
        self.call_stack.push(root);
        for p in params {
            let local = &self.core.locals[p];
            let ir_ty = self.core_type(local.ty)?;
            let mut facts = self.weak_facts(&ir_ty);
            facts.provenance = Provenance::Parameter;
            if matches!(ir_ty, Type::Array(_)) {
                // A caller may keep another owning reference to an input array.
                facts.ownership = Some(Ownership::Shared);
            }
            let v = self.f.alloc_value(local.hint.as_str(), facts);
            self.f.params.push(v);
            self.locals.insert(p, v);
            self.local_depth.insert(p, 0);
        }
        self.cur = Some(self.f.entry);
        let result = self.lower_expr_ctx(body, UseCtx::Consume)?;
        if let Some(v) = result {
            let block = self.cur.ok_or_else(|| {
                self.err(LowerErrorKind::InvalidCore, "result after terminated block")
            })?;
            self.f.blocks[block].term = Some(Terminator::Return { value: v });
            self.cur = None;
        }
        self.call_stack.pop();
        Ok(std::mem::replace(
            &mut self.f,
            Function::new("done", Type::Int),
        ))
    }

    // ---------------------------------------------------------------------
    // Facts, types, and instruction emission
    // ---------------------------------------------------------------------

    fn core_type(&self, id: CoreTypeId) -> Result<Type, LowerError> {
        self.core_type_with(id, &[])
    }

    fn core_type_with(&self, id: CoreTypeId, args: &[CoreTypeId]) -> Result<Type, LowerError> {
        let ty = self.typer.ty(id).clone();
        match ty {
            CoreType::Int => Ok(Type::Int),
            CoreType::Float => Ok(Type::Float),
            CoreType::Bool => Ok(Type::Bool),
            CoreType::String => Ok(Type::String),
            CoreType::Unit => Ok(Type::Record(Vec::new())),
            CoreType::Array(elem) => Ok(Type::Array(Box::new(self.core_type_with(elem, args)?))),
            CoreType::Tuple(ts) => {
                let mut fields = Vec::with_capacity(ts.len());
                for t in ts {
                    fields.push(self.core_type_with(t, args)?);
                }
                Ok(Type::Record(fields))
            }
            CoreType::Enum(enum_id, enum_args) => {
                let def = &self.core.enums[enum_id];
                if def.variants.is_empty() {
                    return self.err_at(
                        LowerErrorKind::UnsupportedFeature,
                        format!("enum `{}` has no constructors", def.name),
                    );
                }
                if def.error {
                    return self.err_at(
                        LowerErrorKind::UnsupportedFeature,
                        format!("error enum `{}` is outside the supported subset", def.name),
                    );
                }
                let mut variants = Vec::with_capacity(def.variants.len());
                for variant in &def.variants {
                    let mut fields = Vec::with_capacity(variant.tys.len());
                    for &ft in &variant.tys {
                        fields.push(self.core_type_with(ft, &enum_args)?);
                    }
                    variants.push(fields);
                }
                if variants.len() == 1 {
                    Ok(Type::Record(variants.remove(0)))
                } else {
                    Ok(Type::Sum(variants))
                }
            }
            CoreType::Param(i) => match args.get(i) {
                Some(&arg) => self.core_type_with(arg, &[]),
                None => self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    format!("unsubstituted type parameter {i}"),
                ),
            },
            CoreType::Never => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "a Never-typed value is outside the supported subset",
            ),
            other => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                format!("Core type {other:?} is outside the supported subset"),
            ),
        }
    }

    fn expr_core_type_id(&mut self, e: &'a Expr) -> CoreTypeId {
        self.typer.type_of(e)
    }

    fn expr_type(&mut self, e: &'a Expr) -> Result<Type, LowerError> {
        let id = self.typer.type_of(e);
        self.core_type(id)
    }

    fn weak_facts(&self, ty: &Type) -> Facts {
        let repr = natural_repr(ty);
        let mut facts = Facts::new(ty.clone(), repr);
        facts.provenance = Provenance::Parameter;
        if let Type::Array(elem) = ty {
            facts.ownership = Some(Ownership::Owned);
            facts.element_layout = Some(layout_for_elem(elem));
        }
        facts
    }

    fn inst_facts(&self, ty: Type, repr: Repr) -> Facts {
        let mut facts = Facts::new(ty, repr);
        facts.effects = Some(Row::pure());
        facts.defects = Some(Row::pure());
        facts
    }

    fn array_facts(
        &self,
        elem: &Type,
        ownership: Ownership,
        layout: Option<ArrayElementLayout>,
        sizes: Vec<SizeFact>,
        effects: Row,
        defects: Row,
    ) -> Facts {
        let mut facts = Facts::new(Type::Array(Box::new(elem.clone())), Repr::Ref);
        facts.ownership = Some(ownership);
        facts.element_layout = layout.or_else(|| Some(layout_for_elem(elem)));
        facts.sizes = sizes;
        facts.effects = Some(effects);
        facts.defects = Some(defects);
        facts
    }

    fn value_facts(&self, v: ValueId) -> Facts {
        self.f.values[v].facts.clone()
    }

    fn fresh_hint(&mut self, base: &str) -> SmolStr {
        self.next_value += 1;
        SmolStr::from(format!("{base}{}", self.next_value))
    }

    fn new_block(&mut self, base: &str) -> BlockId {
        self.next_block += 1;
        let name = SmolStr::from(format!("{base}{}", self.next_block));
        self.f.blocks.alloc(Block::new(name))
    }

    fn alloc_value(&mut self, hint: &str, facts: Facts) -> ValueId {
        let hint = self.fresh_hint(hint);
        self.f.alloc_value(hint, facts)
    }

    fn emit(&mut self, result: Option<ValueId>, op: InstOp) {
        let block = self
            .cur
            .expect("lowering emits instructions only in an open block");
        self.f.blocks[block]
            .insts
            .push(Instruction::new(result, op));
    }

    fn emit_inst(&mut self, hint: &str, facts: Facts, op: InstOp) -> ValueId {
        let v = self.alloc_value(hint, facts);
        self.emit(Some(v), op);
        v
    }

    fn add_block_param(&mut self, block: BlockId, hint: &str, ty: &Type) -> ValueId {
        let facts = self.weak_facts(ty);
        let param = self.alloc_value(hint, facts);
        self.f.blocks[block].params.push(param);
        param
    }

    fn set_br(&mut self, block: BlockId, target: BlockId, args: Vec<ValueId>) {
        debug_assert!(self.f.blocks[block].term.is_none());
        self.f.blocks[block].term = Some(Terminator::Br(Branch::new(target, args)));
    }

    fn terminate_current(&mut self, term: Terminator) -> Result<(), LowerError> {
        let block = self.cur.ok_or_else(|| {
            self.err(
                LowerErrorKind::InvalidCore,
                "terminator after terminated block",
            )
        })?;
        debug_assert!(self.f.blocks[block].term.is_none());
        self.f.blocks[block].term = Some(term);
        self.cur = None;
        Ok(())
    }

    fn new_order_token(&mut self) -> OrderToken {
        let token = OrderToken(self.next_token);
        self.next_token += 1;
        token
    }

    fn emit_defect_term(
        &mut self,
        kind: DefectKind,
        message: DefectMessage,
    ) -> Result<(), LowerError> {
        let order = self.new_order_token();
        self.terminate_current(Terminator::Defect(Defect {
            kind,
            order,
            message,
        }))
    }

    fn defect_block(&mut self, base: &str, kind: DefectKind, message: DefectMessage) -> BlockId {
        let block = self.new_block(base);
        let order = self.new_order_token();
        self.f.blocks[block].term = Some(Terminator::Defect(Defect {
            kind,
            order,
            message,
        }));
        block
    }

    fn int_const(&mut self, n: i32) -> ValueId {
        let facts = self.inst_facts(Type::Int, Repr::Scalar(Scalar::I32));
        self.emit_inst("int", facts, InstOp::Const(Const::Int(i64::from(n))))
    }

    fn bool_const(&mut self, b: bool) -> ValueId {
        let facts = self.inst_facts(Type::Bool, Repr::Scalar(Scalar::I32));
        self.emit_inst("bool", facts, InstOp::Const(Const::Bool(b)))
    }

    fn float_const(&mut self, x: f64) -> ValueId {
        let facts = self.inst_facts(Type::Float, Repr::Scalar(Scalar::F64));
        self.emit_inst("float", facts, InstOp::Const(Const::float(x)))
    }

    fn string_const(&mut self, s: &str) -> ValueId {
        let facts = self.inst_facts(Type::String, Repr::Ref);
        self.emit_inst(
            "string",
            facts,
            InstOp::Const(Const::String(SmolStr::from(s))),
        )
    }

    fn emit_binary(
        &mut self,
        op: BinaryOp,
        lhs: ValueId,
        rhs: ValueId,
        result_ty: Type,
    ) -> ValueId {
        let facts = self.inst_facts(result_ty.clone(), natural_repr(&result_ty));
        self.emit_inst("bin", facts, InstOp::Binary { op, lhs, rhs })
    }

    fn emit_float_binary(&mut self, op: FloatOp, lhs: ValueId, rhs: ValueId) -> ValueId {
        let result_ty = if op.is_comparison() {
            Type::Bool
        } else {
            Type::Float
        };
        let facts = self.inst_facts(result_ty.clone(), natural_repr(&result_ty));
        self.emit_inst("fbin", facts, InstOp::FloatBinary { op, lhs, rhs })
    }

    fn emit_array_len(&mut self, array: ValueId) -> ValueId {
        let facts = self.inst_facts(Type::Int, Repr::Scalar(Scalar::I32));
        self.emit_inst("len", facts, InstOp::ArrayLen { array })
    }

    fn emit_unit(&mut self) -> ValueId {
        let ty = Type::Record(Vec::new());
        let facts = self.inst_facts(ty.clone(), Repr::InlineAggregate);
        self.emit_inst("unit", facts, InstOp::RecordNew { fields: Vec::new() })
    }

    fn array_parts(
        &self,
        v: ValueId,
    ) -> Result<(Type, Option<ArrayElementLayout>, Vec<SizeFact>), LowerError> {
        let facts = self.value_facts(v);
        match facts.ty {
            Type::Array(elem) => Ok((*elem, facts.element_layout, facts.sizes)),
            other => self.err_at(
                LowerErrorKind::TypeMismatch,
                format!("expected an array value, found type {other}"),
            ),
        }
    }

    fn weaken_unique_array(&mut self, value: ValueId, hint: &str) -> Result<ValueId, LowerError> {
        let facts = self.value_facts(value);
        if facts.ownership != Some(Ownership::Unique) {
            return Ok(value);
        }
        let ty = facts.ty.clone();
        let target = self.new_block("owned");
        let param = self.add_block_param(target, hint, &ty);
        let block = self.cur.ok_or_else(|| {
            self.err(LowerErrorKind::InvalidCore, "weaken after terminated block")
        })?;
        self.set_br(block, target, vec![value]);
        self.cur = Some(target);
        Ok(param)
    }

    fn bind_local(&mut self, local: Local, value: ValueId) -> Result<(), LowerError> {
        let ty = self.core_type(self.core.locals[local].ty)?;
        let value = if matches!(ty, Type::Array(_)) {
            self.weaken_unique_array(value, "owned")
        } else {
            Ok(value)
        }?;
        self.locals.insert(local, value);
        self.local_depth.insert(local, self.loop_stack.len());
        Ok(())
    }

    fn reset_use_counts(&mut self, body: &'a Expr) {
        let mut counts: FxHashMap<Local, usize> = FxHashMap::default();
        collect_var_counts(body, &mut counts);
        for (local, count) in counts {
            self.remaining_uses.insert(local, count);
        }
    }

    fn emit_share(&mut self, value: ValueId) -> ValueId {
        let source = self.value_facts(value);
        let (elem, ownership, layout, sizes) = match &source.ty {
            Type::Array(elem) => {
                let layout = source.element_layout.clone();
                let sizes = source.sizes.clone();
                ((**elem).clone(), source.ownership, layout, sizes)
            }
            _ => unreachable!("Share is emitted only for arrays"),
        };
        let _ = ownership;
        let facts = self.array_facts(
            &elem,
            Ownership::Shared,
            layout,
            sizes,
            Row::pure(),
            Row::pure(),
        );
        self.emit_inst("share", facts, InstOp::Share { value })
    }

    // ---------------------------------------------------------------------
    // Expressions
    // ---------------------------------------------------------------------

    fn lower_expr_ctx(&mut self, e: &'a Expr, ctx: UseCtx) -> Result<Option<ValueId>, LowerError> {
        match e {
            Expr::Lit(lit) => self.lower_lit(lit).map(Some),
            Expr::Var(local) => self.lower_var(*local, ctx),
            Expr::Let { var, value, body } => self.lower_let(*var, value, body),
            Expr::Call { callee, args, .. } => match callee {
                CoreCallee::Direct { f, .. } => self.lower_direct_call(*f, args),
                CoreCallee::Indirect(_) => self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    "an indirect call is outside the supported subset",
                ),
                CoreCallee::Op { .. } => self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    "an effect operation call is outside the supported subset",
                ),
            },
            Expr::Builtin { op, ty_args, args } => self.lower_builtin(*op, ty_args, args),
            Expr::Ctor { ctor, args, .. } => self.lower_ctor(e, *ctor, args),
            Expr::Field { base, ctor, index } => self.lower_field(base, *ctor, *index),
            Expr::Tuple(elems) => self.lower_tuple(e, elems),
            Expr::If { cond, then, else_ } => {
                if self.matches_bounds_load(cond, then, else_) {
                    self.lower_bounds_load(e, cond, then, else_)
                } else {
                    self.lower_if(e, cond, then, else_)
                }
            }
            Expr::Match { scrutinee, arms } => self.lower_match(e, scrutinee, arms),
            Expr::Binary { op, ty, lhs, rhs } => self.lower_binary(e, *op, *ty, lhs, rhs),
            Expr::Unary { op, ty, operand } => self.lower_unary(*op, *ty, operand),
            Expr::Loop { vars, inits, body } => self.lower_loop(e, vars, inits, body),
            Expr::Recur(args) => self.lower_recur(args),
            Expr::Assert(a) => self.lower_assert(a.as_ref()),
            Expr::Fn { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "a function value is outside the supported subset",
            ),
            Expr::List { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "a List value is outside the supported subset except as Array.from_list input",
            ),
            Expr::Lambda { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "a lambda is outside the supported subset",
            ),
            Expr::Concat(_) => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "string interpolation is outside the supported subset",
            ),
            Expr::Fail(_) => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "failure expressions are outside the supported subset",
            ),
            Expr::Escape { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "escape/failure handling is outside the supported subset",
            ),
            Expr::With { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "with/release is outside the supported subset",
            ),
            Expr::Use { .. } | Expr::Provide { .. } | Expr::Handler { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "effects and handlers are outside the supported subset",
            ),
            Expr::Fiber { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "fiber operations are outside the supported subset",
            ),
        }
    }

    fn lower_lit(&mut self, lit: &Lit) -> Result<ValueId, LowerError> {
        match lit {
            Lit::Int(n) => Ok(self.int_const(*n)),
            Lit::Float(x) => Ok(self.float_const(*x)),
            Lit::Bool(b) => Ok(self.bool_const(*b)),
            Lit::String(s) => Ok(self.string_const(s)),
            Lit::Unit => Ok(self.emit_unit()),
            other => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                format!("literal {other:?} is outside the supported subset"),
            ),
        }
    }

    fn lower_var(&mut self, local: Local, ctx: UseCtx) -> Result<Option<ValueId>, LowerError> {
        let value = match self.locals.get(&local) {
            Some(v) => *v,
            None => {
                return self.err_at(
                    LowerErrorKind::InvalidCore,
                    format!(
                        "local {}%{} is used before it is bound",
                        self.core.locals[local].hint,
                        ix(local)
                    ),
                );
            }
        };
        if let Some(remaining) = self.remaining_uses.get_mut(&local)
            && *remaining > 0
        {
            *remaining -= 1;
        }
        let facts = self.value_facts(value);
        if ctx == UseCtx::Consume && matches!(facts.ty, Type::Array(_)) {
            let remaining = self.remaining_uses.get(&local).copied().unwrap_or(0);
            let depth = self.local_depth.get(&local).copied().unwrap_or(0);
            let repeats_across_iterations = self.loop_stack.len() > depth;
            if remaining > 0 || repeats_across_iterations {
                return Ok(Some(self.emit_share(value)));
            }
        }
        Ok(Some(value))
    }

    fn lower_let(
        &mut self,
        var: Local,
        value: &'a Expr,
        body: &'a Expr,
    ) -> Result<Option<ValueId>, LowerError> {
        let Some(v) = self.lower_expr_ctx(value, UseCtx::Consume)? else {
            return Ok(None);
        };
        self.bind_local(var, v)?;
        self.lower_expr_ctx(body, UseCtx::Consume)
    }

    fn lower_direct_call(
        &mut self,
        f: FnId,
        args: &'a [Expr],
    ) -> Result<Option<ValueId>, LowerError> {
        let callee_name = self.core.functions[f].name.clone();
        let external = self.core.functions[f].external.clone();
        if let Some(external) = external {
            if !is_sqrt_candidate(&callee_name, &external) {
                return self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    format!("external function `{callee_name}` has no fact-preserving lowering"),
                );
            }
            let callee = &self.core.functions[f];
            if callee.fails || callee.suspends || callee.constant {
                return self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    format!(
                        "external `sqrt` function `{callee_name}` must be pure (no failure, suspension or constant semantics)"
                    ),
                );
            }
            if callee.params.len() != 1 {
                return self.err_at(
                    LowerErrorKind::TypeMismatch,
                    format!(
                        "external `sqrt` function `{callee_name}` must take exactly one Float parameter"
                    ),
                );
            }
            let param_ty = self.core.locals[callee.params[0]].ty;
            let ret_ty = callee.ret;
            if self.core_type(param_ty)? != Type::Float || self.core_type(ret_ty)? != Type::Float {
                return self.err_at(
                    LowerErrorKind::TypeMismatch,
                    format!(
                        "external `sqrt` function `{callee_name}` must have signature fn(Float) -> Float"
                    ),
                );
            }
            if !has_expected_sqrt_bindings(&external) {
                return self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    format!(
                        "external `sqrt` function `{callee_name}` has no expected sqrt host binding"
                    ),
                );
            }
            return self.lower_sqrt(args);
        }
        if self.call_stack.contains(&f) {
            return self.err_at(
                LowerErrorKind::RecursiveCall,
                format!(
                    "recursive call to `{callee_name}` remains outside the supported looping subset"
                ),
            );
        }
        let callee = &self.core.functions[f];
        if callee.fails || callee.suspends || callee.constant {
            return self.err_at(
                LowerErrorKind::UnsupportedFeature,
                format!("callee `{callee_name}` has failure, suspension or constant semantics"),
            );
        }
        if callee.params.len() != args.len() {
            return self.err_at(
                LowerErrorKind::InvalidCore,
                format!(
                    "call to `{callee_name}` passes {} arguments, expected {}",
                    args.len(),
                    callee.params.len()
                ),
            );
        }
        let params = callee.params.clone();
        let mut arg_values = Vec::with_capacity(args.len());
        // Arguments are evaluated in the caller context before the callee is entered, so a
        // nested call to the same non-recursive function in an argument is not a recursion.
        for (p, arg) in params.iter().zip(args) {
            let pty = self.core_type(self.core.locals[*p].ty)?;
            let ctx = if matches!(pty, Type::Array(_)) {
                UseCtx::Consume
            } else {
                UseCtx::Value
            };
            let Some(v) = self.lower_expr_ctx(arg, ctx)? else {
                return Ok(None);
            };
            let actual = self.value_facts(v);
            if actual.ty != pty {
                return self.err_at(
                    LowerErrorKind::TypeMismatch,
                    format!(
                        "argument to `{callee_name}` has type {}, expected {pty}",
                        actual.ty
                    ),
                );
            }
            arg_values.push(v);
        }
        self.call_stack.push(f);
        let result = (|| -> Result<Option<ValueId>, LowerError> {
            let body: &'a Expr = &self.core.functions[f].body;
            self.reset_use_counts(body);
            for (p, v) in params.iter().zip(arg_values) {
                self.bind_local(*p, v)?;
            }
            self.lower_expr_ctx(body, UseCtx::Consume)
        })();
        self.call_stack.pop();
        result
    }

    fn lower_sqrt(&mut self, args: &'a [Expr]) -> Result<Option<ValueId>, LowerError> {
        if args.len() != 1 {
            return self.err_at(
                LowerErrorKind::InvalidCore,
                format!("sqrt expects 1 argument, got {}", args.len()),
            );
        }
        let Some(value) = self.lower_expr_ctx(&args[0], UseCtx::Value)? else {
            return Ok(None);
        };
        let facts = self.value_facts(value);
        if facts.ty != Type::Float {
            return self.err_at(
                LowerErrorKind::TypeMismatch,
                format!("sqrt operand has type {}, expected Float", facts.ty),
            );
        }
        let result_facts = self.inst_facts(Type::Float, Repr::Scalar(Scalar::F64));
        let result = self.emit_inst("sqrt", result_facts, InstOp::Sqrt { value });
        Ok(Some(result))
    }

    fn lower_ctor(
        &mut self,
        whole: &'a Expr,
        ctor: emela_core::CtorRef,
        args: &'a [Expr],
    ) -> Result<Option<ValueId>, LowerError> {
        let ty = self.expr_type(whole)?;
        let mut fields = Vec::with_capacity(args.len());
        for arg in args {
            let Some(v) = self.lower_expr_ctx(arg, UseCtx::Consume)? else {
                return Ok(None);
            };
            fields.push(v);
        }
        match &ty {
            Type::Record(field_tys) => {
                if field_tys.len() != fields.len() {
                    return self.err_at(
                        LowerErrorKind::TypeMismatch,
                        format!(
                            "constructor has {} args but record type has {} fields",
                            fields.len(),
                            field_tys.len()
                        ),
                    );
                }
                let facts = self.inst_facts(ty.clone(), Repr::InlineAggregate);
                let result = self.emit_inst("record", facts, InstOp::RecordNew { fields });
                Ok(Some(result))
            }
            Type::Sum(variants) => {
                let Some(expected) = variants.get(ctor.variant) else {
                    return self.err_at(
                        LowerErrorKind::InvalidCore,
                        format!("variant {} is out of range", ctor.variant),
                    );
                };
                if expected.len() != fields.len() {
                    return self.err_at(
                        LowerErrorKind::TypeMismatch,
                        format!(
                            "variant {} has {} fields but constructor passes {}",
                            ctor.variant,
                            expected.len(),
                            fields.len()
                        ),
                    );
                }
                let facts = self.inst_facts(ty.clone(), Repr::Ref);
                let result = self.emit_inst(
                    "enum",
                    facts,
                    InstOp::EnumNew {
                        variant: ctor.variant,
                        fields,
                    },
                );
                Ok(Some(result))
            }
            other => self.err_at(
                LowerErrorKind::TypeMismatch,
                format!("constructor result type is {other}, not a record or sum"),
            ),
        }
    }

    fn lower_field(
        &mut self,
        base: &'a Expr,
        ctor: emela_core::CtorRef,
        index: usize,
    ) -> Result<Option<ValueId>, LowerError> {
        let Some(base_value) = self.lower_expr_ctx(base, UseCtx::Value)? else {
            return Ok(None);
        };
        let base_ty = self.value_facts(base_value).ty;
        match &base_ty {
            Type::Record(fields) => {
                let Some(field_ty) = fields.get(index).cloned() else {
                    return self.err_at(
                        LowerErrorKind::InvalidCore,
                        format!("field {index} is out of range for {base_ty}"),
                    );
                };
                let mut facts = self.inst_facts(field_ty.clone(), natural_repr(&field_ty));
                if matches!(field_ty, Type::Array(_)) {
                    // The base aggregate retains its reference, so the extracted token is shared.
                    facts.ownership = Some(Ownership::Shared);
                    if let Type::Array(elem) = &field_ty {
                        facts.element_layout = Some(layout_for_elem(elem));
                    }
                }
                let v = self.emit_inst(
                    "field",
                    facts,
                    InstOp::RecordGet {
                        base: base_value,
                        index,
                    },
                );
                Ok(Some(v))
            }
            Type::Sum(variants) => {
                let Some(fields) = variants.get(ctor.variant) else {
                    return self.err_at(
                        LowerErrorKind::InvalidCore,
                        format!("variant {} is out of range for {base_ty}", ctor.variant),
                    );
                };
                let Some(field_ty) = fields.get(index).cloned() else {
                    return self.err_at(
                        LowerErrorKind::InvalidCore,
                        format!("field {index} is out of range for variant {}", ctor.variant),
                    );
                };
                let mut facts = self.inst_facts(field_ty.clone(), natural_repr(&field_ty));
                if matches!(field_ty, Type::Array(_)) {
                    // The base aggregate retains its reference, so the extracted token is shared.
                    facts.ownership = Some(Ownership::Shared);
                    if let Type::Array(elem) = &field_ty {
                        facts.element_layout = Some(layout_for_elem(elem));
                    }
                }
                let v = self.emit_inst(
                    "enum_field",
                    facts,
                    InstOp::EnumField {
                        value: base_value,
                        variant: ctor.variant,
                        index,
                    },
                );
                Ok(Some(v))
            }
            other => self.err_at(
                LowerErrorKind::TypeMismatch,
                format!("field access on non-aggregate type {other}"),
            ),
        }
    }

    fn lower_tuple(
        &mut self,
        whole: &'a Expr,
        elems: &'a [Expr],
    ) -> Result<Option<ValueId>, LowerError> {
        let ty = self.expr_type(whole)?;
        let mut fields = Vec::with_capacity(elems.len());
        for elem in elems {
            let Some(v) = self.lower_expr_ctx(elem, UseCtx::Consume)? else {
                return Ok(None);
            };
            fields.push(v);
        }
        match &ty {
            Type::Record(field_tys) if field_tys.len() == fields.len() => {
                let facts = self.inst_facts(ty, Repr::InlineAggregate);
                let v = self.emit_inst("tuple", facts, InstOp::RecordNew { fields });
                Ok(Some(v))
            }
            other => self.err_at(
                LowerErrorKind::TypeMismatch,
                format!(
                    "tuple of {} elements disagrees with lowered type {other}",
                    fields.len()
                ),
            ),
        }
    }

    // ---------------------------------------------------------------------
    // Conditionals, matching, loops
    // ---------------------------------------------------------------------

    fn matches_bounds_load(&self, cond: &Expr, then: &Expr, else_: &Expr) -> bool {
        if !is_panic_expr(else_) {
            return false;
        }
        let Some((array, index)) = extract_load_unchecked(then) else {
            return false;
        };
        if !is_pure_bounds_operand(array) || !is_pure_bounds_operand(index) {
            return false;
        }
        cond_matches_bounds(cond, array, index)
    }

    fn lower_bounds_load(
        &mut self,
        whole: &'a Expr,
        cond: &'a Expr,
        then: &'a Expr,
        else_: &'a Expr,
    ) -> Result<Option<ValueId>, LowerError> {
        let (array_expr, index_expr) = extract_load_unchecked(then).expect("checked by matcher");
        let Some(array_value) = self.lower_expr_ctx(array_expr, UseCtx::Value)? else {
            return Ok(None);
        };
        let Some(index_value) = self.lower_expr_ctx(index_expr, UseCtx::Value)? else {
            return Ok(None);
        };
        // The recognized condition's variable occurrences are replaced by the
        // canonical guard built below; account for them in the static use counts.
        let mut skipped = Vec::new();
        collect_vars(cond, &mut skipped);
        for local in skipped {
            if let Some(remaining) = self.remaining_uses.get_mut(&local)
                && *remaining > 0
            {
                *remaining -= 1;
            }
        }
        let array_facts = self.value_facts(array_value);
        let Type::Array(elem) = array_facts.ty.clone() else {
            return self.err_at(
                LowerErrorKind::TypeMismatch,
                format!("guarded array load operand has type {}", array_facts.ty),
            );
        };
        let index_facts = self.value_facts(index_value);
        if index_facts.ty != Type::Int {
            return self.err_at(
                LowerErrorKind::TypeMismatch,
                format!("array index has type {}, expected Int", index_facts.ty),
            );
        }
        let message = match panic_message(else_) {
            Some(text) => DefectMessage::Static(SmolStr::from(text)),
            None => DefectMessage::None,
        };
        let result = self.emit_guarded_array_get(
            array_value,
            index_value,
            &elem,
            DefectKind::Panic,
            message,
        )?;
        let _ = whole;
        Ok(Some(result))
    }

    fn emit_guarded_array_get(
        &mut self,
        array_value: ValueId,
        index_value: ValueId,
        elem: &Type,
        defect_kind: DefectKind,
        message: DefectMessage,
    ) -> Result<ValueId, LowerError> {
        let zero = self.int_const(0);
        let len = self.emit_array_len(array_value);
        let nonneg = self.emit_binary(BinaryOp::Le, zero, index_value, Type::Bool);
        let in_len = self.emit_binary(BinaryOp::Lt, index_value, len, Type::Bool);
        let bounds = self.emit_binary(BinaryOp::And, nonneg, in_len, Type::Bool);
        let load_block = self.new_block("load");
        let defect = self.defect_block("load_defect", defect_kind, message);
        self.terminate_current(Terminator::Guard {
            cond: bounds,
            pass: Some(Branch::new(load_block, Vec::new())),
            fail: Some(Branch::new(defect, Vec::new())),
        })?;
        self.cur = Some(load_block);
        let mut result_facts = self.inst_facts(elem.clone(), natural_repr(elem));
        result_facts.effects = Some(Row::effects([EffectAtom::ReadMemory]));
        result_facts.defects = Some(Row::pure());
        if matches!(elem, Type::Array(_)) {
            // The source array retains its element reference, so the extracted token is shared.
            result_facts.ownership = Some(Ownership::Shared);
            if let Type::Array(inner) = elem {
                result_facts.element_layout = Some(layout_for_elem(inner));
            }
        }
        let result = self.emit_inst(
            "get",
            result_facts,
            InstOp::ArrayGet {
                array: array_value,
                index: index_value,
                guard: bounds,
            },
        );
        Ok(result)
    }

    fn lower_if(
        &mut self,
        whole: &'a Expr,
        cond: &'a Expr,
        then: &'a Expr,
        else_: &'a Expr,
    ) -> Result<Option<ValueId>, LowerError> {
        let Some(cond_value) = self.lower_expr_ctx(cond, UseCtx::Value)? else {
            return Ok(None);
        };
        if self.value_facts(cond_value).ty != Type::Bool {
            return self.err_at(LowerErrorKind::TypeMismatch, "if condition is not Bool");
        }
        let then_block = self.new_block("then");
        let else_block = self.new_block("else");
        self.terminate_current(Terminator::CondBr {
            cond: cond_value,
            then_branch: Branch::new(then_block, Vec::new()),
            else_branch: Branch::new(else_block, Vec::new()),
        })?;

        self.cur = Some(then_block);
        let then_res = self.lower_expr_ctx(then, UseCtx::Consume)?;
        let then_end = self.cur;
        self.cur = Some(else_block);
        let else_res = self.lower_expr_ctx(else_, UseCtx::Consume)?;
        let else_end = self.cur;

        match (then_res, else_res) {
            (None, None) => {
                self.cur = None;
                Ok(None)
            }
            (Some(tv), None) => {
                self.cur = then_end;
                Ok(Some(tv))
            }
            (None, Some(ev)) => {
                self.cur = else_end;
                Ok(Some(ev))
            }
            (Some(tv), Some(ev)) => {
                let ty = self.expr_type(whole)?;
                let join = self.new_block("if_join");
                let param = self.add_block_param(join, "if", &ty);
                let then_end = then_end.ok_or_else(|| {
                    self.err(LowerErrorKind::InvalidCore, "then branch has no end block")
                })?;
                let else_end = else_end.ok_or_else(|| {
                    self.err(LowerErrorKind::InvalidCore, "else branch has no end block")
                })?;
                self.set_br(then_end, join, vec![tv]);
                self.set_br(else_end, join, vec![ev]);
                self.cur = Some(join);
                Ok(Some(param))
            }
        }
    }

    fn lower_short_circuit(
        &mut self,
        op: emela_core::BinOp,
        lhs: &'a Expr,
        rhs: &'a Expr,
    ) -> Result<Option<ValueId>, LowerError> {
        let Some(lhs_value) = self.lower_expr_ctx(lhs, UseCtx::Value)? else {
            return Ok(None);
        };
        if self.value_facts(lhs_value).ty != Type::Bool {
            return self.err_at(
                LowerErrorKind::TypeMismatch,
                "short-circuit lhs is not Bool",
            );
        }
        let rhs_block = self.new_block("short_rhs");
        let short_block = self.new_block("short_value");
        let (then_branch, else_branch) = match op {
            emela_core::BinOp::And => (
                Branch::new(rhs_block, Vec::new()),
                Branch::new(short_block, Vec::new()),
            ),
            emela_core::BinOp::Or => (
                Branch::new(short_block, Vec::new()),
                Branch::new(rhs_block, Vec::new()),
            ),
            _ => unreachable!(),
        };
        self.terminate_current(Terminator::CondBr {
            cond: lhs_value,
            then_branch,
            else_branch,
        })?;
        self.cur = Some(rhs_block);
        let rhs_res = self.lower_expr_ctx(rhs, UseCtx::Value)?;
        let rhs_end = self.cur;
        let short = op == emela_core::BinOp::Or;
        match rhs_res {
            None => {
                self.cur = Some(short_block);
                let value = self.bool_const(short);
                Ok(Some(value))
            }
            Some(rv) => {
                let rhs_end = rhs_end.ok_or_else(|| {
                    self.err(LowerErrorKind::InvalidCore, "rhs branch has no end block")
                })?;
                let join = self.new_block("short_join");
                let param = self.add_block_param(join, "bool", &Type::Bool);
                self.cur = Some(short_block);
                let short_value = self.bool_const(short);
                self.set_br(short_block, join, vec![short_value]);
                self.set_br(rhs_end, join, vec![rv]);
                self.cur = Some(join);
                Ok(Some(param))
            }
        }
    }

    fn lower_binary(
        &mut self,
        whole: &'a Expr,
        op: emela_core::BinOp,
        ty: emela_core::OpTy,
        lhs: &'a Expr,
        rhs: &'a Expr,
    ) -> Result<Option<ValueId>, LowerError> {
        if matches!(op, emela_core::BinOp::And | emela_core::BinOp::Or) {
            return self.lower_short_circuit(op, lhs, rhs);
        }
        if matches!(op, emela_core::BinOp::Rem) && matches!(ty, emela_core::OpTy::Int) {
            let divisor = match rhs {
                Expr::Lit(Lit::Int(n)) if *n != 0 && *n != -1 => Some(*n),
                _ => None,
            };
            if divisor.is_none() {
                return self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    "Int remainder needs a nonzero constant divisor other than -1; guarded division/remainder is outside this subset",
                );
            }
        }
        let Some(lhs_value) = self.lower_expr_ctx(lhs, UseCtx::Value)? else {
            return Ok(None);
        };
        let Some(rhs_value) = self.lower_expr_ctx(rhs, UseCtx::Value)? else {
            return Ok(None);
        };
        let result = self.lower_binary_values(op, ty, lhs_value, rhs_value)?;
        let _ = whole;
        Ok(Some(result))
    }

    fn lower_binary_values(
        &mut self,
        op: emela_core::BinOp,
        ty: emela_core::OpTy,
        lhs: ValueId,
        rhs: ValueId,
    ) -> Result<ValueId, LowerError> {
        use emela_core::{BinOp as CoreBinOp, OpTy};
        match ty {
            OpTy::Int => match op {
                CoreBinOp::Add => Ok(self.emit_binary(BinaryOp::Add, lhs, rhs, Type::Int)),
                CoreBinOp::Sub => Ok(self.emit_binary(BinaryOp::Sub, lhs, rhs, Type::Int)),
                CoreBinOp::Mul => Ok(self.emit_binary(BinaryOp::Mul, lhs, rhs, Type::Int)),
                CoreBinOp::Rem => Ok(self.emit_binary(BinaryOp::Rem, lhs, rhs, Type::Int)),
                CoreBinOp::Eq => Ok(self.emit_binary(BinaryOp::Eq, lhs, rhs, Type::Bool)),
                CoreBinOp::Ne => Ok(self.emit_binary(BinaryOp::Ne, lhs, rhs, Type::Bool)),
                CoreBinOp::Lt => Ok(self.emit_binary(BinaryOp::Lt, lhs, rhs, Type::Bool)),
                CoreBinOp::Le => Ok(self.emit_binary(BinaryOp::Le, lhs, rhs, Type::Bool)),
                CoreBinOp::Gt => Ok(self.emit_binary(BinaryOp::Gt, lhs, rhs, Type::Bool)),
                CoreBinOp::Ge => Ok(self.emit_binary(BinaryOp::Ge, lhs, rhs, Type::Bool)),
                CoreBinOp::Div | CoreBinOp::And | CoreBinOp::Or => self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    format!("Int binary operation {op:?} is outside the supported subset"),
                ),
            },
            OpTy::Bool => match op {
                CoreBinOp::Eq => Ok(self.emit_binary(BinaryOp::Eq, lhs, rhs, Type::Bool)),
                CoreBinOp::Ne => Ok(self.emit_binary(BinaryOp::Ne, lhs, rhs, Type::Bool)),
                _ => self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    format!("Bool binary operation {op:?} is outside the supported subset"),
                ),
            },
            OpTy::Float => {
                let fop = match op {
                    CoreBinOp::Add => FloatOp::Add,
                    CoreBinOp::Sub => FloatOp::Sub,
                    CoreBinOp::Mul => FloatOp::Mul,
                    CoreBinOp::Div => FloatOp::Div,
                    CoreBinOp::Eq => FloatOp::Eq,
                    CoreBinOp::Ne => FloatOp::Ne,
                    CoreBinOp::Lt => FloatOp::Lt,
                    CoreBinOp::Le => FloatOp::Le,
                    CoreBinOp::Gt => FloatOp::Gt,
                    CoreBinOp::Ge => FloatOp::Ge,
                    CoreBinOp::Rem | CoreBinOp::And | CoreBinOp::Or => {
                        return self.err_at(
                            LowerErrorKind::UnsupportedFeature,
                            format!("Float binary operation {op:?} is not supported"),
                        );
                    }
                };
                Ok(self.emit_float_binary(fop, lhs, rhs))
            }
            other => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                format!("binary operation on {other:?} is outside the supported subset"),
            ),
        }
    }

    fn lower_unary(
        &mut self,
        op: emela_core::UnOp,
        ty: emela_core::OpTy,
        operand: &'a Expr,
    ) -> Result<Option<ValueId>, LowerError> {
        let Some(v) = self.lower_expr_ctx(operand, UseCtx::Value)? else {
            return Ok(None);
        };
        use emela_core::{OpTy, UnOp};
        match (ty, op) {
            (OpTy::Int, UnOp::Neg) => {
                let facts = self.inst_facts(Type::Int, Repr::Scalar(Scalar::I32));
                Ok(Some(self.emit_inst(
                    "neg",
                    facts,
                    InstOp::Unary {
                        op: UnaryOp::Neg,
                        operand: v,
                    },
                )))
            }
            (OpTy::Bool, UnOp::Not) => {
                let facts = self.inst_facts(Type::Bool, Repr::Scalar(Scalar::I32));
                Ok(Some(self.emit_inst(
                    "not",
                    facts,
                    InstOp::Unary {
                        op: UnaryOp::Not,
                        operand: v,
                    },
                )))
            }
            (OpTy::Float, UnOp::Neg) => {
                let facts = self.inst_facts(Type::Float, Repr::Scalar(Scalar::F64));
                Ok(Some(self.emit_inst(
                    "fneg",
                    facts,
                    InstOp::FloatNeg { value: v },
                )))
            }
            _ => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                format!("unary operation {op:?} on {ty:?} is outside the supported subset"),
            ),
        }
    }

    fn lower_loop(
        &mut self,
        whole: &'a Expr,
        vars: &[Local],
        inits: &'a [Expr],
        body: &'a Expr,
    ) -> Result<Option<ValueId>, LowerError> {
        if vars.len() != inits.len() {
            return self.err_at(
                LowerErrorKind::InvalidCore,
                format!(
                    "loop has {} vars but {} initializers",
                    vars.len(),
                    inits.len()
                ),
            );
        }
        let tid = self.expr_core_type_id(whole);
        let result_ty = if tid == CoreTypeId::NEVER {
            None
        } else {
            Some(self.core_type(tid)?)
        };
        let mut init_values = Vec::with_capacity(inits.len());
        for init in inits {
            let Some(v) = self.lower_expr_ctx(init, UseCtx::Consume)? else {
                return Ok(None);
            };
            init_values.push(v);
        }
        let header = self.new_block("loop");
        let mut params = Vec::with_capacity(vars.len());
        for var in vars {
            let ty = self.core_type(self.core.locals[*var].ty)?;
            let param = self.add_block_param(header, "loop_var", &ty);
            params.push(param);
        }
        let cur = self
            .cur
            .ok_or_else(|| self.err(LowerErrorKind::InvalidCore, "loop after terminated block"))?;
        self.set_br(cur, header, init_values);
        self.loop_stack.push(LoopTarget { header });
        for (var, param) in vars.iter().zip(params) {
            self.locals.insert(*var, param);
            self.local_depth.insert(*var, self.loop_stack.len());
        }
        self.cur = Some(header);
        let body_res = self.lower_expr_ctx(body, UseCtx::Consume)?;
        let body_end = self.cur;
        self.loop_stack.pop();
        match body_res {
            None => {
                self.cur = None;
                Ok(None)
            }
            Some(v) => {
                let ty = result_ty.ok_or_else(|| {
                    self.err(
                        LowerErrorKind::InvalidCore,
                        "loop produced a value but its Core type is Never",
                    )
                })?;
                let exit = self.new_block("loop_exit");
                let param = self.add_block_param(exit, "loop_result", &ty);
                let body_end = body_end.ok_or_else(|| {
                    self.err(LowerErrorKind::InvalidCore, "loop body has no end block")
                })?;
                self.set_br(body_end, exit, vec![v]);
                self.cur = Some(exit);
                Ok(Some(param))
            }
        }
    }

    fn lower_recur(&mut self, args: &'a [Expr]) -> Result<Option<ValueId>, LowerError> {
        let header = match self.loop_stack.last() {
            Some(target) => target.header,
            None => {
                return self.err_at(LowerErrorKind::InvalidCore, "Recur occurs outside a Loop");
            }
        };
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            let Some(v) = self.lower_expr_ctx(arg, UseCtx::Consume)? else {
                return Ok(None);
            };
            values.push(v);
        }
        let expected = self.f.blocks[header].params.len();
        if values.len() != expected {
            return self.err_at(
                LowerErrorKind::InvalidCore,
                format!(
                    "Recur passes {} values to a loop header with {expected} parameters",
                    values.len()
                ),
            );
        }
        self.terminate_current(Terminator::Br(Branch::new(header, values)))?;
        Ok(None)
    }

    fn lower_assert(&mut self, a: &'a emela_core::Assert) -> Result<Option<ValueId>, LowerError> {
        let cond = match &a.cond {
            emela_core::AssertCond::Bool(e) => e,
            _ => {
                return self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    "assert with source/compare rendering is outside the supported subset",
                );
            }
        };
        let Some(cond_value) = self.lower_expr_ctx(cond, UseCtx::Value)? else {
            return Ok(None);
        };
        let pass = self.new_block("assert_pass");
        let fail = self.new_block("assert_fail");
        self.terminate_current(Terminator::CondBr {
            cond: cond_value,
            then_branch: Branch::new(pass, Vec::new()),
            else_branch: Branch::new(fail, Vec::new()),
        })?;
        self.cur = Some(fail);
        let message = if a.text.is_empty() {
            "assertion failed".to_owned()
        } else {
            format!("assertion failed: {}", a.text)
        };
        self.emit_defect_term(
            DefectKind::AssertFailed,
            DefectMessage::Static(SmolStr::from(message)),
        )?;
        self.cur = Some(pass);
        let unit = self.emit_unit();
        Ok(Some(unit))
    }

    fn lower_builtin(
        &mut self,
        op: Builtin,
        ty_args: &'a [CoreTypeId],
        args: &'a [Expr],
    ) -> Result<Option<ValueId>, LowerError> {
        match op {
            Builtin::ArraySize => {
                if args.len() != 1 {
                    return self.err_at(LowerErrorKind::InvalidCore, "Array.size arity mismatch");
                }
                let Some(array) = self.lower_expr_ctx(&args[0], UseCtx::Value)? else {
                    return Ok(None);
                };
                let _ = self.array_parts(array)?;
                Ok(Some(self.emit_array_len(array)))
            }
            Builtin::ArrayFill => {
                if args.len() != 2 || ty_args.is_empty() {
                    return self.err_at(
                        LowerErrorKind::InvalidCore,
                        "Array.fill arity/type args mismatch",
                    );
                }
                let elem = self.core_type(ty_args[0])?;
                let value_ctx = if matches!(elem, Type::Array(_)) {
                    UseCtx::Consume
                } else {
                    UseCtx::Value
                };
                let Some(value) = self.lower_expr_ctx(&args[0], value_ctx)? else {
                    return Ok(None);
                };
                let Some(len) = self.lower_expr_ctx(&args[1], UseCtx::Value)? else {
                    return Ok(None);
                };
                // Array.repeat is empty for a non-positive length. Branch on
                // `0 < len` so the `Equal Int(len)` size fact is attached only to
                // the positive-length arm and the empty arm carries `Equal 0`.
                let zero = self.int_const(0);
                let positive = self.emit_binary(BinaryOp::Gt, len, zero, Type::Bool);
                let repeat_block = self.new_block("fill_repeat");
                let empty_block = self.new_block("fill_empty");
                let join = self.new_block("fill_join");
                let array_ty = Type::Array(Box::new(elem.clone()));
                let join_param = self.add_block_param(join, "fill_result", &array_ty);
                self.terminate_current(Terminator::CondBr {
                    cond: positive,
                    then_branch: Branch::new(repeat_block, Vec::new()),
                    else_branch: Branch::new(empty_block, Vec::new()),
                })?;

                self.cur = Some(repeat_block);
                let repeat_facts = self.array_facts(
                    &elem,
                    Ownership::Unique,
                    Some(layout_for_elem(&elem)),
                    vec![SizeFact {
                        relation: SizeRelation::Equal,
                        other: SizeTerm::Int(len),
                    }],
                    Row::effects([EffectAtom::Allocate, EffectAtom::WriteMemory]),
                    Row::pure(),
                );
                let repeat =
                    self.emit_inst("fill", repeat_facts, InstOp::ArrayRepeat { value, len });
                self.set_br(repeat_block, join, vec![repeat]);

                self.cur = Some(empty_block);
                let empty_facts = self.array_facts(
                    &elem,
                    Ownership::Unique,
                    Some(layout_for_elem(&elem)),
                    vec![SizeFact {
                        relation: SizeRelation::Equal,
                        other: SizeTerm::Const(0),
                    }],
                    Row::effects([EffectAtom::Allocate, EffectAtom::WriteMemory]),
                    Row::pure(),
                );
                let empty = self.emit_inst(
                    "fill_empty",
                    empty_facts,
                    InstOp::ArrayFromList { elems: Vec::new() },
                );
                self.set_br(empty_block, join, vec![empty]);
                self.cur = Some(join);
                Ok(Some(join_param))
            }
            Builtin::ArrayFromList => {
                if args.len() != 1 || ty_args.is_empty() {
                    return self.err_at(
                        LowerErrorKind::InvalidCore,
                        "Array.from_list arity/type args mismatch",
                    );
                }
                let elem = self.core_type(ty_args[0])?;
                let Expr::List {
                    elems, tail: None, ..
                } = &args[0]
                else {
                    return self.err_at(
                        LowerErrorKind::UnsupportedFeature,
                        "Array.from_list is supported only with a List literal argument",
                    );
                };
                let mut values = Vec::with_capacity(elems.len());
                for elem_expr in elems {
                    let Some(v) = self.lower_expr_ctx(elem_expr, UseCtx::Consume)? else {
                        return Ok(None);
                    };
                    values.push(v);
                }
                let count = values.len() as u64;
                let sizes = vec![SizeFact {
                    relation: SizeRelation::Equal,
                    other: SizeTerm::Const(count),
                }];
                let facts = self.array_facts(
                    &elem,
                    Ownership::Unique,
                    Some(layout_for_elem(&elem)),
                    sizes,
                    Row::effects([EffectAtom::Allocate, EffectAtom::WriteMemory]),
                    Row::pure(),
                );
                let result =
                    self.emit_inst("from_list", facts, InstOp::ArrayFromList { elems: values });
                Ok(Some(result))
            }
            Builtin::ArraySet => self.lower_array_set(args),
            Builtin::ArrayLoadUnchecked => {
                if args.len() != 2 || ty_args.is_empty() {
                    return self.err_at(
                        LowerErrorKind::InvalidCore,
                        "Array.load_unchecked arity/type args mismatch",
                    );
                }
                let elem = self.core_type(ty_args[0])?;
                let Some(array) = self.lower_expr_ctx(&args[0], UseCtx::Value)? else {
                    return Ok(None);
                };
                let Some(index) = self.lower_expr_ctx(&args[1], UseCtx::Value)? else {
                    return Ok(None);
                };
                let array_facts = self.value_facts(array);
                let Type::Array(array_elem) = &array_facts.ty else {
                    return self.err_at(
                        LowerErrorKind::TypeMismatch,
                        format!("Array.load_unchecked array has type {}", array_facts.ty),
                    );
                };
                if **array_elem != elem {
                    return self.err_at(
                        LowerErrorKind::TypeMismatch,
                        format!(
                            "Array.load_unchecked element type {elem} disagrees with array type {}",
                            array_facts.ty
                        ),
                    );
                }
                if self.value_facts(index).ty != Type::Int {
                    return self.err_at(
                        LowerErrorKind::TypeMismatch,
                        "Array.load_unchecked index is not Int",
                    );
                }
                let result = self.emit_guarded_array_get(
                    array,
                    index,
                    &elem,
                    DefectKind::IndexOutOfBounds,
                    DefectMessage::Static(SmolStr::from("index out of bounds")),
                )?;
                Ok(Some(result))
            }
            Builtin::Panic => {
                let message = match args {
                    [] => DefectMessage::None,
                    [Expr::Lit(Lit::String(text))] => {
                        DefectMessage::Static(SmolStr::from(text.as_str()))
                    }
                    [arg] => {
                        let Some(value) = self.lower_expr_ctx(arg, UseCtx::Value)? else {
                            return Ok(None);
                        };
                        let ty = self.value_facts(value).ty;
                        if ty != Type::String {
                            return self.err_at(
                                LowerErrorKind::TypeMismatch,
                                format!("panic message has type {ty}, expected String"),
                            );
                        }
                        DefectMessage::Value(value)
                    }
                    _ => {
                        return self.err_at(
                            LowerErrorKind::InvalidCore,
                            "panic takes at most one message argument",
                        );
                    }
                };
                self.emit_defect_term(DefectKind::Panic, message)?;
                Ok(None)
            }
            Builtin::Todo => {
                self.emit_defect_term(
                    DefectKind::Panic,
                    DefectMessage::Static(SmolStr::from("not yet implemented")),
                )?;
                Ok(None)
            }
            other => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                format!("builtin {other:?} is outside the supported subset"),
            ),
        }
    }

    fn lower_array_set(&mut self, args: &'a [Expr]) -> Result<Option<ValueId>, LowerError> {
        if args.len() != 3 {
            return self.err_at(LowerErrorKind::InvalidCore, "Array.set arity mismatch");
        }
        let Some(array) = self.lower_expr_ctx(&args[0], UseCtx::Consume)? else {
            return Ok(None);
        };
        let Some(index) = self.lower_expr_ctx(&args[1], UseCtx::Value)? else {
            return Ok(None);
        };
        let (elem, layout, sizes) = self.array_parts(array)?;
        let Some(value) = self.lower_expr_ctx(&args[2], UseCtx::Consume)? else {
            return Ok(None);
        };
        if self.value_facts(value).ty != elem {
            return self.err_at(
                LowerErrorKind::TypeMismatch,
                format!(
                    "Array.set value has type {}, expected {elem}",
                    self.value_facts(value).ty
                ),
            );
        }
        if self.value_facts(index).ty != Type::Int {
            return self.err_at(LowerErrorKind::TypeMismatch, "Array.set index is not Int");
        }
        let zero = self.int_const(0);
        let len = self.emit_array_len(array);
        let nonneg = self.emit_binary(BinaryOp::Le, zero, index, Type::Bool);
        let in_len = self.emit_binary(BinaryOp::Lt, index, len, Type::Bool);
        let bounds = self.emit_binary(BinaryOp::And, nonneg, in_len, Type::Bool);

        let bounds_pass = self.new_block("set_bounds_pass");
        let bounds_defect = self.new_block("set_bounds_defect");
        let defect_order = self.new_order_token();
        self.f.blocks[bounds_defect].term = Some(Terminator::Defect(Defect {
            kind: DefectKind::IndexOutOfBounds,
            order: defect_order,
            message: DefectMessage::ArraySetOutOfRange { index, size: len },
        }));
        self.terminate_current(Terminator::Guard {
            cond: bounds,
            pass: Some(Branch::new(bounds_pass, Vec::new())),
            fail: Some(Branch::new(bounds_defect, Vec::new())),
        })?;

        self.cur = Some(bounds_pass);
        let own_facts = self.inst_facts(Type::Bool, Repr::Scalar(Scalar::I32));
        let unique = self.emit_inst(
            "unique",
            own_facts,
            InstOp::OwnershipUnique { value: array },
        );
        let unique_block = self.new_block("set_unique");
        let copy_block = self.new_block("set_copy");
        let join = self.new_block("set_join");
        let array_ty = Type::Array(Box::new(elem.clone()));
        let join_param = self.add_block_param(join, "set_result", &array_ty);
        self.terminate_current(Terminator::Guard {
            cond: unique,
            pass: Some(Branch::new(unique_block, Vec::new())),
            fail: Some(Branch::new(copy_block, Vec::new())),
        })?;

        let unique_facts = self.array_facts(
            &elem,
            Ownership::Unique,
            layout.clone(),
            sizes.clone(),
            Row::effects([EffectAtom::ReadMemory, EffectAtom::WriteMemory]),
            Row::pure(),
        );
        self.cur = Some(unique_block);
        let unique_result = self.emit_inst(
            "set_unique",
            unique_facts,
            InstOp::ArraySetUnique {
                array,
                index,
                value,
                bounds_guard: bounds,
                unique_guard: Some(unique),
            },
        );
        self.set_br(unique_block, join, vec![unique_result]);

        let copy_facts = self.array_facts(
            &elem,
            Ownership::Unique,
            layout,
            sizes,
            Row::effects([
                EffectAtom::ReadMemory,
                EffectAtom::WriteMemory,
                EffectAtom::Allocate,
            ]),
            Row::pure(),
        );
        self.cur = Some(copy_block);
        let copy_result = self.emit_inst(
            "set_copy",
            copy_facts,
            InstOp::ArraySetCopy {
                array,
                index,
                value,
                bounds_guard: bounds,
            },
        );
        self.set_br(copy_block, join, vec![copy_result]);
        self.cur = Some(join);
        Ok(Some(join_param))
    }

    // ---------------------------------------------------------------------
    // Match patterns
    // ---------------------------------------------------------------------

    fn lower_match(
        &mut self,
        whole: &'a Expr,
        scrutinee: &'a Expr,
        arms: &'a [emela_core::Arm],
    ) -> Result<Option<ValueId>, LowerError> {
        let Some(scrutinee_value) = self.lower_expr_ctx(scrutinee, UseCtx::Value)? else {
            return Ok(None);
        };
        let scrutinee_ty = self.value_facts(scrutinee_value).ty;
        let mut results: Vec<(BlockId, ValueId)> = Vec::new();
        let mut test_block = self
            .cur
            .ok_or_else(|| self.err(LowerErrorKind::InvalidCore, "match after terminated block"))?;
        let mut saw_irrefutable = false;
        for arm in arms {
            if arm.guard.is_some() {
                return self.err_at(
                    LowerErrorKind::UnsupportedFeature,
                    "match arm guards are outside the supported subset",
                );
            }
            if self.pattern_is_irrefutable(&scrutinee_ty, &arm.pat)? {
                self.cur = Some(test_block);
                self.bind_pattern(&scrutinee_ty, scrutinee_value, &arm.pat)?;
                let res = self.lower_expr_ctx(&arm.body, UseCtx::Consume)?;
                if let Some(v) = res {
                    let end = self.cur.ok_or_else(|| {
                        self.err(LowerErrorKind::InvalidCore, "match arm has no end block")
                    })?;
                    results.push((end, v));
                }
                saw_irrefutable = true;
                break;
            }
            let arm_block = self.new_block("arm");
            let next_block = self.new_block("next_arm");
            self.cur = Some(test_block);
            self.emit_pattern_match(
                &scrutinee_ty,
                scrutinee_value,
                &arm.pat,
                arm_block,
                next_block,
            )?;
            self.cur = Some(arm_block);
            self.bind_pattern(&scrutinee_ty, scrutinee_value, &arm.pat)?;
            let res = self.lower_expr_ctx(&arm.body, UseCtx::Consume)?;
            if let Some(v) = res {
                let end = self.cur.ok_or_else(|| {
                    self.err(LowerErrorKind::InvalidCore, "match arm has no end block")
                })?;
                results.push((end, v));
            }
            self.cur = Some(next_block);
            test_block = next_block;
        }
        if !saw_irrefutable {
            self.cur = Some(test_block);
            self.emit_defect_term(
                DefectKind::Panic,
                DefectMessage::Static(SmolStr::from("unreachable: no match arm matched")),
            )?;
        }
        if results.is_empty() {
            self.cur = None;
            return Ok(None);
        }
        let tid = self.expr_core_type_id(whole);
        let join_ty = if tid == CoreTypeId::NEVER {
            self.value_facts(results[0].1).ty
        } else {
            self.core_type(tid)?
        };
        let join = self.new_block("match_join");
        let param = self.add_block_param(join, "match", &join_ty);
        for (end, value) in results {
            self.set_br(end, join, vec![value]);
        }
        self.cur = Some(join);
        Ok(Some(param))
    }

    fn pattern_field_types(
        &self,
        scrutinee_ty: &Type,
        variant: Option<usize>,
        field_count: usize,
    ) -> Result<Vec<Type>, LowerError> {
        let field_tys: Vec<Type> = match (scrutinee_ty, variant) {
            (Type::Record(tys), _) => tys.clone(),
            (Type::Sum(variants), Some(v)) => match variants.get(v) {
                Some(tys) => tys.clone(),
                None => {
                    return self.err_at(
                        LowerErrorKind::InvalidCore,
                        format!("pattern variant {v} is out of range"),
                    );
                }
            },
            (other, _) => {
                return self.err_at(
                    LowerErrorKind::TypeMismatch,
                    format!("field pattern on non-aggregate type {other}"),
                );
            }
        };
        if field_count > field_tys.len() {
            return self.err_at(
                LowerErrorKind::InvalidCore,
                format!(
                    "pattern has {field_count} fields, aggregate has {}",
                    field_tys.len()
                ),
            );
        }
        Ok(field_tys)
    }

    /// Whether matching `pat` against a value of `scrutinee_ty` needs no test. This validates
    /// nested patterns and constructors without emitting instructions, so the match lowering can
    /// choose the irrefutable arm path before emitting tests.
    fn pattern_is_irrefutable(&self, scrutinee_ty: &Type, pat: &Pat) -> Result<bool, LowerError> {
        match pat {
            Pat::Wild | Pat::Bind(_) => Ok(true),
            Pat::Lit(_) => Ok(false),
            Pat::List { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "list patterns are outside the supported subset",
            ),
            Pat::Tuple(fields) => {
                let field_tys = self.pattern_field_types(scrutinee_ty, None, fields.len())?;
                let mut irrefutable = true;
                for (field, field_ty) in fields.iter().zip(field_tys.iter()) {
                    if !self.pattern_is_irrefutable(field_ty, field)? {
                        irrefutable = false;
                    }
                }
                Ok(irrefutable)
            }
            Pat::Ctor { ctor, fields } => match scrutinee_ty {
                Type::Record(_) => {
                    let field_tys = self.pattern_field_types(scrutinee_ty, None, fields.len())?;
                    let mut irrefutable = true;
                    for (field, field_ty) in fields.iter().zip(field_tys.iter()) {
                        if !self.pattern_is_irrefutable(field_ty, field)? {
                            irrefutable = false;
                        }
                    }
                    Ok(irrefutable)
                }
                Type::Sum(_) => {
                    let field_tys =
                        self.pattern_field_types(scrutinee_ty, Some(ctor.variant), fields.len())?;
                    for (field, field_ty) in fields.iter().zip(field_tys.iter()) {
                        let _ = self.pattern_is_irrefutable(field_ty, field)?;
                    }
                    // A tagged sum pattern always checks its outer tag.
                    Ok(false)
                }
                other => self.err_at(
                    LowerErrorKind::TypeMismatch,
                    format!("constructor pattern on non-aggregate type {other}"),
                ),
            },
        }
    }

    /// Emits tests for `pat` starting in the current open block. On success control branches to
    /// `success`; on failure it branches to `failure`. Nested field tests and extractions run
    /// only in blocks reached after every enclosing variant test has succeeded.
    fn emit_pattern_match(
        &mut self,
        scrutinee_ty: &Type,
        value: ValueId,
        pat: &Pat,
        success: BlockId,
        failure: BlockId,
    ) -> Result<(), LowerError> {
        match pat {
            Pat::Wild | Pat::Bind(_) => {
                self.terminate_current(Terminator::Br(Branch::new(success, Vec::new())))
            }
            Pat::Lit(lit) => {
                let cond = match (lit, scrutinee_ty) {
                    (Lit::Bool(b), Type::Bool) => {
                        let c = self.bool_const(*b);
                        self.emit_binary(BinaryOp::Eq, value, c, Type::Bool)
                    }
                    (Lit::Int(n), Type::Int) => {
                        let c = self.int_const(*n);
                        self.emit_binary(BinaryOp::Eq, value, c, Type::Bool)
                    }
                    (Lit::Float(x), Type::Float) => {
                        let c = self.float_const(*x);
                        self.emit_float_binary(FloatOp::Eq, value, c)
                    }
                    _ => {
                        return self.err_at(
                            LowerErrorKind::UnsupportedFeature,
                            format!("literal pattern {lit:?} on {scrutinee_ty} is unsupported"),
                        );
                    }
                };
                self.terminate_current(Terminator::CondBr {
                    cond,
                    then_branch: Branch::new(success, Vec::new()),
                    else_branch: Branch::new(failure, Vec::new()),
                })
            }
            Pat::List { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "list patterns are outside the supported subset",
            ),
            Pat::Tuple(fields) => {
                let field_tys = self.pattern_field_types(scrutinee_ty, None, fields.len())?;
                self.emit_pattern_fields(value, &field_tys, fields, None, success, failure)
            }
            Pat::Ctor { ctor, fields } => match scrutinee_ty {
                Type::Sum(_) => {
                    let field_tys =
                        self.pattern_field_types(scrutinee_ty, Some(ctor.variant), fields.len())?;
                    let facts = self.inst_facts(Type::Int, Repr::Scalar(Scalar::I32));
                    let tag = self.emit_inst("tag", facts, InstOp::EnumTag { value });
                    let variant = self.int_const(ctor.variant as i32);
                    let eq = self.emit_binary(BinaryOp::Eq, tag, variant, Type::Bool);
                    let fields_block = self.new_block("pat_fields");
                    self.terminate_current(Terminator::CondBr {
                        cond: eq,
                        then_branch: Branch::new(fields_block, Vec::new()),
                        else_branch: Branch::new(failure, Vec::new()),
                    })?;
                    self.cur = Some(fields_block);
                    self.emit_pattern_fields(
                        value,
                        &field_tys,
                        fields,
                        Some(ctor.variant),
                        success,
                        failure,
                    )
                }
                Type::Record(_) => {
                    let field_tys = self.pattern_field_types(scrutinee_ty, None, fields.len())?;
                    self.emit_pattern_fields(value, &field_tys, fields, None, success, failure)
                }
                other => self.err_at(
                    LowerErrorKind::TypeMismatch,
                    format!("constructor pattern on non-aggregate type {other}"),
                ),
            },
        }
    }

    fn emit_pattern_fields(
        &mut self,
        value: ValueId,
        field_tys: &[Type],
        fields: &[Pat],
        variant: Option<usize>,
        success: BlockId,
        failure: BlockId,
    ) -> Result<(), LowerError> {
        for (index, (field_pat, field_ty)) in fields.iter().zip(field_tys.iter()).enumerate() {
            if self.pattern_is_irrefutable(field_ty, field_pat)? {
                continue;
            }
            let extracted = self.emit_field_extract(value, field_ty, variant, index);
            let next = self.new_block("pat_tail");
            self.emit_pattern_match(field_ty, extracted, field_pat, next, failure)?;
            self.cur = Some(next);
        }
        self.terminate_current(Terminator::Br(Branch::new(success, Vec::new())))
    }

    fn emit_field_extract(
        &mut self,
        value: ValueId,
        field_ty: &Type,
        variant: Option<usize>,
        index: usize,
    ) -> ValueId {
        let mut facts = self.inst_facts(field_ty.clone(), natural_repr(field_ty));
        if matches!(field_ty, Type::Array(_)) {
            // Extracting an array from an aggregate or array keeps the source reference alive
            // as well, so the extracted token is shared and the evaluator retains it.
            facts.ownership = Some(Ownership::Shared);
            if let Type::Array(elem) = field_ty {
                facts.element_layout = Some(layout_for_elem(elem));
            }
        }
        match variant {
            None => self.emit_inst("field", facts, InstOp::RecordGet { base: value, index }),
            Some(v) => self.emit_inst(
                "enum_field",
                facts,
                InstOp::EnumField {
                    value,
                    variant: v,
                    index,
                },
            ),
        }
    }

    fn bind_pattern(
        &mut self,
        scrutinee_ty: &Type,
        value: ValueId,
        pat: &Pat,
    ) -> Result<(), LowerError> {
        match pat {
            Pat::Wild => Ok(()),
            Pat::Bind(local) => self.bind_local(*local, value),
            Pat::Lit(_) => Ok(()),
            Pat::Tuple(fields) => self.bind_fields(scrutinee_ty, value, fields, None),
            Pat::Ctor { ctor, fields } => {
                let variant = match scrutinee_ty {
                    Type::Record(_) => None,
                    Type::Sum(_) => Some(ctor.variant),
                    other => {
                        return self.err_at(
                            LowerErrorKind::TypeMismatch,
                            format!("constructor pattern on non-aggregate type {other}"),
                        );
                    }
                };
                self.bind_fields(scrutinee_ty, value, fields, variant)
            }
            Pat::List { .. } => self.err_at(
                LowerErrorKind::UnsupportedFeature,
                "list patterns are outside the supported subset",
            ),
        }
    }

    fn bind_fields(
        &mut self,
        scrutinee_ty: &Type,
        value: ValueId,
        fields: &[Pat],
        variant: Option<usize>,
    ) -> Result<(), LowerError> {
        let field_tys = self.pattern_field_types(scrutinee_ty, variant, fields.len())?;
        for (index, (pat, field_ty)) in fields.iter().zip(field_tys.iter()).enumerate() {
            if matches!(pat, Pat::Wild) {
                continue;
            }
            let extracted = self.emit_field_extract(value, field_ty, variant, index);
            self.bind_pattern(field_ty, extracted, pat)?;
        }
        Ok(())
    }
}

fn natural_repr(ty: &Type) -> Repr {
    match ty {
        Type::Int | Type::Bool => Repr::Scalar(Scalar::I32),
        Type::Float => Repr::Scalar(Scalar::F64),
        Type::String | Type::Array(_) | Type::Sum(_) | Type::Error => Repr::Ref,
        Type::Record(_) => Repr::InlineAggregate,
    }
}

fn layout_for_elem(elem: &Type) -> ArrayElementLayout {
    match elem {
        Type::Record(fields) => ArrayElementLayout::InlineAggregate {
            fields: fields.iter().map(natural_repr).collect(),
        },
        _ => ArrayElementLayout::Word,
    }
}

fn collect_var_counts(e: &Expr, out: &mut FxHashMap<Local, usize>) {
    if let Expr::Var(local) = e {
        *out.entry(*local).or_default() += 1;
    }
    e.for_each_child(&mut |child| collect_var_counts(child, out));
}

fn collect_vars(e: &Expr, out: &mut Vec<Local>) {
    if let Expr::Var(local) = e {
        out.push(*local);
    }
    e.for_each_child(&mut |child| collect_vars(child, out));
}

fn is_sqrt_candidate(name: &str, external: &emela_core::External) -> bool {
    name == "sqrt" || name.ends_with(".sqrt") || external.bindings.iter().any(is_sqrt_host_binding)
}

fn is_sqrt_host_binding(binding: &emela_core::ExternalBinding) -> bool {
    match &binding.host {
        HostRef::Global(symbol) => symbol == "sqrt" || symbol == "Math.sqrt",
        HostRef::Import {
            module: emela_core::HostModule::Named(module),
            name,
        } => name == "sqrt" && module == "env",
        HostRef::Import { .. } => false,
    }
}

fn has_expected_sqrt_bindings(external: &emela_core::External) -> bool {
    !external.bindings.is_empty() && external.bindings.iter().all(is_sqrt_host_binding)
}

fn is_pure_bounds_operand(e: &Expr) -> bool {
    matches!(e, Expr::Var(_) | Expr::Lit(_))
}

fn extract_load_unchecked(e: &Expr) -> Option<(&Expr, &Expr)> {
    match e {
        Expr::Builtin {
            op: Builtin::ArrayLoadUnchecked,
            args,
            ..
        } if args.len() == 2 => Some((&args[0], &args[1])),
        Expr::Let { var, value, body } => {
            let Expr::Builtin {
                op: Builtin::ArrayLoadUnchecked,
                args,
                ..
            } = &**value
            else {
                return None;
            };
            if args.len() != 2 {
                return None;
            }
            match &**body {
                Expr::Var(v) if v == var => Some((&args[0], &args[1])),
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_panic_expr(e: &Expr) -> bool {
    match e {
        Expr::Builtin {
            op: Builtin::Panic,
            args,
            ..
        } => args.is_empty() || matches!(args.as_slice(), [Expr::Lit(Lit::String(_))]),
        _ => false,
    }
}

fn panic_message(e: &Expr) -> Option<String> {
    match e {
        Expr::Builtin {
            op: Builtin::Panic,
            args,
            ..
        } => panic_args_message(args),
        _ => None,
    }
}

fn panic_args_message(args: &[Expr]) -> Option<String> {
    match args {
        [] => None,
        [Expr::Lit(Lit::String(s))] => Some(s.clone()),
        _ => None,
    }
}

fn is_zero(e: &Expr) -> bool {
    matches!(e, Expr::Lit(Lit::Int(0)))
}

fn is_size_of(e: &Expr, array: &Expr) -> bool {
    matches!(
        e,
        Expr::Builtin {
            op: Builtin::ArraySize,
            args,
            ..
        } if args.len() == 1 && &args[0] == array
    )
}

fn is_same(e: &Expr, target: &Expr) -> bool {
    e == target
}

fn is_nonneg_check(e: &Expr, index: &Expr) -> bool {
    match e {
        Expr::Binary {
            op: emela_core::BinOp::Ge,
            ty: emela_core::OpTy::Int,
            lhs,
            rhs,
        } => is_same(lhs, index) && is_zero(rhs),
        Expr::Binary {
            op: emela_core::BinOp::Le,
            ty: emela_core::OpTy::Int,
            lhs,
            rhs,
        } => is_zero(lhs) && is_same(rhs, index),
        _ => false,
    }
}

fn is_upper_check(e: &Expr, index: &Expr, array: &Expr) -> bool {
    match e {
        Expr::Binary {
            op: emela_core::BinOp::Lt,
            ty: emela_core::OpTy::Int,
            lhs,
            rhs,
        } => is_same(lhs, index) && is_size_of(rhs, array),
        Expr::Binary {
            op: emela_core::BinOp::Gt,
            ty: emela_core::OpTy::Int,
            lhs,
            rhs,
        } => is_size_of(lhs, array) && is_same(rhs, index),
        _ => false,
    }
}

fn cond_matches_bounds(cond: &Expr, array: &Expr, index: &Expr) -> bool {
    match cond {
        Expr::Binary {
            op: emela_core::BinOp::And,
            ty: emela_core::OpTy::Bool,
            lhs,
            rhs,
        } => {
            (is_nonneg_check(lhs, index) && is_upper_check(rhs, index, array))
                || (is_upper_check(lhs, index, array) && is_nonneg_check(rhs, index))
        }
        // The optimizer simplifies `0 <= 0 && 0 < Array.size(a)` to `0 < Array.size(a)`.
        Expr::Binary {
            op: emela_core::BinOp::Lt,
            ty: emela_core::OpTy::Int,
            lhs,
            rhs,
        } => is_same(index, &Expr::Lit(Lit::Int(0))) && is_zero(lhs) && is_size_of(rhs, array),
        _ => false,
    }
}
