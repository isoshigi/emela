//! A deterministic reference evaluator for the fact-preserving SSA fragment.
//!
//! The evaluator executes the IR directly. It models:
//!
//! - `Int` as wrapping 32-bit two's-complement values, `Bool`, and strict IEEE-754 `Float`
//!   operations (no reassociation, contraction or reordering);
//! - arrays as heap objects with explicit owning-reference counts, so `OwnershipUnique`,
//!   `ArraySetUnique`, `ArraySetCopy`, `Share` and `Drop` behave observably; tagging an array
//!   object with a scoped (`Function` or `LoopIteration`) region requires a live object with
//!   exactly one owner, and `RegionReset` marks every live object tagged with that region freed;
//! - nested array references inside records, sums and arrays: every container field or
//!   element slot retains the nested array references of the value written to it, reading a
//!   field or element with an owning (`Shared`, `Owned` or `Unique`) result retains a new
//!   reference to any nested array while a non-owning borrowed view does not change owner
//!   counts, copying an array retains the nested references held by the copied slots, and
//!   replacing a slot releases the old slot's nested references;
//! - inline records by value and strings by value;
//! - explicit guards, defects with static, value or structured messages, failures and
//!   observation counts;
//! - execution counts by semantic category for residual analysis.
//!
//! It is a reference model, not a production runtime. Aggregate destruction (`Drop` on a
//! record or sum) does not release nested array references, and no lowering pass drops dead
//! tokens, so owner counts are conservative (a copy arm may be taken when a release pass
//! could prove uniqueness). Out-of-bounds accesses on the proven `ArrayGetProven` instruction
//! are still checked defensively and report a defect rather than invoking undefined behaviour
//! when a fact is wrong. A defensive instruction-level defect has no IR order token
//! (`order: None`) and is still counted in `defects_raised`; defects raised by a `Defect`
//! terminator carry that terminator's order token.

use std::fmt;

use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::facts::{DefectKind, Ownership};
use crate::ir::*;

/// A public value passed into or returned from the interpreter.
#[derive(Debug, Clone, PartialEq)]
pub enum EvalValue {
    Int(i32),
    Bool(bool),
    Float(f64),
    String(String),
    Record(Vec<EvalValue>),
    /// A sum value: the variant index and its fields in field order.
    Sum {
        variant: usize,
        fields: Vec<EvalValue>,
    },
    Array(Vec<EvalValue>),
    Error(String),
}

/// The result of executing a function.
#[derive(Debug, Clone, PartialEq)]
pub enum Outcome {
    Returned(EvalValue),
    Defect {
        kind: DefectKind,
        order: Option<OrderToken>,
        message: Option<String>,
    },
    Failed {
        error: EvalValue,
        order: OrderToken,
    },
    Unreachable,
    StepLimit,
    InvalidProgram(String),
}

/// Executed operation counts by semantic category.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OpCounts {
    pub instructions: u64,
    pub constants: u64,
    pub int_ops: u64,
    pub float_ops: u64,
    pub array_len: u64,
    pub array_get: u64,
    pub array_get_proven: u64,
    pub array_set_unique: u64,
    pub array_set_copy: u64,
    pub array_alloc: u64,
    pub record_new: u64,
    pub record_get: u64,
    pub enum_new: u64,
    pub enum_tag: u64,
    pub enum_field: u64,
    pub shares: u64,
    pub ownership_checks: u64,
    pub string_append: u64,
    pub drops: u64,
    pub aliases: u64,
    pub region_resets: u64,
    pub direct_calls: u64,
    pub conversions: u64,
    pub observations: u64,
    pub branches: u64,
    pub bounds_guards: u64,
    pub ownership_guards: u64,
    pub other_guards: u64,
    pub defects_raised: u64,
}

impl OpCounts {
    /// Adds the counts of another evaluation into this one.
    pub fn merge(&mut self, other: &OpCounts) {
        self.instructions += other.instructions;
        self.constants += other.constants;
        self.int_ops += other.int_ops;
        self.float_ops += other.float_ops;
        self.array_len += other.array_len;
        self.array_get += other.array_get;
        self.array_get_proven += other.array_get_proven;
        self.array_set_unique += other.array_set_unique;
        self.array_set_copy += other.array_set_copy;
        self.array_alloc += other.array_alloc;
        self.record_new += other.record_new;
        self.record_get += other.record_get;
        self.enum_new += other.enum_new;
        self.enum_tag += other.enum_tag;
        self.enum_field += other.enum_field;
        self.shares += other.shares;
        self.ownership_checks += other.ownership_checks;
        self.string_append += other.string_append;
        self.drops += other.drops;
        self.aliases += other.aliases;
        self.region_resets += other.region_resets;
        self.direct_calls += other.direct_calls;
        self.conversions += other.conversions;
        self.observations += other.observations;
        self.branches += other.branches;
        self.bounds_guards += other.bounds_guards;
        self.ownership_guards += other.ownership_guards;
        self.other_guards += other.other_guards;
        self.defects_raised += other.defects_raised;
    }

    /// Total executed guards of all three categories.
    pub fn guards(&self) -> u64 {
        self.bounds_guards + self.ownership_guards + self.other_guards
    }

    /// Total executed array element accesses (guarded, proven, unique store and copy store).
    pub fn array_accesses(&self) -> u64 {
        self.array_get + self.array_get_proven + self.array_set_unique + self.array_set_copy
    }

    /// A compact line suitable for reporting a baseline or a pre/post comparison.
    pub fn summary(&self) -> String {
        format!(
            "instr={} int={} float={} len={} aget={} aproven={} aset_u={} aset_c={} alloc={} rec_new={} rec_get={} own_chk={} str_app={} drop={} alias={} reset={} call={} conv={} obs={} br={} guards(bounds={},own={},other={}) defects={}",
            self.instructions,
            self.int_ops,
            self.float_ops,
            self.array_len,
            self.array_get,
            self.array_get_proven,
            self.array_set_unique,
            self.array_set_copy,
            self.array_alloc,
            self.record_new,
            self.record_get,
            self.ownership_checks,
            self.string_append,
            self.drops,
            self.aliases,
            self.region_resets,
            self.direct_calls,
            self.conversions,
            self.observations,
            self.branches,
            self.bounds_guards,
            self.ownership_guards,
            self.other_guards,
            self.defects_raised,
        )
    }
}

impl fmt::Display for OpCounts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.summary())
    }
}

/// Result of an interpreter run.
#[derive(Debug, Clone, PartialEq)]
pub struct EvalResult {
    pub outcome: Outcome,
    pub counts: OpCounts,
    pub steps: u64,
}

/// An ordered observable event recorded by the traced reference evaluator.
///
/// The trace records observation events (including `with` releases), explicit `Drop` releases,
/// and defect/failure terminators in execution order. It is used to compare release and
/// observation ordering without changing the default evaluator's result type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceEvent {
    Observation {
        kind: EventKind,
        order: OrderToken,
        detail: Option<SmolStr>,
    },
    Drop {
        value: ValueId,
    },
    Defect {
        kind: DefectKind,
        order: OrderToken,
    },
    Fail {
        order: OrderToken,
    },
}

/// The result of [`eval_traced`]: the ordinary evaluation result and the ordered trace.
#[derive(Debug, Clone, PartialEq)]
pub struct TracedEvalResult {
    pub result: EvalResult,
    pub trace: Vec<TraceEvent>,
}

/// Evaluates `f` with `args` using the default step limit.
pub fn eval(f: &Function, args: &[EvalValue]) -> EvalResult {
    eval_with_limit(f, args, 10_000_000)
}

/// Evaluates `f` with `args`, stopping with [`Outcome::StepLimit`] after `max_steps`.
pub fn eval_with_limit(f: &Function, args: &[EvalValue], max_steps: u64) -> EvalResult {
    let mut evaluator = Evaluator::new(f, args, max_steps, false);
    evaluator.run()
}

/// Evaluates `f` with `args` using the default step limit and records an ordered trace of
/// observations, drops, defects and failures.
pub fn eval_traced(f: &Function, args: &[EvalValue]) -> TracedEvalResult {
    eval_traced_with_limit(f, args, 10_000_000)
}

/// Traced evaluation with an explicit step limit.
pub fn eval_traced_with_limit(
    f: &Function,
    args: &[EvalValue],
    max_steps: u64,
) -> TracedEvalResult {
    let mut evaluator = Evaluator::new(f, args, max_steps, true);
    let result = evaluator.run();
    let trace = evaluator.trace;
    TracedEvalResult { result, trace }
}

/// Evaluates function `entry` of a module with direct-call instructions resolved by function name.
///
/// A direct call evaluates its arguments by value, runs the callee in a fresh evaluator and binds
/// the returned value to the call's result. Target calling conventions and a shared heap ABI are
/// not modelled here; this is the reference differential semantics for materialised call
/// operations.
pub fn eval_module(functions: &[Function], entry: usize, args: &[EvalValue]) -> EvalResult {
    eval_module_with_limit(functions, entry, args, 10_000_000)
}

/// Module evaluation with an explicit step limit.
pub fn eval_module_with_limit(
    functions: &[Function],
    entry: usize,
    args: &[EvalValue],
    max_steps: u64,
) -> EvalResult {
    eval_module_inner(functions, entry, args, max_steps, false).result
}

/// Traced module evaluation with an explicit step limit.
pub fn eval_module_traced_with_limit(
    functions: &[Function],
    entry: usize,
    args: &[EvalValue],
    max_steps: u64,
) -> TracedEvalResult {
    eval_module_inner(functions, entry, args, max_steps, true)
}

fn eval_module_inner(
    functions: &[Function],
    entry: usize,
    args: &[EvalValue],
    max_steps: u64,
    trace_enabled: bool,
) -> TracedEvalResult {
    let Some(function) = functions.get(entry) else {
        return TracedEvalResult {
            result: EvalResult {
                outcome: Outcome::InvalidProgram(format!(
                    "module entry function index {entry} is out of range"
                )),
                counts: OpCounts::default(),
                steps: 0,
            },
            trace: Vec::new(),
        };
    };
    let mut evaluator =
        Evaluator::new_with_module(function, Some(functions), args, max_steps, trace_enabled);
    let result = evaluator.run();
    let trace = evaluator.trace;
    TracedEvalResult { result, trace }
}

#[derive(Debug, Clone)]
enum RVal {
    Int(i32),
    Bool(bool),
    Float(f64),
    String(String),
    Record(Vec<RVal>),
    Sum { variant: usize, fields: Vec<RVal> },
    Array(usize),
    Error(String),
}

#[derive(Debug)]
struct ArrayObj {
    elements: Vec<RVal>,
    owners: usize,
    freed: bool,
    /// The explicit region the object belongs to, when a materialised plan put the value in one.
    region: Option<RegionId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GuardRole {
    Bounds,
    Ownership,
    Other,
}

struct Evaluator<'a> {
    f: &'a Function,
    module: Option<&'a [Function]>,
    env: FxHashMap<ValueId, RVal>,
    heap: Vec<ArrayObj>,
    counts: OpCounts,
    steps: u64,
    max_steps: u64,
    arg_count: usize,
    guard_roles: FxHashMap<BlockId, GuardRole>,
    trace_enabled: bool,
    trace: Vec<TraceEvent>,
    call_depth: usize,
}

impl<'a> Evaluator<'a> {
    fn new(f: &'a Function, args: &[EvalValue], max_steps: u64, trace_enabled: bool) -> Self {
        Self::new_with_module(f, None, args, max_steps, trace_enabled)
    }

    fn new_with_module(
        f: &'a Function,
        module: Option<&'a [Function]>,
        args: &[EvalValue],
        max_steps: u64,
        trace_enabled: bool,
    ) -> Self {
        let guard_roles = compute_guard_roles(f);
        let mut evaluator = Evaluator {
            f,
            module,
            env: FxHashMap::default(),
            heap: Vec::new(),
            counts: OpCounts::default(),
            steps: 0,
            max_steps,
            arg_count: args.len(),
            guard_roles,
            trace_enabled,
            trace: Vec::new(),
            call_depth: 0,
        };
        for (&param, arg) in f.params.iter().zip(args) {
            let facts = &f.values[param].facts;
            let shared_input = matches!(
                facts.ownership,
                Some(Ownership::Shared | Ownership::Borrowed)
            );
            let value = evaluator.import(arg, shared_input);
            evaluator.env.insert(param, value);
        }
        evaluator
    }

    fn import(&mut self, value: &EvalValue, shared: bool) -> RVal {
        match value {
            EvalValue::Int(v) => RVal::Int(*v),
            EvalValue::Bool(v) => RVal::Bool(*v),
            EvalValue::Float(v) => RVal::Float(*v),
            EvalValue::String(v) => RVal::String(v.clone()),
            EvalValue::Error(v) => RVal::Error(v.clone()),
            EvalValue::Record(fields) => {
                RVal::Record(fields.iter().map(|f| self.import(f, false)).collect())
            }
            EvalValue::Sum { variant, fields } => RVal::Sum {
                variant: *variant,
                fields: fields.iter().map(|f| self.import(f, false)).collect(),
            },
            EvalValue::Array(elements) => {
                let elements = elements.iter().map(|e| self.import(e, false)).collect();
                self.heap.push(ArrayObj {
                    elements,
                    owners: if shared { 2 } else { 1 },
                    freed: false,
                    region: None,
                });
                RVal::Array(self.heap.len() - 1)
            }
        }
    }

    fn export(&mut self, value: &RVal) -> Result<EvalValue, Outcome> {
        match value {
            RVal::Int(v) => Ok(EvalValue::Int(*v)),
            RVal::Bool(v) => Ok(EvalValue::Bool(*v)),
            RVal::Float(v) => Ok(EvalValue::Float(*v)),
            RVal::String(v) => Ok(EvalValue::String(v.clone())),
            RVal::Error(v) => Ok(EvalValue::Error(v.clone())),
            RVal::Record(fields) => {
                let mut out = Vec::with_capacity(fields.len());
                for field in fields {
                    out.push(self.export(field)?);
                }
                Ok(EvalValue::Record(out))
            }
            RVal::Sum { variant, fields } => {
                let mut out = Vec::with_capacity(fields.len());
                for field in fields {
                    out.push(self.export(field)?);
                }
                Ok(EvalValue::Sum {
                    variant: *variant,
                    fields: out,
                })
            }
            RVal::Array(id) => {
                let Some(obj) = self.heap.get(*id) else {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                };
                if obj.freed || obj.owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                let elements = obj.elements.clone();
                let mut out = Vec::with_capacity(elements.len());
                for element in &elements {
                    out.push(self.export(element)?);
                }
                Ok(EvalValue::Array(out))
            }
        }
    }

    fn ensure_live_value(&mut self, value: &RVal) -> Result<(), Outcome> {
        match value {
            RVal::Array(id) => {
                let Some(obj) = self.heap.get(*id) else {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                };
                if obj.freed || obj.owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                Ok(())
            }
            RVal::Record(fields) => {
                for field in fields {
                    self.ensure_live_value(field)?;
                }
                Ok(())
            }
            RVal::Sum { fields, .. } => {
                for field in fields {
                    self.ensure_live_value(field)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Retains one owning reference for every array directly reachable through this value's
    /// aggregate fields, or for the value itself when it is an array. The array's elements are
    /// not traversed: retaining a reference to an array object does not duplicate its elements.
    fn retain_value_refs(&mut self, value: &RVal) -> Result<(), Outcome> {
        match value {
            RVal::Array(id) => {
                let Some(obj) = self.heap.get_mut(*id) else {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                };
                if obj.freed || obj.owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                obj.owners += 1;
                Ok(())
            }
            RVal::Record(fields) => {
                for field in fields {
                    self.retain_value_refs(field)?;
                }
                Ok(())
            }
            RVal::Sum { fields, .. } => {
                for field in fields {
                    self.retain_value_refs(field)?;
                }
                Ok(())
            }
            RVal::Int(_) | RVal::Bool(_) | RVal::Float(_) | RVal::String(_) | RVal::Error(_) => {
                Ok(())
            }
        }
    }

    /// Whether a heap-bearing extraction result owns its extracted reference. Owning results
    /// retain one reference; non-owning borrowed views leave owner counts unchanged.
    fn extraction_result_owns_reference(&self, result: Option<ValueId>) -> bool {
        result.is_some_and(|value| {
            let facts = &self.f.values[value].facts;
            facts.ty.holds_heap_reference()
                && matches!(
                    facts.ownership,
                    Some(Ownership::Owned | Ownership::Unique | Ownership::Shared)
                )
        })
    }

    /// Releases one owning reference for every array directly reachable through this value's
    /// aggregate fields, or for the value itself when it is an array. This is used when a slot
    /// is overwritten; an array whose owner count reaches zero is marked freed.
    fn release_value_refs(&mut self, value: &RVal) {
        match value {
            RVal::Array(id) => {
                if let Some(obj) = self.heap.get_mut(*id)
                    && !obj.freed
                    && obj.owners > 0
                {
                    obj.owners -= 1;
                    if obj.owners == 0 {
                        obj.freed = true;
                    }
                }
            }
            RVal::Record(fields) => {
                for field in fields {
                    self.release_value_refs(field);
                }
            }
            RVal::Sum { fields, .. } => {
                for field in fields {
                    self.release_value_refs(field);
                }
            }
            RVal::Int(_) | RVal::Bool(_) | RVal::Float(_) | RVal::String(_) | RVal::Error(_) => {}
        }
    }

    fn run(&mut self) -> EvalResult {
        if self.f.params.len() != self.arg_count {
            return self.finish(Outcome::InvalidProgram(format!(
                "function {} expects {} arguments, got {}",
                self.f.name,
                self.f.params.len(),
                self.arg_count
            )));
        }
        let mut block = self.f.entry;
        let mut block_args: Vec<RVal> = Vec::new();
        loop {
            let f = self.f;
            if !f.block_exists(block) {
                return self.finish(Outcome::InvalidProgram(format!(
                    "block {block:?} does not exist"
                )));
            }
            let params = &f.blocks[block].params;
            if params.len() != block_args.len() {
                return self.finish(Outcome::InvalidProgram(format!(
                    "block {} expects {} arguments, got {}",
                    f.blocks[block].name,
                    params.len(),
                    block_args.len()
                )));
            }
            for (&param, arg) in params.iter().zip(block_args.drain(..)) {
                self.env.insert(param, arg);
            }
            for inst in &f.blocks[block].insts {
                self.steps += 1;
                if self.steps > self.max_steps {
                    return self.finish(Outcome::StepLimit);
                }
                match self.instruction(inst) {
                    Ok(()) => {}
                    Err(outcome) => return self.finish(outcome),
                }
            }
            self.steps += 1;
            if self.steps > self.max_steps {
                return self.finish(Outcome::StepLimit);
            }
            let Some(term) = &f.blocks[block].term else {
                return self.finish(Outcome::InvalidProgram(format!(
                    "block {} has no terminator",
                    f.blocks[block].name
                )));
            };
            match self.terminator(term, &mut block_args, block) {
                Ok(next) => block = next,
                Err(outcome) => return self.finish(outcome),
            }
        }
    }

    fn finish(&self, outcome: Outcome) -> EvalResult {
        // `run` returns outcomes directly; `finish` is only a convenience for errors and limits.
        EvalResult {
            outcome,
            counts: self.counts.clone(),
            steps: self.steps,
        }
    }

    fn get(&self, v: ValueId) -> Option<RVal> {
        self.env.get(&v).cloned()
    }

    fn tag_region(&mut self, value: &RVal, region: RegionId) -> Result<(), Outcome> {
        if let RVal::Array(id) = value {
            let scoped = self.f.region_exists(region)
                && matches!(
                    self.f.regions[region].kind,
                    RegionKind::Function | RegionKind::LoopIteration
                );
            let Some(obj) = self.heap.get_mut(*id) else {
                return Err(self.defect(DefectKind::OwnershipViolation, None, None));
            };
            if obj.freed || obj.owners == 0 {
                return Err(self.defect(DefectKind::OwnershipViolation, None, None));
            }
            if scoped && obj.owners != 1 {
                return Err(self.defect(DefectKind::OwnershipViolation, None, None));
            }
            if let Some(existing) = obj.region
                && existing != region
            {
                return Err(self.defect(DefectKind::OwnershipViolation, None, None));
            }
            obj.region = Some(region);
        }
        Ok(())
    }

    fn region_reset(&mut self, region: RegionId) -> Result<(), Outcome> {
        for obj in &mut self.heap {
            if obj.region == Some(region) && !obj.freed {
                obj.owners = 0;
                obj.freed = true;
            }
        }
        Ok(())
    }

    fn call_direct(&mut self, callee: &str, args: &[ValueId]) -> Result<Option<RVal>, Outcome> {
        let Some(functions) = self.module else {
            return Err(self.invalid(&format!(
                "direct call to {callee} requires module evaluation"
            )));
        };
        if self.call_depth >= 64 {
            return Err(self.invalid("direct call nesting exceeds 64"));
        }
        let mut call_args = Vec::with_capacity(args.len());
        for arg in args {
            let value = self.value(*arg)?;
            call_args.push(self.export(&value)?);
        }
        let Some(callee_fn) = functions.iter().find(|f| f.name == callee) else {
            return Err(self.invalid(&format!("direct call target {callee} is not defined")));
        };
        if callee_fn.params.len() != call_args.len() {
            return Err(self.invalid(&format!(
                "direct call to {callee} passed {} arguments, callee expects {}",
                call_args.len(),
                callee_fn.params.len()
            )));
        }
        let remaining = self.max_steps.saturating_sub(self.steps);
        let mut child = Evaluator::new_with_module(
            callee_fn,
            Some(functions),
            &call_args,
            remaining,
            self.trace_enabled,
        );
        child.call_depth = self.call_depth + 1;
        let child_result = child.run();
        self.steps = self.steps.saturating_add(child.steps);
        self.counts.merge(&child_result.counts);
        if self.trace_enabled {
            self.trace.append(&mut child.trace);
        }
        match child_result.outcome {
            Outcome::Returned(value) => Ok(Some(self.import(&value, false))),
            Outcome::StepLimit => Err(Outcome::StepLimit),
            other => Err(other),
        }
    }

    fn instruction(&mut self, inst: &Instruction) -> Result<(), Outcome> {
        self.counts.instructions += 1;
        let result = match &inst.op {
            InstOp::Const(c) => {
                self.counts.constants += 1;
                let value = match c {
                    Const::Int(v) => RVal::Int(
                        i32::try_from(*v)
                            .map_err(|_| self.invalid("Int constant outside the i32 domain"))?,
                    ),
                    Const::Bool(v) => RVal::Bool(*v),
                    Const::FloatBits(bits) => RVal::Float(f64::from_bits(*bits)),
                    Const::String(s) => RVal::String(s.to_string()),
                };
                Some(value)
            }
            InstOp::Binary { op, lhs, rhs } => {
                self.counts.int_ops += 1;
                let l = self.value(*lhs)?;
                let r = self.value(*rhs)?;
                Some(self.int_binary(*op, l, r)?)
            }
            InstOp::Unary { op, operand } => {
                self.counts.int_ops += 1;
                let value = self.value(*operand)?;
                Some(match (op, value) {
                    (UnaryOp::Neg, RVal::Int(v)) => RVal::Int(v.wrapping_neg()),
                    (UnaryOp::Not, RVal::Bool(v)) => RVal::Bool(!v),
                    _ => return Err(self.invalid("unary operand type mismatch")),
                })
            }
            InstOp::FloatBinary { op, lhs, rhs } => {
                self.counts.float_ops += 1;
                let l = match self.value(*lhs)? {
                    RVal::Float(v) => v,
                    _ => return Err(self.invalid("float lhs type mismatch")),
                };
                let r = match self.value(*rhs)? {
                    RVal::Float(v) => v,
                    _ => return Err(self.invalid("float rhs type mismatch")),
                };
                Some(match op {
                    FloatOp::Add => RVal::Float(l + r),
                    FloatOp::Sub => RVal::Float(l - r),
                    FloatOp::Mul => RVal::Float(l * r),
                    FloatOp::Div => RVal::Float(l / r),
                    FloatOp::Eq => RVal::Bool(l == r),
                    FloatOp::Ne => RVal::Bool(l != r),
                    FloatOp::Lt => RVal::Bool(l < r),
                    FloatOp::Le => RVal::Bool(l <= r),
                    FloatOp::Gt => RVal::Bool(l > r),
                    FloatOp::Ge => RVal::Bool(l >= r),
                })
            }
            InstOp::FloatNeg { value } => {
                self.counts.float_ops += 1;
                let v = match self.value(*value)? {
                    RVal::Float(v) => v,
                    _ => return Err(self.invalid("float neg operand type mismatch")),
                };
                Some(RVal::Float(f64::from_bits(v.to_bits() ^ (1u64 << 63))))
            }
            InstOp::Sqrt { value } => {
                self.counts.float_ops += 1;
                let v = match self.value(*value)? {
                    RVal::Float(v) => v,
                    _ => return Err(self.invalid("sqrt operand type mismatch")),
                };
                Some(RVal::Float(v.sqrt()))
            }
            InstOp::ArrayLen { array } => {
                self.counts.array_len += 1;
                let v = self.value(*array)?;
                let len = match v {
                    RVal::Array(id) => {
                        let Some(obj) = self.heap.get(id) else {
                            return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                        };
                        if obj.freed || obj.owners == 0 {
                            return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                        }
                        obj.elements.len()
                    }
                    RVal::String(s) => s.len(),
                    _ => return Err(self.invalid("ArrayLen operand is not array or string")),
                };
                Some(RVal::Int(len as i32))
            }
            InstOp::ArrayGet { array, index, .. } | InstOp::ArrayGetProven { array, index } => {
                let proven = matches!(&inst.op, InstOp::ArrayGetProven { .. });
                if proven {
                    self.counts.array_get_proven += 1;
                } else {
                    self.counts.array_get += 1;
                }
                let id = self.array_id(*array)?;
                let index = self.int(*index)?;
                let (freed, owners, len) = {
                    let obj = &self.heap[id];
                    (obj.freed, obj.owners, obj.elements.len())
                };
                if freed || owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                if index < 0 || index as usize >= len {
                    return Err(self.defect(DefectKind::IndexOutOfBounds, None, None));
                }
                let value = self.heap[id].elements[index as usize].clone();
                if self.extraction_result_owns_reference(inst.result) {
                    self.retain_value_refs(&value)?;
                }
                Some(value)
            }
            InstOp::ArraySetUnique {
                array,
                index,
                value,
                ..
            } => {
                self.counts.array_set_unique += 1;
                let id = self.array_id(*array)?;
                let index = self.int(*index)?;
                let value = self.value(*value)?;
                let (len, owners, freed) = {
                    let obj = &self.heap[id];
                    (obj.elements.len(), obj.owners, obj.freed)
                };
                if freed || owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                if owners != 1 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                if index < 0 || index as usize >= len {
                    return Err(self.defect(DefectKind::IndexOutOfBounds, None, None));
                }
                let old = self.heap[id].elements[index as usize].clone();
                self.retain_value_refs(&value)?;
                self.release_value_refs(&old);
                self.heap[id].elements[index as usize] = value;
                Some(RVal::Array(id))
            }
            InstOp::ArraySetCopy {
                array,
                index,
                value,
                ..
            } => {
                self.counts.array_set_copy += 1;
                let id = self.array_id(*array)?;
                let index = self.int(*index)?;
                let value = self.value(*value)?;
                let (elements, freed, owners) = {
                    let obj = &self.heap[id];
                    (obj.elements.clone(), obj.freed, obj.owners)
                };
                if freed || owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                if index < 0 || index as usize >= elements.len() {
                    return Err(self.defect(DefectKind::IndexOutOfBounds, None, None));
                }
                let mut copy = elements;
                for element in &copy {
                    self.retain_value_refs(element)?;
                }
                self.retain_value_refs(&value)?;
                let old = std::mem::replace(&mut copy[index as usize], value);
                self.release_value_refs(&old);
                self.heap.push(ArrayObj {
                    elements: copy,
                    owners: 1,
                    freed: false,
                    region: None,
                });
                Some(RVal::Array(self.heap.len() - 1))
            }
            InstOp::ArrayRepeat { value, len } => {
                self.counts.array_alloc += 1;
                let len = self.int(*len)?;
                let value = self.value(*value)?;
                let elements = if len <= 0 {
                    Vec::new()
                } else {
                    let count = len as usize;
                    let mut elements = Vec::with_capacity(count);
                    for _ in 0..count {
                        self.retain_value_refs(&value)?;
                        elements.push(value.clone());
                    }
                    elements
                };
                self.heap.push(ArrayObj {
                    elements,
                    owners: 1,
                    freed: false,
                    region: None,
                });
                Some(RVal::Array(self.heap.len() - 1))
            }
            InstOp::ArrayFromList { elems } => {
                self.counts.array_alloc += 1;
                let mut elements = Vec::with_capacity(elems.len());
                for &e in elems {
                    let value = self.value(e)?;
                    self.retain_value_refs(&value)?;
                    elements.push(value);
                }
                self.heap.push(ArrayObj {
                    elements,
                    owners: 1,
                    freed: false,
                    region: None,
                });
                Some(RVal::Array(self.heap.len() - 1))
            }
            InstOp::RecordNew { fields } => {
                self.counts.record_new += 1;
                let mut values = Vec::with_capacity(fields.len());
                for &f in fields {
                    let value = self.value(f)?;
                    self.retain_value_refs(&value)?;
                    values.push(value);
                }
                Some(RVal::Record(values))
            }
            InstOp::RecordGet { base, index } => {
                self.counts.record_get += 1;
                match self.value(*base)? {
                    RVal::Record(fields) => {
                        let field = fields
                            .get(*index)
                            .cloned()
                            .ok_or_else(|| self.invalid("record field out of range"))?;
                        if self.extraction_result_owns_reference(inst.result) {
                            self.retain_value_refs(&field)?;
                        }
                        Some(field)
                    }
                    _ => return Err(self.invalid("record get on non-record")),
                }
            }
            InstOp::Share { value } => {
                self.counts.shares += 1;
                let id = self.array_id(*value)?;
                let (freed, owners) = {
                    let obj = &self.heap[id];
                    (obj.freed, obj.owners)
                };
                if freed || owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                self.heap[id].owners += 1;
                Some(RVal::Array(id))
            }
            InstOp::EnumNew { variant, fields } => {
                self.counts.enum_new += 1;
                let mut values = Vec::with_capacity(fields.len());
                for &field in fields {
                    let value = self.value(field)?;
                    self.retain_value_refs(&value)?;
                    values.push(value);
                }
                Some(RVal::Sum {
                    variant: *variant,
                    fields: values,
                })
            }
            InstOp::EnumTag { value } => {
                self.counts.enum_tag += 1;
                match self.value(*value)? {
                    RVal::Sum { variant, .. } => Some(RVal::Int(variant as i32)),
                    _ => return Err(self.invalid("EnumTag operand is not a sum value")),
                }
            }
            InstOp::EnumField {
                value,
                variant,
                index,
            } => {
                self.counts.enum_field += 1;
                match self.value(*value)? {
                    RVal::Sum {
                        variant: actual,
                        fields,
                    } => {
                        if actual != *variant {
                            return Err(self.invalid("EnumField variant does not match value"));
                        }
                        let field = fields
                            .get(*index)
                            .cloned()
                            .ok_or_else(|| self.invalid("EnumField index out of range"))?;
                        if self.extraction_result_owns_reference(inst.result) {
                            self.retain_value_refs(&field)?;
                        }
                        Some(field)
                    }
                    _ => return Err(self.invalid("EnumField operand is not a sum value")),
                }
            }
            InstOp::OwnershipUnique { value } => {
                self.counts.ownership_checks += 1;
                let id = self.array_id(*value)?;
                let Some(obj) = self.heap.get(id) else {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                };
                if obj.freed || obj.owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                Some(RVal::Bool(obj.owners == 1))
            }
            InstOp::StringAppend { lhs, rhs } => {
                self.counts.string_append += 1;
                let l = match self.value(*lhs)? {
                    RVal::String(v) => v,
                    _ => return Err(self.invalid("StringAppend lhs is not String")),
                };
                let r = match self.value(*rhs)? {
                    RVal::String(v) => v,
                    _ => return Err(self.invalid("StringAppend rhs is not String")),
                };
                let mut out = l;
                out.push_str(&r);
                Some(RVal::String(out))
            }
            InstOp::Drop { value } => {
                self.counts.drops += 1;
                if self.trace_enabled {
                    self.trace.push(TraceEvent::Drop { value: *value });
                }
                match self.value(*value)? {
                    RVal::Array(id) => {
                        let (freed, owners) = {
                            let obj = &self.heap[id];
                            (obj.freed, obj.owners)
                        };
                        if freed || owners == 0 {
                            return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                        }
                        let obj = &mut self.heap[id];
                        obj.owners -= 1;
                        if obj.owners == 0 {
                            obj.freed = true;
                        }
                    }
                    RVal::String(_) | RVal::Record(_) | RVal::Sum { .. } | RVal::Error(_) => {}
                    _ => return Err(self.invalid("Drop requires a heap-owned value")),
                }
                None
            }
            InstOp::Alias { value } => {
                self.counts.aliases += 1;
                let v = self.value(*value)?;
                self.ensure_live_value(&v)?;
                Some(v)
            }
            InstOp::RegionReset { region } => {
                self.counts.region_resets += 1;
                self.region_reset(*region)?;
                None
            }
            InstOp::DirectCall { callee, args } => {
                self.counts.direct_calls += 1;
                self.call_direct(callee, args)?
            }
            InstOp::ReprConvert { value, .. } => {
                self.counts.conversions += 1;
                Some(self.value(*value)?)
            }
            InstOp::Observe(event) => {
                self.counts.observations += 1;
                if self.trace_enabled {
                    self.trace.push(TraceEvent::Observation {
                        kind: event.kind,
                        order: event.order,
                        detail: event.detail.clone(),
                    });
                }
                None
            }
        };
        if let Some(result_id) = inst.result {
            let value = result.ok_or_else(|| {
                self.invalid("instruction has a result value but produced no runtime value")
            })?;
            if let Some(region) = self.f.values[result_id].facts.region {
                self.tag_region(&value, region)?;
            }
            self.env.insert(result_id, value);
        }
        Ok(())
    }

    fn terminator(
        &mut self,
        term: &Terminator,
        block_args: &mut Vec<RVal>,
        block: BlockId,
    ) -> Result<BlockId, Outcome> {
        use crate::ir::Terminator::*;
        match term {
            Br(branch) => {
                self.counts.branches += 1;
                *block_args = self.branch_args(branch)?;
                Ok(branch.target)
            }
            CondBr {
                cond,
                then_branch,
                else_branch,
            } => {
                self.counts.branches += 1;
                let cond = self.bool(*cond)?;
                let branch = if cond { then_branch } else { else_branch };
                *block_args = self.branch_args(branch)?;
                Ok(branch.target)
            }
            Guard { cond, pass, fail } => {
                let role = self
                    .guard_roles
                    .get(&block)
                    .copied()
                    .unwrap_or(GuardRole::Other);
                match role {
                    GuardRole::Bounds => self.counts.bounds_guards += 1,
                    GuardRole::Ownership => self.counts.ownership_guards += 1,
                    GuardRole::Other => self.counts.other_guards += 1,
                }
                let cond = self.bool(*cond)?;
                let branch = if cond {
                    pass.as_ref()
                        .ok_or_else(|| self.invalid("guard has no pass branch at run time"))?
                } else {
                    fail.as_ref()
                        .ok_or_else(|| self.invalid("guard has no fail branch at run time"))?
                };
                *block_args = self.branch_args(branch)?;
                Ok(branch.target)
            }
            Defect(defect) => {
                let message = self.defect_message(&defect.message)?;
                self.counts.defects_raised += 1;
                if self.trace_enabled {
                    self.trace.push(TraceEvent::Defect {
                        kind: defect.kind,
                        order: defect.order,
                    });
                }
                Err(Outcome::Defect {
                    kind: defect.kind,
                    order: Some(defect.order),
                    message,
                })
            }
            Fail { error, order } => {
                let value = self.export(&self.value(*error)?)?;
                if self.trace_enabled {
                    self.trace.push(TraceEvent::Fail { order: *order });
                }
                Err(Outcome::Failed {
                    error: value,
                    order: *order,
                })
            }
            Return { value } => {
                let exported = self.export(&self.value(*value)?)?;
                Err(Outcome::Returned(exported))
            }
            Unreachable => Err(Outcome::Unreachable),
        }
    }

    fn branch_args(&self, branch: &Branch) -> Result<Vec<RVal>, Outcome> {
        let mut args = Vec::with_capacity(branch.args.len());
        for &v in &branch.args {
            args.push(self.value(v)?);
        }
        Ok(args)
    }

    fn value(&self, v: ValueId) -> Result<RVal, Outcome> {
        self.get(v)
            .ok_or_else(|| self.invalid(&format!("value {v:?} is not bound")))
    }

    fn int(&self, v: ValueId) -> Result<i32, Outcome> {
        match self.value(v)? {
            RVal::Int(v) => Ok(v),
            _ => Err(self.invalid("expected Int value")),
        }
    }

    fn bool(&self, v: ValueId) -> Result<bool, Outcome> {
        match self.value(v)? {
            RVal::Bool(v) => Ok(v),
            _ => Err(self.invalid("expected Bool value")),
        }
    }

    fn array_id(&self, v: ValueId) -> Result<usize, Outcome> {
        match self.value(v)? {
            RVal::Array(id) => Ok(id),
            _ => Err(self.invalid("expected Array value")),
        }
    }

    fn defect_message(&self, message: &DefectMessage) -> Result<Option<String>, Outcome> {
        match message {
            DefectMessage::None => Ok(None),
            DefectMessage::Static(text) => Ok(Some(text.to_string())),
            DefectMessage::Value(value) => match self.value(*value)? {
                RVal::String(text) => Ok(Some(text)),
                _ => Err(self.invalid("defect message value is not a String")),
            },
            DefectMessage::ArraySetOutOfRange { index, size } => {
                let index = self.int(*index)?;
                let size = self.int(*size)?;
                Ok(Some(format!(
                    "Array.set was given position {index} in an array of size {size}"
                )))
            }
        }
    }

    fn int_binary(&self, op: BinaryOp, l: RVal, r: RVal) -> Result<RVal, Outcome> {
        match (op, l, r) {
            (BinaryOp::Add, RVal::Int(a), RVal::Int(b)) => Ok(RVal::Int(a.wrapping_add(b))),
            (BinaryOp::Sub, RVal::Int(a), RVal::Int(b)) => Ok(RVal::Int(a.wrapping_sub(b))),
            (BinaryOp::Mul, RVal::Int(a), RVal::Int(b)) => Ok(RVal::Int(a.wrapping_mul(b))),
            (BinaryOp::And, RVal::Bool(a), RVal::Bool(b)) => Ok(RVal::Bool(a && b)),
            (BinaryOp::Or, RVal::Bool(a), RVal::Bool(b)) => Ok(RVal::Bool(a || b)),
            (BinaryOp::Rem, RVal::Int(a), RVal::Int(b)) => {
                if b == 0 || (a == i32::MIN && b == -1) {
                    Err(self.invalid("Int Rem by zero or overflow"))
                } else {
                    Ok(RVal::Int(a % b))
                }
            }
            (BinaryOp::Eq, RVal::Bool(a), RVal::Bool(b)) => Ok(RVal::Bool(a == b)),
            (BinaryOp::Ne, RVal::Bool(a), RVal::Bool(b)) => Ok(RVal::Bool(a != b)),
            (BinaryOp::Eq, RVal::Int(a), RVal::Int(b)) => Ok(RVal::Bool(a == b)),
            (BinaryOp::Ne, RVal::Int(a), RVal::Int(b)) => Ok(RVal::Bool(a != b)),
            (BinaryOp::Lt, RVal::Int(a), RVal::Int(b)) => Ok(RVal::Bool(a < b)),
            (BinaryOp::Le, RVal::Int(a), RVal::Int(b)) => Ok(RVal::Bool(a <= b)),
            (BinaryOp::Gt, RVal::Int(a), RVal::Int(b)) => Ok(RVal::Bool(a > b)),
            (BinaryOp::Ge, RVal::Int(a), RVal::Int(b)) => Ok(RVal::Bool(a >= b)),
            _ => Err(self.invalid("Int/Bool binary operand type mismatch")),
        }
    }

    fn invalid(&self, message: &str) -> Outcome {
        Outcome::InvalidProgram(message.to_owned())
    }

    fn defect(
        &mut self,
        kind: DefectKind,
        order: Option<OrderToken>,
        message: Option<String>,
    ) -> Outcome {
        self.counts.defects_raised += 1;
        Outcome::Defect {
            kind,
            order,
            message,
        }
    }
}

fn collect_defs(f: &Function) -> FxHashMap<ValueId, &InstOp> {
    let mut defs = FxHashMap::default();
    for (_, block) in f.blocks.iter() {
        for inst in &block.insts {
            if let Some(result) = inst.result {
                defs.insert(result, &inst.op);
            }
        }
    }
    defs
}

/// Classifies guards for counting. This is a static dependency heuristic, not a proof: a guard
/// condition that depends on both `OwnershipUnique` and `ArrayLen` counts as ownership (checked
/// first), and a condition passed through a block/function parameter or computed only from such
/// parameters counts as `Other`. Bounds and ownership guards with explicit local conditions are
/// classified as intended; combined conditions must be split to be counted in both categories.
fn compute_guard_roles(f: &Function) -> FxHashMap<BlockId, GuardRole> {
    let defs = collect_defs(f);
    let mut roles = FxHashMap::default();
    for (bid, block) in f.blocks.iter() {
        if let Some(Terminator::Guard { cond, .. }) = &block.term {
            let mut stack = vec![*cond];
            let mut seen = FxHashSet::default();
            let mut bounds = false;
            let mut ownership = false;
            while let Some(v) = stack.pop() {
                if !seen.insert(v) {
                    continue;
                }
                if let Some(op) = defs.get(&v) {
                    match op {
                        InstOp::OwnershipUnique { .. } => ownership = true,
                        InstOp::ArrayLen { .. } => bounds = true,
                        InstOp::Binary { lhs, rhs, .. } => {
                            stack.push(*lhs);
                            stack.push(*rhs);
                        }
                        InstOp::Unary { operand, .. } => stack.push(*operand),
                        _ => {}
                    }
                }
            }
            let role = if ownership {
                GuardRole::Ownership
            } else if bounds {
                GuardRole::Bounds
            } else {
                GuardRole::Other
            };
            roles.insert(bid, role);
        }
    }
    roles
}
