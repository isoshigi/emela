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
//! - direct calls share one heap: array arguments and results keep object identity, and the
//!   convention-aware evaluator (`eval_materialized_module` and its traced/limited variants)
//!   deep-copies `reference-counted`/`deopt` heap arguments into fresh callee-owned objects while
//!   passing `borrowed`, `region`, `unique` and `value` arguments without copying;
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
    /// Array heap objects created, including parameter imports and recursive copies.
    pub array_heap_allocations: u64,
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
    pub value_copies: u64,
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
        self.array_heap_allocations += other.array_heap_allocations;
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
        self.value_copies += other.value_copies;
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
            "instr={} int={} float={} len={} aget={} aproven={} aset_u={} aset_c={} alloc={} rec_new={} rec_get={} own_chk={} str_app={} drop={} alias={} copy={} reset={} call={} conv={} obs={} br={} guards(bounds={},own={},other={}) defects={}",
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
            self.value_copies,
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
    eval_traced_inner(f, args, max_steps, false, None).result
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
    eval_traced_inner(f, args, max_steps, true, None)
}

fn eval_traced_inner(
    f: &Function,
    args: &[EvalValue],
    max_steps: u64,
    trace_enabled: bool,
    calls: Option<&[crate::plan::MaterializedCall]>,
) -> TracedEvalResult {
    let mut shared = SharedState {
        heap: Vec::new(),
        trace: Vec::new(),
        steps: 0,
        max_steps,
        trace_enabled,
        call_depth: 0,
        next_region_frame: 0,
    };
    let mut evaluator = Evaluator::new_root(f, None, 0, calls, args, &mut shared);
    let frame = evaluator.run_frame();
    let mut counts = frame.counts;
    let outcome = evaluator.finish_outcome(frame.outcome, &mut counts);
    let trace = std::mem::take(&mut shared.trace);
    let steps = shared.steps;
    TracedEvalResult {
        result: EvalResult {
            outcome,
            counts,
            steps,
        },
        trace,
    }
}

/// Evaluates function `entry` of a module with direct-call instructions resolved by function name.
///
/// Module functions run on one shared heap: array objects keep their identity across a direct
/// call, and `eval_module` applies no implicit call-boundary ownership operation. The
/// convention-aware boundary of materialised modules is implemented by
/// [`eval_materialized_module`] and [`eval_materialized_module_traced_with_limit`].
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
    eval_module_inner(functions, None, entry, args, max_steps, false).result
}

/// Traced module evaluation with an explicit step limit.
pub fn eval_module_traced_with_limit(
    functions: &[Function],
    entry: usize,
    args: &[EvalValue],
    max_steps: u64,
) -> TracedEvalResult {
    eval_module_inner(functions, None, entry, args, max_steps, true)
}

/// Evaluates a materialised module with its direct-call convention records using a shared heap.
///
/// Arguments with the `reference-counted` or `deopt` convention are deep-copied into fresh
/// callee-owned array objects before the call; `borrowed`, `region`, `unique` and `value`
/// arguments are passed without copying, so array identity and owner counts are shared. Returned
/// values are transferred to the caller without a second copy.
pub fn eval_materialized_module(
    functions: &[Function],
    calls: &[crate::plan::MaterializedCall],
    entry: usize,
    args: &[EvalValue],
) -> EvalResult {
    eval_materialized_module_with_limit(functions, calls, entry, args, 10_000_000)
}

/// [`eval_materialized_module`] with an explicit step limit.
pub fn eval_materialized_module_with_limit(
    functions: &[Function],
    calls: &[crate::plan::MaterializedCall],
    entry: usize,
    args: &[EvalValue],
    max_steps: u64,
) -> EvalResult {
    eval_module_inner(functions, Some(calls), entry, args, max_steps, false).result
}

/// Traced [`eval_materialized_module`] with an explicit step limit.
pub fn eval_materialized_module_traced_with_limit(
    functions: &[Function],
    calls: &[crate::plan::MaterializedCall],
    entry: usize,
    args: &[EvalValue],
    max_steps: u64,
) -> TracedEvalResult {
    eval_module_inner(functions, Some(calls), entry, args, max_steps, true)
}

fn eval_module_inner(
    functions: &[Function],
    calls: Option<&[crate::plan::MaterializedCall]>,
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
    let mut shared = SharedState {
        heap: Vec::new(),
        trace: Vec::new(),
        steps: 0,
        max_steps,
        trace_enabled,
        call_depth: 0,
        next_region_frame: 0,
    };
    let mut evaluator =
        Evaluator::new_root(function, Some(functions), entry, calls, args, &mut shared);
    let frame = evaluator.run_frame();
    let mut counts = frame.counts;
    let outcome = evaluator.finish_outcome(frame.outcome, &mut counts);
    let trace = std::mem::take(&mut shared.trace);
    let steps = shared.steps;
    TracedEvalResult {
        result: EvalResult {
            outcome,
            counts,
            steps,
        },
        trace,
    }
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
    /// The explicit region the object belongs to, qualified by the call-frame identity that
    /// tagged it so a callee's region id cannot match a caller region even when both frames run
    /// the same function.
    region: Option<(u64, RegionId)>,
}

/// State shared by every active frame of one module evaluation.
struct SharedState {
    heap: Vec<ArrayObj>,
    trace: Vec<TraceEvent>,
    steps: u64,
    max_steps: u64,
    trace_enabled: bool,
    call_depth: usize,
    next_region_frame: u64,
}

/// Internal frame outcome; returned values stay as heap references until the root frame exports
/// them as public `EvalValue`s.
#[derive(Debug)]
enum ExecOutcome {
    Returned(RVal),
    Defect {
        kind: DefectKind,
        order: Option<OrderToken>,
        message: Option<String>,
    },
    Failed {
        error: RVal,
        order: OrderToken,
    },
    Unreachable,
    StepLimit,
    InvalidProgram(String),
}

struct FrameResult {
    outcome: ExecOutcome,
    counts: OpCounts,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GuardRole {
    Bounds,
    Ownership,
    Other,
}

struct Evaluator<'f, 's> {
    f: &'f Function,
    module: Option<&'f [Function]>,
    function_index: usize,
    frame_id: u64,
    call_records: Option<&'f [crate::plan::MaterializedCall]>,
    shared: &'s mut SharedState,
    env: FxHashMap<ValueId, RVal>,
    counts: OpCounts,
    arg_count: usize,
    guard_roles: FxHashMap<BlockId, GuardRole>,
    static_mode: bool,
}

impl<'f, 's> Evaluator<'f, 's> {
    fn new_root(
        f: &'f Function,
        module: Option<&'f [Function]>,
        function_index: usize,
        call_records: Option<&'f [crate::plan::MaterializedCall]>,
        args: &[EvalValue],
        shared: &'s mut SharedState,
    ) -> Self {
        let guard_roles = compute_guard_roles(f);
        let frame_id = shared.next_region_frame;
        shared.next_region_frame += 1;
        let mut evaluator = Evaluator {
            f,
            module,
            function_index,
            frame_id,
            call_records,
            shared,
            env: FxHashMap::default(),
            counts: OpCounts::default(),
            arg_count: args.len(),
            guard_roles,
            static_mode: f.static_pure_data,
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

    fn new_child(
        f: &'f Function,
        module: Option<&'f [Function]>,
        function_index: usize,
        call_records: Option<&'f [crate::plan::MaterializedCall]>,
        params: Vec<(ValueId, RVal)>,
        shared: &'s mut SharedState,
    ) -> Self {
        let guard_roles = compute_guard_roles(f);
        let mut env = FxHashMap::default();
        let arg_count = params.len();
        for (param, value) in params {
            env.insert(param, value);
        }
        let frame_id = shared.next_region_frame;
        shared.next_region_frame += 1;
        Evaluator {
            f,
            module,
            function_index,
            frame_id,
            call_records,
            shared,
            env,
            counts: OpCounts::default(),
            arg_count,
            guard_roles,
            static_mode: f.static_pure_data,
        }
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
                self.counts.array_heap_allocations += 1;
                self.shared.heap.push(ArrayObj {
                    elements,
                    owners: if shared { 2 } else { 1 },
                    freed: false,
                    region: None,
                });
                RVal::Array(self.shared.heap.len() - 1)
            }
        }
    }

    /// Public export: recursively checks liveness and copies the value into an `EvalValue`.
    fn export_public(shared: &SharedState, value: &RVal) -> Result<EvalValue, DefectKind> {
        match value {
            RVal::Int(v) => Ok(EvalValue::Int(*v)),
            RVal::Bool(v) => Ok(EvalValue::Bool(*v)),
            RVal::Float(v) => Ok(EvalValue::Float(*v)),
            RVal::String(v) => Ok(EvalValue::String(v.clone())),
            RVal::Error(v) => Ok(EvalValue::Error(v.clone())),
            RVal::Record(fields) => {
                let mut out = Vec::with_capacity(fields.len());
                for field in fields {
                    out.push(Self::export_public(shared, field)?);
                }
                Ok(EvalValue::Record(out))
            }
            RVal::Sum { variant, fields } => {
                let mut out = Vec::with_capacity(fields.len());
                for field in fields {
                    out.push(Self::export_public(shared, field)?);
                }
                Ok(EvalValue::Sum {
                    variant: *variant,
                    fields: out,
                })
            }
            RVal::Array(id) => {
                let Some(obj) = shared.heap.get(*id) else {
                    return Err(DefectKind::OwnershipViolation);
                };
                if obj.freed || obj.owners == 0 {
                    return Err(DefectKind::OwnershipViolation);
                }
                let elements = obj.elements.clone();
                let mut out = Vec::with_capacity(elements.len());
                for element in &elements {
                    out.push(Self::export_public(shared, element)?);
                }
                Ok(EvalValue::Array(out))
            }
        }
    }

    /// Recursive export liveness check used by `Return` and direct-call arguments.
    fn check_export_live(shared: &SharedState, value: &RVal) -> Result<(), DefectKind> {
        match value {
            RVal::Array(id) => {
                let Some(obj) = shared.heap.get(*id) else {
                    return Err(DefectKind::OwnershipViolation);
                };
                if obj.freed || obj.owners == 0 {
                    return Err(DefectKind::OwnershipViolation);
                }
                for element in &obj.elements {
                    Self::check_export_live(shared, element)?;
                }
                Ok(())
            }
            RVal::Record(fields) => {
                for field in fields {
                    Self::check_export_live(shared, field)?;
                }
                Ok(())
            }
            RVal::Sum { fields, .. } => {
                for field in fields {
                    Self::check_export_live(shared, field)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// Evaluator equivalent of the C backend's type helper for reference-counted/deopt argument
    /// copies: arrays are allocated fresh with one owner and recursively copied elements;
    /// records and sums copy their fields; strings and scalars are copied by value.
    fn copy_value(&mut self, value: &RVal) -> Result<RVal, ExecOutcome> {
        match value {
            RVal::Int(v) => Ok(RVal::Int(*v)),
            RVal::Bool(v) => Ok(RVal::Bool(*v)),
            RVal::Float(v) => Ok(RVal::Float(*v)),
            RVal::String(v) => Ok(RVal::String(v.clone())),
            RVal::Error(v) => Ok(RVal::Error(v.clone())),
            RVal::Record(fields) => {
                let mut out = Vec::with_capacity(fields.len());
                for field in fields {
                    out.push(self.copy_value(field)?);
                }
                Ok(RVal::Record(out))
            }
            RVal::Sum { variant, fields } => {
                let mut out = Vec::with_capacity(fields.len());
                for field in fields {
                    out.push(self.copy_value(field)?);
                }
                Ok(RVal::Sum {
                    variant: *variant,
                    fields: out,
                })
            }
            RVal::Array(id) => {
                let Some(obj) = self.shared.heap.get(*id) else {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                };
                if obj.freed || obj.owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                let elements = obj.elements.clone();
                let mut copied = Vec::with_capacity(elements.len());
                for element in &elements {
                    copied.push(self.copy_value(element)?);
                }
                self.counts.array_heap_allocations += 1;
                self.shared.heap.push(ArrayObj {
                    elements: copied,
                    owners: 1,
                    freed: false,
                    region: None,
                });
                Ok(RVal::Array(self.shared.heap.len() - 1))
            }
        }
    }

    fn ensure_live_value(&mut self, value: &RVal) -> Result<(), ExecOutcome> {
        match value {
            RVal::Array(id) => {
                let Some(obj) = self.shared.heap.get(*id) else {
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
    fn retain_value_refs(&mut self, value: &RVal) -> Result<(), ExecOutcome> {
        match value {
            RVal::Array(id) => {
                let Some(obj) = self.shared.heap.get_mut(*id) else {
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
                if let Some(obj) = self.shared.heap.get_mut(*id)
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

    fn run_frame(&mut self) -> FrameResult {
        if self.f.params.len() != self.arg_count {
            return self.frame(ExecOutcome::InvalidProgram(format!(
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
                return self.frame(ExecOutcome::InvalidProgram(format!(
                    "block {block:?} does not exist"
                )));
            }
            let params = &f.blocks[block].params;
            if params.len() != block_args.len() {
                return self.frame(ExecOutcome::InvalidProgram(format!(
                    "block {} expects {} arguments, got {}",
                    f.blocks[block].name,
                    params.len(),
                    block_args.len()
                )));
            }
            for (&param, arg) in params.iter().zip(block_args.drain(..)) {
                self.env.insert(param, arg);
            }
            let inst_count = f.blocks[block].insts.len();
            for inst_index in 0..inst_count {
                self.shared.steps += 1;
                if self.shared.steps > self.shared.max_steps {
                    return self.frame(ExecOutcome::StepLimit);
                }
                match self.instruction(block, inst_index, &f.blocks[block].insts[inst_index]) {
                    Ok(()) => {}
                    Err(outcome) => return self.frame(outcome),
                }
            }
            self.shared.steps += 1;
            if self.shared.steps > self.shared.max_steps {
                return self.frame(ExecOutcome::StepLimit);
            }
            let Some(term) = &f.blocks[block].term else {
                return self.frame(ExecOutcome::InvalidProgram(format!(
                    "block {} has no terminator",
                    f.blocks[block].name
                )));
            };
            match self.terminator(term, &mut block_args, block) {
                Ok(next) => block = next,
                Err(outcome) => return self.frame(outcome),
            }
        }
    }

    fn frame(&self, outcome: ExecOutcome) -> FrameResult {
        FrameResult {
            outcome,
            counts: self.counts.clone(),
        }
    }

    fn finish_outcome(&self, outcome: ExecOutcome, counts: &mut OpCounts) -> Outcome {
        match outcome {
            ExecOutcome::Returned(value) => match Self::export_public(self.shared, &value) {
                Ok(exported) => Outcome::Returned(exported),
                Err(kind) => {
                    counts.defects_raised += 1;
                    Outcome::Defect {
                        kind,
                        order: None,
                        message: None,
                    }
                }
            },
            ExecOutcome::Defect {
                kind,
                order,
                message,
            } => Outcome::Defect {
                kind,
                order,
                message,
            },
            ExecOutcome::Failed { error, order } => {
                match Self::export_public(self.shared, &error) {
                    Ok(exported) => Outcome::Failed {
                        error: exported,
                        order,
                    },
                    Err(kind) => {
                        counts.defects_raised += 1;
                        Outcome::Defect {
                            kind,
                            order: None,
                            message: None,
                        }
                    }
                }
            }
            ExecOutcome::Unreachable => Outcome::Unreachable,
            ExecOutcome::StepLimit => Outcome::StepLimit,
            ExecOutcome::InvalidProgram(message) => Outcome::InvalidProgram(message),
        }
    }

    fn get(&self, v: ValueId) -> Option<RVal> {
        self.env.get(&v).cloned()
    }

    fn tag_region(&mut self, value: &RVal, region: RegionId) -> Result<(), ExecOutcome> {
        if let RVal::Array(id) = value {
            let scoped = self.f.region_exists(region)
                && matches!(
                    self.f.regions[region].kind,
                    RegionKind::Function | RegionKind::LoopIteration
                );
            let key = (self.frame_id, region);
            let Some(obj) = self.shared.heap.get_mut(*id) else {
                return Err(self.defect(DefectKind::OwnershipViolation, None, None));
            };
            if obj.freed || obj.owners == 0 {
                return Err(self.defect(DefectKind::OwnershipViolation, None, None));
            }
            if scoped && obj.owners != 1 {
                return Err(self.defect(DefectKind::OwnershipViolation, None, None));
            }
            if let Some(existing) = obj.region
                && existing != key
            {
                return Err(self.defect(DefectKind::OwnershipViolation, None, None));
            }
            obj.region = Some(key);
        }
        Ok(())
    }

    fn region_reset(&mut self, region: RegionId) -> Result<(), ExecOutcome> {
        let key = (self.frame_id, region);
        for obj in &mut self.shared.heap {
            if obj.region == Some(key) && !obj.freed {
                obj.owners = 0;
                obj.freed = true;
            }
        }
        Ok(())
    }

    fn call_direct(
        &mut self,
        block: BlockId,
        inst_index: usize,
        result: Option<ValueId>,
        callee: &str,
        args: &[ValueId],
    ) -> Result<Option<RVal>, ExecOutcome> {
        let Some(functions) = self.module else {
            return Err(self.invalid(&format!(
                "direct call to {callee} requires module evaluation"
            )));
        };
        if self.shared.call_depth >= 64 {
            return Err(self.invalid("direct call nesting exceeds 64"));
        }
        let record = if let Some(records) = self.call_records {
            let matches: Vec<&crate::plan::MaterializedCall> = records
                .iter()
                .filter(|record| {
                    record.caller == self.function_index
                        && record.block == block
                        && record.instruction == inst_index
                        && record.args == args
                        && record.result == result
                })
                .collect();
            if matches.len() != 1 {
                return Err(self.invalid(&format!(
                    "direct call to {callee} has {} matching call records, expected one",
                    matches.len()
                )));
            }
            let record = matches[0];
            let Some(callee_index) = functions.iter().position(|f| f.name == callee) else {
                return Err(self.invalid(&format!("direct call target {callee} is not defined")));
            };
            if record.callee != callee_index {
                return Err(self.invalid(&format!(
                    "direct call target {callee} does not match callee index {}",
                    record.callee
                )));
            }
            if record.arg_conventions.len() != args.len() {
                return Err(self.invalid(&format!(
                    "direct call to {callee} has {} argument conventions for {} arguments",
                    record.arg_conventions.len(),
                    args.len()
                )));
            }
            Some(record)
        } else {
            None
        };
        let mut raw_args = Vec::with_capacity(args.len());
        for arg in args {
            let value = self.value(*arg)?;
            if let Err(kind) = Self::check_export_live(self.shared, &value) {
                return Err(self.defect(kind, None, None));
            }
            raw_args.push(value);
        }
        let mut call_args = Vec::with_capacity(raw_args.len());
        for (index, value) in raw_args.into_iter().enumerate() {
            let convention = record.and_then(|r| r.arg_conventions.get(index).copied());
            let copied = matches!(
                convention,
                Some(crate::plan::Convention::ReferenceCounted | crate::plan::Convention::Deopt)
            );
            call_args.push(if copied {
                self.copy_value(&value)?
            } else {
                value
            });
        }
        let Some((callee_index, callee_fn)) =
            functions.iter().enumerate().find(|(_, f)| f.name == callee)
        else {
            return Err(self.invalid(&format!("direct call target {callee} is not defined")));
        };
        if callee_fn.params.len() != call_args.len() {
            return Err(self.invalid(&format!(
                "direct call to {callee} passed {} arguments, callee expects {}",
                call_args.len(),
                callee_fn.params.len()
            )));
        }
        let params: Vec<(ValueId, RVal)> =
            callee_fn.params.iter().copied().zip(call_args).collect();
        let child_frame = {
            self.shared.call_depth += 1;
            let mut child = Evaluator::new_child(
                callee_fn,
                Some(functions),
                callee_index,
                self.call_records,
                params,
                self.shared,
            );
            let frame = child.run_frame();
            self.shared.call_depth -= 1;
            frame
        };
        self.counts.merge(&child_frame.counts);
        match child_frame.outcome {
            ExecOutcome::Returned(value) => Ok(Some(value)),
            ExecOutcome::StepLimit => Err(ExecOutcome::StepLimit),
            other => Err(other),
        }
    }

    fn instruction(
        &mut self,
        block: BlockId,
        inst_index: usize,
        inst: &Instruction,
    ) -> Result<(), ExecOutcome> {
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
                        let Some(obj) = self.shared.heap.get(id) else {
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
                    let obj = &self.shared.heap[id];
                    (obj.freed, obj.owners, obj.elements.len())
                };
                if freed || owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                if index < 0 || index as usize >= len {
                    return Err(self.defect(DefectKind::IndexOutOfBounds, None, None));
                }
                let value = self.shared.heap[id].elements[index as usize].clone();
                if !self.static_mode && self.extraction_result_owns_reference(inst.result) {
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
                    let obj = &self.shared.heap[id];
                    (obj.elements.len(), obj.owners, obj.freed)
                };
                if freed || owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                if !self.static_mode && owners != 1 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                if index < 0 || index as usize >= len {
                    return Err(self.defect(DefectKind::IndexOutOfBounds, None, None));
                }
                let old = self.shared.heap[id].elements[index as usize].clone();
                if !self.static_mode {
                    self.retain_value_refs(&value)?;
                    self.release_value_refs(&old);
                }
                self.shared.heap[id].elements[index as usize] = value;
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
                    let obj = &self.shared.heap[id];
                    (obj.elements.clone(), obj.freed, obj.owners)
                };
                if freed || owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                if index < 0 || index as usize >= elements.len() {
                    return Err(self.defect(DefectKind::IndexOutOfBounds, None, None));
                }
                let mut copy = if self.static_mode {
                    let mut copied = Vec::with_capacity(elements.len());
                    for (i, element) in elements.iter().enumerate() {
                        if i == index as usize {
                            copied.push(value.clone());
                        } else {
                            copied.push(self.copy_value(element)?);
                        }
                    }
                    copied
                } else {
                    for element in &elements {
                        self.retain_value_refs(element)?;
                    }
                    self.retain_value_refs(&value)?;
                    elements
                };
                if !self.static_mode {
                    let old = std::mem::replace(&mut copy[index as usize], value);
                    self.release_value_refs(&old);
                }
                self.counts.array_heap_allocations += 1;
                self.shared.heap.push(ArrayObj {
                    elements: copy,
                    owners: 1,
                    freed: false,
                    region: None,
                });
                Some(RVal::Array(self.shared.heap.len() - 1))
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
                        if self.static_mode {
                            elements.push(self.copy_value(&value)?);
                        } else {
                            self.retain_value_refs(&value)?;
                            elements.push(value.clone());
                        }
                    }
                    elements
                };
                self.counts.array_heap_allocations += 1;
                self.shared.heap.push(ArrayObj {
                    elements,
                    owners: 1,
                    freed: false,
                    region: None,
                });
                Some(RVal::Array(self.shared.heap.len() - 1))
            }
            InstOp::ArrayFromList { elems } => {
                self.counts.array_alloc += 1;
                let mut elements = Vec::with_capacity(elems.len());
                for &e in elems {
                    let value = self.value(e)?;
                    if self.static_mode {
                        elements.push(self.copy_value(&value)?);
                    } else {
                        self.retain_value_refs(&value)?;
                        elements.push(value);
                    }
                }
                self.counts.array_heap_allocations += 1;
                self.shared.heap.push(ArrayObj {
                    elements,
                    owners: 1,
                    freed: false,
                    region: None,
                });
                Some(RVal::Array(self.shared.heap.len() - 1))
            }
            InstOp::RecordNew { fields } => {
                self.counts.record_new += 1;
                let mut values = Vec::with_capacity(fields.len());
                for &f in fields {
                    let value = self.value(f)?;
                    if !self.static_mode {
                        self.retain_value_refs(&value)?;
                    }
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
                        if !self.static_mode && self.extraction_result_owns_reference(inst.result) {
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
                    let obj = &self.shared.heap[id];
                    (obj.freed, obj.owners)
                };
                if freed || owners == 0 {
                    return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                }
                self.shared.heap[id].owners += 1;
                Some(RVal::Array(id))
            }
            InstOp::EnumNew { variant, fields } => {
                self.counts.enum_new += 1;
                let mut values = Vec::with_capacity(fields.len());
                for &field in fields {
                    let value = self.value(field)?;
                    if !self.static_mode {
                        self.retain_value_refs(&value)?;
                    }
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
                        if !self.static_mode && self.extraction_result_owns_reference(inst.result) {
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
                let Some(obj) = self.shared.heap.get(id) else {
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
                if self.shared.trace_enabled {
                    self.shared.trace.push(TraceEvent::Drop { value: *value });
                }
                match self.value(*value)? {
                    RVal::Array(id) => {
                        let (freed, owners) = {
                            let obj = &self.shared.heap[id];
                            (obj.freed, obj.owners)
                        };
                        if freed || owners == 0 {
                            return Err(self.defect(DefectKind::OwnershipViolation, None, None));
                        }
                        let obj = &mut self.shared.heap[id];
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
            InstOp::Move { value } => {
                let v = self.value(*value)?;
                if !self.static_mode {
                    self.ensure_live_value(&v)?;
                }
                Some(v)
            }
            InstOp::CopyValue { value } => {
                self.counts.value_copies += 1;
                let v = self.value(*value)?;
                Some(self.copy_value(&v)?)
            }
            InstOp::RegionReset { region } => {
                self.counts.region_resets += 1;
                self.region_reset(*region)?;
                None
            }
            InstOp::DirectCall { callee, args } => {
                self.counts.direct_calls += 1;
                self.call_direct(block, inst_index, inst.result, callee, args)?
            }
            InstOp::ReprConvert { value, .. } => {
                self.counts.conversions += 1;
                Some(self.value(*value)?)
            }
            InstOp::Observe(event) => {
                self.counts.observations += 1;
                if self.shared.trace_enabled {
                    self.shared.trace.push(TraceEvent::Observation {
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
    ) -> Result<BlockId, ExecOutcome> {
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
                if self.shared.trace_enabled {
                    self.shared.trace.push(TraceEvent::Defect {
                        kind: defect.kind,
                        order: defect.order,
                    });
                }
                Err(ExecOutcome::Defect {
                    kind: defect.kind,
                    order: Some(defect.order),
                    message,
                })
            }
            Fail { error, order } => {
                let value = self.value(*error)?;
                if let Err(kind) = Self::check_export_live(self.shared, &value) {
                    return Err(self.defect(kind, None, None));
                }
                if self.shared.trace_enabled {
                    self.shared.trace.push(TraceEvent::Fail { order: *order });
                }
                Err(ExecOutcome::Failed {
                    error: value,
                    order: *order,
                })
            }
            Return { value } => {
                let value = self.value(*value)?;
                if let Err(kind) = Self::check_export_live(self.shared, &value) {
                    return Err(self.defect(kind, None, None));
                }
                Err(ExecOutcome::Returned(value))
            }
            Unreachable => Err(ExecOutcome::Unreachable),
        }
    }

    fn branch_args(&self, branch: &Branch) -> Result<Vec<RVal>, ExecOutcome> {
        let mut args = Vec::with_capacity(branch.args.len());
        for &v in &branch.args {
            args.push(self.value(v)?);
        }
        Ok(args)
    }

    fn value(&self, v: ValueId) -> Result<RVal, ExecOutcome> {
        self.get(v)
            .ok_or_else(|| self.invalid(&format!("value {v:?} is not bound")))
    }

    fn int(&self, v: ValueId) -> Result<i32, ExecOutcome> {
        match self.value(v)? {
            RVal::Int(v) => Ok(v),
            _ => Err(self.invalid("expected Int value")),
        }
    }

    fn bool(&self, v: ValueId) -> Result<bool, ExecOutcome> {
        match self.value(v)? {
            RVal::Bool(v) => Ok(v),
            _ => Err(self.invalid("expected Bool value")),
        }
    }

    fn array_id(&self, v: ValueId) -> Result<usize, ExecOutcome> {
        match self.value(v)? {
            RVal::Array(id) => Ok(id),
            _ => Err(self.invalid("expected Array value")),
        }
    }

    fn defect_message(&self, message: &DefectMessage) -> Result<Option<String>, ExecOutcome> {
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

    fn int_binary(&self, op: BinaryOp, l: RVal, r: RVal) -> Result<RVal, ExecOutcome> {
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

    fn invalid(&self, message: &str) -> ExecOutcome {
        ExecOutcome::InvalidProgram(message.to_owned())
    }

    fn defect(
        &mut self,
        kind: DefectKind,
        order: Option<OrderToken>,
        message: Option<String>,
    ) -> ExecOutcome {
        self.counts.defects_raised += 1;
        ExecOutcome::Defect {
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
