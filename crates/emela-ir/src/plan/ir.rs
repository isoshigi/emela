//! The Plan IR vocabulary: decisions, constraints, guards, fallbacks, releases and call
//! conventions on top of the fact-preserving SSA fragment.
//!
//! A [`PlanFunction`] keeps the source [`Function`] it was planned from and records, for every
//! value, the selected strategy, shape layout, ownership and region facts, aggregate usage,
//! release plan and the keep / kill / derive transition of every fact that changed. The plan is
//! an explicit layer: it does not alter the source function and is not connected to the existing
//! compiler pipeline.

use std::fmt;

use rustc_hash::FxHashMap;
use smol_str::SmolStr;

use crate::facts::{
    ArrayElementLayout, Fact, FactKind, Facts, IntRange, Ownership, Repr, Row, Scalar, SizeFact,
    Type,
};
use crate::ir::{
    BlockId, ConversionKind, Event, EventKind, Function, InstOp, OrderToken, RegionId, RegionKind,
    Terminator, ValueId,
};

/// Identifier of a decision record in a function's decision log.
pub type DecisionId = u32;
/// Identifier of a planned guard.
pub type GuardId = u32;
/// Identifier of a planned release point.
pub type ReleasePointId = u32;
/// Identifier of a direct call site.
pub type CallSiteId = u32;

/// A constraint value that distinguishes a proved boolean from an unknown one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ConstraintState {
    /// The constraint was established as `true` or `false`.
    Known(bool),
    /// The fact needed to answer the constraint is absent or was declared unknown.
    Unknown,
}

impl ConstraintState {
    pub fn known(value: bool) -> Self {
        ConstraintState::Known(value)
    }

    pub fn is_unknown(self) -> bool {
        matches!(self, ConstraintState::Unknown)
    }

    pub fn is_true(self) -> bool {
        matches!(self, ConstraintState::Known(true))
    }

    pub fn is_false(self) -> bool {
        matches!(self, ConstraintState::Known(false))
    }
}

/// Release obligations attached to a type, an array element or a value.
///
/// The default is pure data with no release obligation. A finalizer or `with` release obligation
/// makes the value ineligible for region, borrowed, unique or no-RC strategies; a host boundary
/// or untracked representation makes it ineligible for every non-RC decision. `unknown` marks an
/// obligation that was not established and must not be treated as absent.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Obligations {
    pub finalizer: bool,
    pub with_release: bool,
    pub host_boundary: bool,
    pub untracked: bool,
    pub unknown: bool,
}

impl Obligations {
    pub const fn pure_data() -> Self {
        Obligations {
            finalizer: false,
            with_release: false,
            host_boundary: false,
            untracked: false,
            unknown: false,
        }
    }

    pub const fn with_finalizer(self) -> Self {
        Obligations {
            finalizer: true,
            ..self
        }
    }

    pub const fn with_with_release(self) -> Self {
        Obligations {
            with_release: true,
            ..self
        }
    }

    pub const fn with_host_boundary(self) -> Self {
        Obligations {
            host_boundary: true,
            ..self
        }
    }

    pub const fn with_untracked(self) -> Self {
        Obligations {
            untracked: true,
            ..self
        }
    }

    pub const fn with_unknown(self) -> Self {
        Obligations {
            unknown: true,
            ..self
        }
    }

    pub fn merge(self, other: Obligations) -> Self {
        Obligations {
            finalizer: self.finalizer || other.finalizer,
            with_release: self.with_release || other.with_release,
            host_boundary: self.host_boundary || other.host_boundary,
            untracked: self.untracked || other.untracked,
            unknown: self.unknown || other.unknown,
        }
    }

    pub fn is_pure_data(self) -> bool {
        !self.finalizer
            && !self.with_release
            && !self.host_boundary
            && !self.untracked
            && !self.unknown
    }

    pub fn requires_rc(self) -> bool {
        self.finalizer || self.with_release
    }

    pub fn has_boundary(self) -> bool {
        self.host_boundary || self.untracked || self.unknown
    }
}

/// Whether a value is proved not to escape the current function or call boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum EscapeState {
    /// Every use stays inside the function and every effect on the value is local.
    NonEscaping,
    /// The value may be returned, stored, shared across a call boundary or otherwise outlive
    /// its defining scope.
    Escaping,
    /// The available facts do not decide whether the value escapes.
    Unknown,
}

impl fmt::Display for EscapeState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            EscapeState::NonEscaping => "non-escaping",
            EscapeState::Escaping => "escaping",
            EscapeState::Unknown => "unknown",
        })
    }
}

/// Planning metadata supplied with a source function.
///
/// The metadata is the input-side authority for obligations and escape facts that the
/// fact-preserving IR fragment cannot express in its type system (finalizers, `with` releases,
/// host boundaries, untracked representations). The planner never invents these facts: a
/// missing entry means the default pure-data classification for the fragment's types, and an
/// explicit `Unknown` entry forces a fallback.
///
/// Function constraint metadata is joined monotonically with the facts derived from the source
/// body and the interprocedural call graph. A metadata value can only add known unsafety or
/// uncertainty; in particular `Some(Known(false))` does not suppress a `Fail` terminator, an
/// `Observe(Suspend)` event or a callee summary that establishes the same constraint. The
/// effective state is the join of local, call-graph and metadata contributions under
/// `Known(false) < Unknown < Known(true)`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FunctionMetadata {
    /// Obligations attached to individual values.
    pub value_obligations: FxHashMap<ValueId, Obligations>,
    /// Obligations attached to a type; the planner recursively merges them into every value
    /// whose type contains a matching type.
    pub type_obligations: Vec<(Type, Obligations)>,
    /// Escape metadata for individual values. It is joined with the source-derived escape
    /// state: `Escaping` marks a value escaping, `Unknown` adds uncertainty, and `NonEscaping`
    /// cannot hide a source-derived escape.
    pub value_escape: FxHashMap<ValueId, EscapeState>,
    /// Metadata contribution to whether the function may fail. It is joined monotonically with
    /// local `Fail` terminators and outgoing call summaries; `Some(Known(false))` is neutral and
    /// cannot suppress a body or callee failure, while `Some(Unknown)` adds uncertainty.
    pub may_fail: Option<ConstraintState>,
    /// Metadata contribution to whether the function may suspend. It is joined monotonically
    /// with local `Observe(Suspend)` events and outgoing call summaries; `Some(Known(false))` is
    /// neutral and cannot suppress a body or callee suspension.
    pub may_suspend: Option<ConstraintState>,
}

impl FunctionMetadata {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_value_obligations(mut self, value: ValueId, obligations: Obligations) -> Self {
        self.value_obligations.insert(value, obligations);
        self
    }

    pub fn with_type_obligations(mut self, ty: Type, obligations: Obligations) -> Self {
        self.type_obligations.push((ty, obligations));
        self
    }

    pub fn with_escape(mut self, value: ValueId, escape: EscapeState) -> Self {
        self.value_escape.insert(value, escape);
        self
    }

    pub fn with_may_fail(mut self, state: ConstraintState) -> Self {
        self.may_fail = Some(state);
        self
    }

    pub fn with_may_suspend(mut self, state: ConstraintState) -> Self {
        self.may_suspend = Some(state);
        self
    }

    pub fn mark_value_obligations(&mut self, value: ValueId, obligations: Obligations) {
        self.value_obligations.insert(value, obligations);
    }

    pub fn mark_escape(&mut self, value: ValueId, escape: EscapeState) {
        self.value_escape.insert(value, escape);
    }
}

/// One source function and its planning metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionInput {
    pub function: Function,
    pub metadata: FunctionMetadata,
}

impl FunctionInput {
    pub fn new(function: Function) -> Self {
        FunctionInput {
            function,
            metadata: FunctionMetadata::new(),
        }
    }

    pub fn with_metadata(function: Function, metadata: FunctionMetadata) -> Self {
        FunctionInput { function, metadata }
    }
}

/// A direct monomorphic call between two functions in the planning input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallSiteInput {
    pub caller: usize,
    pub callee: usize,
    /// Optional source block where the call occurs; informational for reports and checks.
    pub block: Option<BlockId>,
    /// Caller values passed as arguments, in callee parameter order.
    pub args: Vec<ValueId>,
    /// Optional caller value receiving the result. A call with `None` is accepted only when
    /// the callee's result convention is `Value` or `Unique`. When the callee result needs a
    /// caller slot to represent ownership or release semantics (`ReferenceCounted`,
    /// finalizer/`with` obligations, `Deopt` preservation and other non-`Value`/`Unique`
    /// conventions), the input contract requires `Some(value)`; otherwise
    /// [`super::plan_module`] returns a structured [`PlanError`] naming the callee and
    /// `super::verify_plan` rejects the result-less call.
    pub result: Option<ValueId>,
    /// Call-site contribution to whether the call may fail. It is joined monotonically with the
    /// callee's effective summary; `None` uses the callee summary alone, and `Some(Known(false))`
    /// cannot suppress a callee that may fail.
    pub may_fail: Option<ConstraintState>,
    /// Call-site contribution to whether the call may suspend. It is joined monotonically with
    /// the callee's effective summary; `None` uses the callee summary alone, and
    /// `Some(Known(false))` cannot suppress a callee that may suspend.
    pub may_suspend: Option<ConstraintState>,
    /// Per-argument escape contributions. A shorter list or `None` entry derives from the callee
    /// parameter's final escape state. A `Some` entry is monotone under
    /// `NonEscaping < Unknown < Escaping`: it may equal or add escape/uncertainty, but a lower
    /// value that weakens a proved callee escape (for example `NonEscaping` on an escaping
    /// parameter) is rejected by planning and verification.
    pub escapes_args: Vec<Option<EscapeState>>,
}

impl CallSiteInput {
    pub fn direct(caller: usize, callee: usize, args: Vec<ValueId>) -> Self {
        CallSiteInput {
            caller,
            callee,
            block: None,
            args,
            result: None,
            may_fail: None,
            may_suspend: None,
            escapes_args: Vec::new(),
        }
    }

    pub fn with_block(mut self, block: BlockId) -> Self {
        self.block = Some(block);
        self
    }

    pub fn with_result(mut self, result: ValueId) -> Self {
        self.result = Some(result);
        self
    }

    pub fn with_may_fail(mut self, state: ConstraintState) -> Self {
        self.may_fail = Some(state);
        self
    }

    pub fn with_may_suspend(mut self, state: ConstraintState) -> Self {
        self.may_suspend = Some(state);
        self
    }

    pub fn with_arg_escape(mut self, index: usize, escape: EscapeState) -> Self {
        if self.escapes_args.len() <= index {
            self.escapes_args.resize(index + 1, None);
        }
        self.escapes_args[index] = Some(escape);
        self
    }
}

/// The input to [`crate::plan::plan_module`]: source functions and direct call sites.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanInput {
    pub functions: Vec<FunctionInput>,
    pub calls: Vec<CallSiteInput>,
}

impl PlanInput {
    pub fn new() -> Self {
        PlanInput {
            functions: Vec::new(),
            calls: Vec::new(),
        }
    }

    pub fn add_function(&mut self, function: Function) -> usize {
        let index = self.functions.len();
        self.functions.push(FunctionInput::new(function));
        index
    }

    pub fn add_function_with_metadata(
        &mut self,
        function: Function,
        metadata: FunctionMetadata,
    ) -> usize {
        let index = self.functions.len();
        self.functions
            .push(FunctionInput::with_metadata(function, metadata));
        index
    }

    pub fn add_call(&mut self, call: CallSiteInput) -> usize {
        let index = self.calls.len();
        self.calls.push(call);
        index
    }
}

impl Default for PlanInput {
    fn default() -> Self {
        PlanInput::new()
    }
}

/// A named code for why a decision fell back to reference counting or deoptimized.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FallbackCode {
    UnknownConstraint,
    FinalizerObligation,
    WithReleaseObligation,
    HostBoundary,
    UntrackedRepresentation,
    EscapeUnknown,
    Escaping,
    MaySuspend,
    MayFail,
    HostInteraction,
    OwnershipUnknown,
    NotUnique,
    SharedAliasing,
    ProofUnavailable,
    RegionLifetime,
    GuardNotProven,
    CallConvention,
    ReleaseRequired,
    ShapeNotInline,
    PreserveOriginal,
}

impl FallbackCode {
    pub fn name(self) -> &'static str {
        match self {
            FallbackCode::UnknownConstraint => "unknown-constraint",
            FallbackCode::FinalizerObligation => "finalizer-obligation",
            FallbackCode::WithReleaseObligation => "with-release-obligation",
            FallbackCode::HostBoundary => "host-boundary",
            FallbackCode::UntrackedRepresentation => "untracked-representation",
            FallbackCode::EscapeUnknown => "escape-unknown",
            FallbackCode::Escaping => "escaping",
            FallbackCode::MaySuspend => "may-suspend",
            FallbackCode::MayFail => "may-fail",
            FallbackCode::HostInteraction => "host-interaction",
            FallbackCode::OwnershipUnknown => "ownership-unknown",
            FallbackCode::NotUnique => "not-unique",
            FallbackCode::SharedAliasing => "shared-aliasing",
            FallbackCode::ProofUnavailable => "proof-unavailable",
            FallbackCode::RegionLifetime => "region-lifetime",
            FallbackCode::GuardNotProven => "guard-not-proven",
            FallbackCode::CallConvention => "call-convention",
            FallbackCode::ReleaseRequired => "release-required",
            FallbackCode::ShapeNotInline => "shape-not-inline",
            FallbackCode::PreserveOriginal => "preserve-original",
        }
    }
}

/// A fallback reason with a stable code and a non-empty explanation.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FallbackReason {
    pub code: FallbackCode,
    pub detail: SmolStr,
}

impl FallbackReason {
    pub fn new(code: FallbackCode, detail: impl Into<SmolStr>) -> Self {
        FallbackReason {
            code,
            detail: detail.into(),
        }
    }

    pub fn simple(code: FallbackCode) -> Self {
        FallbackReason {
            code,
            detail: SmolStr::from(code.name()),
        }
    }
}

impl fmt::Display for FallbackReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.detail.is_empty() {
            f.write_str(self.code.name())
        } else {
            write!(f, "{}: {}", self.code.name(), self.detail)
        }
    }
}

/// What a planned decision does when its proof or runtime guard does not hold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FallbackPlan {
    /// A runtime guard selects the planned fast decision on the true path; the false path goes
    /// to `fail_block` and uses `fallback`.
    Guarded {
        guard: ValueId,
        fail_block: BlockId,
        fallback: Box<FallbackPlan>,
        detail: SmolStr,
    },
    /// Use reference counting at this site, with explicit release points kept in source order.
    ReferenceCounted {
        reason: FallbackReason,
        release_sites: Vec<ReleasePointId>,
    },
    /// Keep the original fact-preserving IR at this site; the reason names the failed
    /// constraint.
    Deopt { reason: FallbackReason },
}

impl FallbackPlan {
    pub fn rc(reason: FallbackReason, release_sites: Vec<ReleasePointId>) -> Self {
        FallbackPlan::ReferenceCounted {
            reason,
            release_sites,
        }
    }

    pub fn deopt(reason: FallbackReason) -> Self {
        FallbackPlan::Deopt { reason }
    }

    pub fn guarded(
        guard: ValueId,
        fail_block: BlockId,
        fallback: FallbackPlan,
        detail: impl Into<SmolStr>,
    ) -> Self {
        FallbackPlan::Guarded {
            guard,
            fail_block,
            fallback: Box::new(fallback),
            detail: detail.into(),
        }
    }

    /// The reason this fallback triggers, if it has one directly.
    pub fn reason(&self) -> Option<&FallbackReason> {
        match self {
            FallbackPlan::Guarded { fallback, .. } => fallback.reason(),
            FallbackPlan::ReferenceCounted { reason, .. } | FallbackPlan::Deopt { reason } => {
                Some(reason)
            }
        }
    }
}

/// A selected memory strategy.
///
/// `ReferenceCounted` is one selectable strategy, used only for values that require release
/// semantics or for explicit fallbacks; it is not the default for every value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum MemoryStrategy {
    /// A scalar or non-escaping value held in the function activation.
    Stack,
    /// A record or aggregate held inline in its parent and fields.
    Inline,
    /// A non-owning read-only view.
    Borrowed,
    /// A uniquely owned token transferred or used in place.
    Unique,
    /// Storage belonging to a named region with an explicit scope.
    Region(RegionId),
    /// Statically planned pure-data ownership managed with explicit moves and copies instead of
    /// runtime reference counts, drops or owner-count probes.
    StaticOwned,
    /// Reference-counted shared ownership.
    ReferenceCounted,
}

impl MemoryStrategy {
    pub fn name(self) -> &'static str {
        match self {
            MemoryStrategy::Stack => "stack",
            MemoryStrategy::Inline => "inline",
            MemoryStrategy::Borrowed => "borrowed",
            MemoryStrategy::Unique => "unique",
            MemoryStrategy::Region(_) => "region",
            MemoryStrategy::StaticOwned => "static-owned",
            MemoryStrategy::ReferenceCounted => "reference-counted",
        }
    }

    /// Deterministic tie-break order for equal-cost strategies.
    pub fn rank(self) -> u8 {
        match self {
            MemoryStrategy::Stack => 0,
            MemoryStrategy::Inline => 1,
            MemoryStrategy::Borrowed => 2,
            MemoryStrategy::Unique => 3,
            MemoryStrategy::Region(_) => 4,
            MemoryStrategy::StaticOwned => 5,
            MemoryStrategy::ReferenceCounted => 6,
        }
    }
}

impl fmt::Display for MemoryStrategy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MemoryStrategy::Region(region) => write!(f, "region({})", u32::from(region.into_raw())),
            other => f.write_str(other.name()),
        }
    }
}

/// The planning decision for one value's memory strategy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrategyPlan {
    /// A strategy was proved safe and selected by the cost model.
    Selected {
        strategy: MemoryStrategy,
        cost: u32,
        rule: SmolStr,
    },
    /// Reference counting is kept as an explicit fallback.
    RcFallback { reason: FallbackReason, cost: u32 },
    /// The value is left to the original fact-preserving IR.
    Deopt { reason: FallbackReason },
}

impl StrategyPlan {
    pub fn memory_strategy(&self) -> Option<MemoryStrategy> {
        match self {
            StrategyPlan::Selected { strategy, .. } => Some(*strategy),
            StrategyPlan::RcFallback { .. } => Some(MemoryStrategy::ReferenceCounted),
            StrategyPlan::Deopt { .. } => None,
        }
    }

    pub fn cost(&self) -> Option<u32> {
        match self {
            StrategyPlan::Selected { cost, .. } | StrategyPlan::RcFallback { cost, .. } => {
                Some(*cost)
            }
            StrategyPlan::Deopt { .. } => None,
        }
    }

    pub fn is_deopt(&self) -> bool {
        matches!(self, StrategyPlan::Deopt { .. })
    }
}

/// The release class chosen for a shape or value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ShapeRelease {
    /// No release operation is needed (pure data, borrowed view or inline scalar leaves).
    NoDrop,
    /// Storage is reclaimed in bulk by resetting the named region at its scope exit.
    RegionBulk,
    /// Unique owning storage is released at an explicit ownership end point.
    UniqueRelease,
    /// Reference-counted or release-obligated storage keeps explicit release points.
    ReferenceCounted,
    /// An inline aggregate contains a nested storage value that needs a shape-aware release.
    ContainsRelease,
    /// The original release behavior is preserved by deopt.
    Deopt,
}

impl ShapeRelease {
    pub fn requires_release(self) -> bool {
        !matches!(self, ShapeRelease::NoDrop)
    }
}

/// A shape-specialised layout and release plan for a type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ShapePlan {
    Scalar {
        repr: Repr,
        release: ShapeRelease,
    },
    String {
        repr: Repr,
        release: ShapeRelease,
    },
    Opaque {
        repr: Repr,
        release: ShapeRelease,
    },
    Record {
        repr: Repr,
        fields: Vec<ShapePlan>,
        release: ShapeRelease,
    },
    Sum {
        repr: Repr,
        variants: Vec<Vec<ShapePlan>>,
        release: ShapeRelease,
    },
    Array {
        repr: Repr,
        element: Box<ShapePlan>,
        layout: ArrayElementLayout,
        release: ShapeRelease,
    },
}

impl ShapePlan {
    pub fn repr(&self) -> Repr {
        match self {
            ShapePlan::Scalar { repr, .. }
            | ShapePlan::String { repr, .. }
            | ShapePlan::Opaque { repr, .. }
            | ShapePlan::Record { repr, .. }
            | ShapePlan::Sum { repr, .. }
            | ShapePlan::Array { repr, .. } => *repr,
        }
    }

    pub fn release(&self) -> ShapeRelease {
        match self {
            ShapePlan::Scalar { release, .. }
            | ShapePlan::String { release, .. }
            | ShapePlan::Opaque { release, .. }
            | ShapePlan::Record { release, .. }
            | ShapePlan::Sum { release, .. }
            | ShapePlan::Array { release, .. } => *release,
        }
    }

    pub fn array_layout(&self) -> Option<ArrayElementLayout> {
        match self {
            ShapePlan::Array { layout, .. } => Some(layout.clone()),
            _ => None,
        }
    }

    pub fn leaf_count(&self) -> u32 {
        match self {
            ShapePlan::Scalar { .. } | ShapePlan::String { .. } | ShapePlan::Opaque { .. } => 1,
            ShapePlan::Record { fields, .. } => {
                fields.iter().map(ShapePlan::leaf_count).sum::<u32>().max(1)
            }
            ShapePlan::Sum { variants, .. } => variants
                .iter()
                .map(|fields| fields.iter().map(ShapePlan::leaf_count).sum::<u32>().max(1))
                .max()
                .unwrap_or(1),
            ShapePlan::Array { element, .. } => element.leaf_count().saturating_add(1),
        }
    }

    pub fn is_inline(&self) -> bool {
        matches!(
            self.repr(),
            Repr::Scalar(_) | Repr::InlineAggregate | Repr::Region
        )
    }
}

/// The planned usage of an aggregate: destructuring and in-place reuse are mutually exclusive.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AggregateUsage {
    /// Keep the aggregate as a value.
    KeepValue,
    /// Decompose a non-escaping pure-data aggregate into fields/leaves.
    Destructure { reason: SmolStr },
    /// Reuse the unique aggregate storage for its next value.
    ReuseInPlace { reason: SmolStr },
    /// Keep the original aggregate operations.
    Deopt { reason: FallbackReason },
}

/// Planned aggregate usage decision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AggregatePlan {
    pub usage: AggregateUsage,
    pub proof: SmolStr,
    pub cost: u32,
    pub fallback: FallbackPlan,
}

/// A release point in the source function that the plan either preserves or elides.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReleaseKind {
    /// A source `Drop` of one value.
    Drop { value: ValueId },
    /// A source `Observe(WithRelease)` event.
    WithRelease {
        order: OrderToken,
        detail: Option<SmolStr>,
    },
}

/// Why a release point exists.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ReleaseObligation {
    /// Pure-data storage release (a unique free or an elided pure-data drop).
    PureStorage,
    /// Unique owning storage released at its ownership end.
    UniqueStorage,
    /// Reference-counted ownership kept by fallback.
    ReferenceCounted,
    /// A finalizer-bearing value whose release point is observable.
    Finalizer,
    /// A `with` release point whose order is observable.
    WithRelease,
    /// Original release kept by deopt.
    Deopt,
    /// Storage reclaimed by a region reset rather than a per-value release.
    RegionBulk,
}

impl ReleaseObligation {
    pub fn must_preserve(self) -> bool {
        matches!(
            self,
            ReleaseObligation::Finalizer
                | ReleaseObligation::WithRelease
                | ReleaseObligation::ReferenceCounted
                | ReleaseObligation::Deopt
                | ReleaseObligation::UniqueStorage
        )
    }
}

/// One explicit release point in a planned function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReleasePoint {
    pub id: ReleasePointId,
    pub kind: ReleaseKind,
    pub block: BlockId,
    pub inst_index: usize,
    pub obligation: ReleaseObligation,
    pub preserved: bool,
    pub reason: SmolStr,
}

/// Planned release behavior for one value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReleasePlan {
    NoReleaseNeeded {
        reason: SmolStr,
    },
    RegionReclaimed {
        region: RegionId,
        reason: SmolStr,
    },
    Explicit {
        sites: Vec<ReleasePointId>,
        reason: SmolStr,
    },
    Deopt {
        reason: FallbackReason,
    },
}

/// The keep / kill / derive action on one fact.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlanFactAction {
    Keep,
    Kill {
        reason: SmolStr,
    },
    Derive {
        fact: Fact,
        proof: SmolStr,
        sources: Vec<ValueId>,
    },
}

/// One fact transition recorded for a value decision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanFactTransition {
    pub kind: FactKind,
    pub action: PlanFactAction,
}

/// Constraints discovered for one value from its type, facts, uses and metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValueConstraints {
    pub obligations: Obligations,
    pub escape: EscapeState,
    pub may_fail: ConstraintState,
    pub may_suspend: ConstraintState,
    pub host_interaction: bool,
    pub reads: u32,
    pub field_reads: u32,
    pub mutations: u32,
    pub drops: u32,
    pub shares: u32,
    pub stores: u32,
    pub returns: u32,
    pub calls: u32,
    pub call_mutates: bool,
    pub call_escaping: bool,
    pub call_escape_unknown: bool,
    /// Every call using this value has known-false fail and suspend constraints, known-false
    /// escape, no host interaction and a read-only callee parameter.
    pub call_can_borrow: bool,
    pub read_only: bool,
    pub fresh_allocation: bool,
    /// The input value carries a static `Unique` ownership fact.
    pub static_unique: bool,
    /// The source analysis proves a single owning token and no `Share` use on the value or its
    /// aliases: a static `Unique` fact free of sharing, a join/loop block parameter whose
    /// incoming arguments are all proven unique and shared-free, or an alias/conversion of such a
    /// value. Unknown or shared values stay `false`.
    pub proven_unique: bool,
    /// The value participates in a runtime ownership-count observation (`OwnershipUnique` or an
    /// alias flow from such a use). Removing a `Share` to a non-owning alias or reclaiming the
    /// value in a region is only safe when this is false.
    pub ownership_observable: bool,
    /// A `Share` use of the value has a result that cannot become a non-owning Borrowed alias
    /// (for example the shared result is dropped, escaped, stored, observed or passes through an
    /// unsafe function), so the planner must keep an explicit reference-counted `Share`. Region
    /// reclamation is only selected when this is false.
    pub share_rc_required: bool,
    pub stored_into_container: bool,
    pub returned: bool,
    /// Sound integer range established by a value fact or the range analysis. `None` is unknown.
    pub range: Option<IntRange>,
    /// Size facts established by the array size facts or the size analysis.
    pub sizes: Vec<SizeFact>,
}

impl ValueConstraints {
    pub fn pure_data(&self) -> bool {
        self.obligations.is_pure_data()
    }

    /// A single owning token that is also free of `Share` aliases.
    pub fn shared_free(&self) -> bool {
        self.proven_unique && self.shares == 0
    }

    pub fn call_safe(&self) -> bool {
        self.may_fail.is_false()
            && self.may_suspend.is_false()
            && !self.host_interaction
            && !self.obligations.has_boundary()
    }
}

/// A named region in a plan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanRegion {
    pub id: RegionId,
    pub name: SmolStr,
    pub kind: RegionKind,
    pub scope_block: Option<BlockId>,
    pub parent: Option<RegionId>,
    pub created_by_plan: bool,
}

/// A planning question that is answered by a guard with an explicit fallback path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GuardPurpose {
    Bounds,
    Ownership,
    Other,
}

impl GuardPurpose {
    pub fn name(self) -> &'static str {
        match self {
            GuardPurpose::Bounds => "bounds",
            GuardPurpose::Ownership => "ownership",
            GuardPurpose::Other => "other",
        }
    }
}

/// A source guard recorded with the fallback taken on its false branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanGuard {
    pub id: GuardId,
    pub block: BlockId,
    pub cond: ValueId,
    pub pass: BlockId,
    pub fail: BlockId,
    pub purpose: GuardPurpose,
    pub fallback: Option<FallbackPlan>,
    pub reason: SmolStr,
    /// Whether the guard stays a runtime branch or is statically resolved by an ownership plan.
    pub resolution: GuardResolution,
}

/// How a source guard terminator is materialised.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GuardResolution {
    /// Keep the explicit runtime guard with its pass and fail branches.
    Runtime,
    /// The ownership proof makes the condition always true; materialise an unconditional branch
    /// to the recorded pass branch.
    AlwaysPass,
    /// The ownership proof makes the condition always false; materialise an unconditional branch
    /// to the recorded fail branch.
    AlwaysFail,
}

/// Decisions of the static pure-data ownership plan for one function.
///
/// The plan names explicit entry copies of externally shared parameters, how each source
/// `Share` is resolved (ownership move or explicit deep copy), how each ownership-count probe is
/// resolved (which copy-on-write arm is statically taken), which container operands and extractions
/// receive explicit copies, and which array values carry proved static unique ownership.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct StaticOwnershipPlan {
    /// Array parameters copied once at entry before any body operation, in parameter order.
    pub entry_copies: Vec<ValueId>,
    /// Resolution of every source `Share`, in block/instruction order.
    pub share_decisions: Vec<StaticShareDecision>,
    /// Resolution of every ownership-count probe, in block/instruction order.
    pub probe_decisions: Vec<StaticProbeDecision>,
    /// Explicit copies of heap-bearing container operands, in block/instruction/slot order.
    pub operand_copies: Vec<StaticOperandCopy>,
    /// Explicit copies of heap-bearing extraction results, in block/instruction order.
    pub extraction_copies: Vec<StaticExtractionCopy>,
    /// Array values with proved static unique ownership, sorted by value index.
    pub statically_owned: Vec<ValueId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StaticShareMode {
    /// Identity ownership transfer: the source token is dead after the Share.
    Move,
    /// Explicit deep copy: the source value remains available and the result is independent.
    Copy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticShareDecision {
    pub block: BlockId,
    pub inst_index: usize,
    pub result: Option<ValueId>,
    pub value: ValueId,
    pub mode: StaticShareMode,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StaticProbeResolution {
    /// The array is statically unique at the probe; take the unique-store arm.
    AlwaysPass,
    /// The array is not statically unique at the probe; take the copying arm.
    AlwaysFail,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticProbeDecision {
    pub block: BlockId,
    pub inst_index: usize,
    pub probe: ValueId,
    pub value: ValueId,
    pub resolution: StaticProbeResolution,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StaticCopySlot {
    ConstructionField(usize),
    ArraySetValue,
    ArraySetCopyValue,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticOperandCopy {
    pub block: BlockId,
    pub inst_index: usize,
    pub slot: StaticCopySlot,
    pub value: ValueId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticExtractionCopy {
    pub block: BlockId,
    pub inst_index: usize,
    pub result: ValueId,
}

/// One planned operation in a block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlanOp {
    /// Execute a source instruction unchanged in its operation semantics.
    Source {
        source_index: usize,
        result: Option<ValueId>,
        op: InstOp,
    },
    /// A non-reference-counting alias of an existing value; no RC duplicate is emitted.
    Alias {
        source_index: usize,
        result: Option<ValueId>,
        value: ValueId,
    },
    /// A reference-counting duplicate kept for a reference-counted fallback.
    RcShare {
        source_index: usize,
        result: Option<ValueId>,
        value: ValueId,
    },
    /// An explicit release kept at its original position and order.
    Release {
        source_index: usize,
        release: ReleasePointId,
        value: ValueId,
    },
    /// An observation event preserved at its original position and order token.
    Observe { source_index: usize, event: Event },
    /// A drop removed because the pure-data strategy needs no per-value release.
    ElideDrop {
        source_index: usize,
        value: ValueId,
        reason: SmolStr,
    },
    /// Copies an externally shared array parameter once at function entry. The materialised
    /// copy carries the parameter's planned value and all body uses refer to the copy.
    StaticEntryCopy { param: ValueId },
    /// Resolves a source `Share` into an ownership-transferring identity move.
    StaticShareMove {
        source_index: usize,
        result: Option<ValueId>,
        value: ValueId,
    },
    /// Resolves a source `Share` into an explicit deep copy.
    StaticShareCopy {
        source_index: usize,
        result: Option<ValueId>,
        value: ValueId,
    },
    /// Removes a resolved ownership-count probe; no runtime owner-count check is emitted.
    ElideOwnershipProbe {
        source_index: usize,
        result: Option<ValueId>,
    },
    /// Materialises a source `ArraySetUnique` whose uniqueness guard was statically discharged,
    /// emitting the in-place store without a runtime ownership probe.
    StaticSetUnique {
        source_index: usize,
        result: Option<ValueId>,
        array: ValueId,
        index: ValueId,
        value: ValueId,
        bounds_guard: ValueId,
    },
    /// A bulk region reset at a loop header scope or a function exit block. Loop resets appear
    /// before the header's source operations; function-region resets appear after the exit
    /// block's source operations, before its terminating exit terminator.
    RegionReset {
        source_index: Option<usize>,
        region: RegionId,
    },
}

impl PlanOp {
    pub fn source_index(&self) -> Option<usize> {
        match self {
            PlanOp::Source { source_index, .. }
            | PlanOp::Alias { source_index, .. }
            | PlanOp::RcShare { source_index, .. }
            | PlanOp::Release { source_index, .. }
            | PlanOp::Observe { source_index, .. }
            | PlanOp::ElideDrop { source_index, .. }
            | PlanOp::StaticShareMove { source_index, .. }
            | PlanOp::StaticShareCopy { source_index, .. }
            | PlanOp::ElideOwnershipProbe { source_index, .. }
            | PlanOp::StaticSetUnique { source_index, .. } => Some(*source_index),
            PlanOp::RegionReset { source_index, .. } => *source_index,
            PlanOp::StaticEntryCopy { .. } => None,
        }
    }

    /// Whether this operation is a reference-counting duplicate.
    pub fn is_rc_dup(&self) -> bool {
        matches!(self, PlanOp::RcShare { .. })
    }

    /// Whether this operation is a drop-like release (RC or explicit drop).
    pub fn is_drop_like(&self) -> bool {
        matches!(self, PlanOp::Release { .. })
    }

    /// Whether this operation is an RC duplicate or a drop-like release.
    pub fn is_rc_or_drop(&self) -> bool {
        self.is_rc_dup() || self.is_drop_like()
    }
}

/// One block in a planned function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanBlock {
    pub block: BlockId,
    pub ops: Vec<PlanOp>,
    pub terminator: Option<Terminator>,
}

/// A calling convention for one parameter or result.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Convention {
    /// Scalar or inline aggregate passed by value without ownership operations.
    Value,
    /// Non-owning view borrowed for the duration of the call (parameters only).
    Borrowed,
    /// Unique ownership transferred into or out of the callee.
    Unique,
    /// Storage belonging to a region with a compatible lifetime.
    Region(RegionId),
    /// Reference-counted ownership with explicit release points.
    ReferenceCounted,
    /// Keep the original convention at this site.
    Deopt,
}

impl Convention {
    pub fn name(self) -> &'static str {
        match self {
            Convention::Value => "value",
            Convention::Borrowed => "borrowed",
            Convention::Unique => "unique",
            Convention::Region(_) => "region",
            Convention::ReferenceCounted => "reference-counted",
            Convention::Deopt => "deopt",
        }
    }

    pub fn rank(self) -> u8 {
        match self {
            Convention::Value => 0,
            Convention::Borrowed => 1,
            Convention::Region(_) => 2,
            Convention::Unique => 3,
            Convention::ReferenceCounted => 4,
            Convention::Deopt => 5,
        }
    }
}

impl fmt::Display for Convention {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Convention::Region(region) => write!(f, "region({})", u32::from(region.into_raw())),
            other => f.write_str(other.name()),
        }
    }
}

/// A planned convention with its proof rule, cost and fallback.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConventionDecision {
    pub convention: Convention,
    pub reason: SmolStr,
    pub rule: SmolStr,
    pub cost: u32,
    /// Required by the plan verifier; `None` is rejected.
    pub fallback: Option<FallbackPlan>,
}

/// How a direct monomorphic call specialises its callee conventions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallSpecialization {
    None,
    Borrowed {
        params: Vec<usize>,
        proof: SmolStr,
    },
    Unique {
        params: Vec<usize>,
        result_unique: bool,
        proof: SmolStr,
    },
    Region {
        params: Vec<usize>,
        proof: SmolStr,
    },
    RcFallback {
        reason: FallbackReason,
    },
    Deopt {
        reason: FallbackReason,
    },
}

/// Planned decision for one direct call site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanCallPlan {
    pub site: CallSiteId,
    pub caller: usize,
    pub callee: usize,
    pub block: Option<BlockId>,
    pub args: Vec<ValueId>,
    pub arg_conventions: Vec<ConventionDecision>,
    pub result: Option<ValueId>,
    pub result_convention: Option<ConventionDecision>,
    /// Effective derived constraints of this call: the union of the callee's final summary and
    /// the call-site override, if any.
    pub may_fail: ConstraintState,
    pub may_suspend: ConstraintState,
    pub host_interaction: bool,
    pub escapes: Vec<EscapeState>,
    /// Final callee summary at the time the call was planned.
    pub callee_may_fail: ConstraintState,
    pub callee_may_suspend: ConstraintState,
    pub callee_host_interaction: bool,
    pub callee_has_with_release: bool,
    /// Explicit call-site overrides kept as provenance for the plan verifier.
    pub may_fail_override: Option<ConstraintState>,
    pub may_suspend_override: Option<ConstraintState>,
    pub escape_overrides: Vec<Option<EscapeState>>,
    pub specialization: CallSpecialization,
    pub cost: u32,
    pub fallback: Option<FallbackPlan>,
    pub decisions: Vec<DecisionRecord>,
}

/// The subject of a decision log record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DecisionSubject {
    Value(ValueId),
    Param(usize),
    Result,
    Guard(GuardId),
    Region(RegionId),
    Release(ReleasePointId),
    Function,
    CallArg { call: CallSiteId, index: usize },
    CallResult { call: CallSiteId },
}

/// The kind of decision recorded in the log.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DecisionKind {
    ValuePlan,
    Shape,
    Aggregate,
    Release,
    Guard,
    Region,
    ParamConvention,
    ResultConvention,
    CallArgument,
    CallResult,
    FunctionConvention,
}

impl DecisionKind {
    pub fn name(self) -> &'static str {
        match self {
            DecisionKind::ValuePlan => "value-plan",
            DecisionKind::Shape => "shape",
            DecisionKind::Aggregate => "aggregate",
            DecisionKind::Release => "release",
            DecisionKind::Guard => "guard",
            DecisionKind::Region => "region",
            DecisionKind::ParamConvention => "param-convention",
            DecisionKind::ResultConvention => "result-convention",
            DecisionKind::CallArgument => "call-argument",
            DecisionKind::CallResult => "call-result",
            DecisionKind::FunctionConvention => "function-convention",
        }
    }
}

/// One provenance record in a decision log.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecisionRecord {
    pub id: DecisionId,
    pub subject: DecisionSubject,
    pub kind: DecisionKind,
    pub rule: SmolStr,
    pub outcome: SmolStr,
    pub detail: SmolStr,
    pub cost_units: Option<u32>,
    /// Required by the plan verifier; `None` is rejected.
    pub fallback: Option<FallbackPlan>,
    pub fact_transitions: Vec<PlanFactTransition>,
}

/// Planned facts, shape and strategy for one value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanValue {
    pub value: ValueId,
    pub ty: Type,
    pub input_facts: Facts,
    pub planned_facts: Facts,
    pub strategy: StrategyPlan,
    pub shape: ShapePlan,
    pub aggregate: AggregatePlan,
    pub release: ReleasePlan,
    pub constraints: ValueConstraints,
    pub guard: Option<GuardId>,
    pub decision: DecisionId,
    pub fact_transitions: Vec<PlanFactTransition>,
}

/// Whole-function constraints derived from the source body and metadata.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FunctionConstraints {
    /// Effective summary: the join of the local body, outgoing calls and explicit metadata
    /// overrides.
    pub may_fail: ConstraintState,
    pub may_suspend: ConstraintState,
    pub host_interaction: bool,
    pub has_with_release: bool,
    /// Local body facts (`Fail`, `Observe(Suspend)`, `Observe(HostCall)`,
    /// `Observe(WithRelease)`).
    pub local_may_fail: ConstraintState,
    pub local_may_suspend: ConstraintState,
    pub local_host_interaction: bool,
    pub local_has_with_release: bool,
    /// Join of all outgoing call summaries (callee summary joined with the call override).
    pub call_may_fail: ConstraintState,
    pub call_may_suspend: ConstraintState,
    pub call_host_interaction: bool,
    pub call_has_with_release: bool,
    /// Explicit metadata overrides recorded for verification.
    pub metadata_may_fail: Option<ConstraintState>,
    pub metadata_may_suspend: Option<ConstraintState>,
    /// Whether the metadata marks any value or type as having a `with` release obligation.
    pub metadata_has_with_release: bool,
}

/// Statistics for one planned function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct PlanStats {
    pub functions: u32,
    pub values: u32,
    pub decisions: u32,
    pub guards: u32,
    pub release_points: u32,
    pub preserved_release_points: u32,
    pub elided_drops: u32,
    pub rc_dup_ops: u32,
    pub rc_drop_ops: u32,
    pub alias_ops: u32,
    pub region_reset_ops: u32,
    pub stack_values: u32,
    pub inline_values: u32,
    pub borrowed_values: u32,
    pub unique_values: u32,
    pub region_values: u32,
    pub static_owned_values: u32,
    pub reference_counted_values: u32,
    pub deopt_values: u32,
    pub aggregate_destructures: u32,
    pub aggregate_reuses: u32,
    pub aggregate_deopts: u32,
    pub call_sites: u32,
    pub specialized_calls: u32,
    pub call_fallbacks: u32,
    pub rc_fallbacks: u32,
    pub deopts: u32,
}

impl PlanStats {
    pub fn merge(&mut self, other: PlanStats) {
        self.functions += other.functions;
        self.values += other.values;
        self.decisions += other.decisions;
        self.guards += other.guards;
        self.release_points += other.release_points;
        self.preserved_release_points += other.preserved_release_points;
        self.elided_drops += other.elided_drops;
        self.rc_dup_ops += other.rc_dup_ops;
        self.rc_drop_ops += other.rc_drop_ops;
        self.alias_ops += other.alias_ops;
        self.region_reset_ops += other.region_reset_ops;
        self.stack_values += other.stack_values;
        self.inline_values += other.inline_values;
        self.borrowed_values += other.borrowed_values;
        self.unique_values += other.unique_values;
        self.region_values += other.region_values;
        self.static_owned_values += other.static_owned_values;
        self.reference_counted_values += other.reference_counted_values;
        self.deopt_values += other.deopt_values;
        self.aggregate_destructures += other.aggregate_destructures;
        self.aggregate_reuses += other.aggregate_reuses;
        self.aggregate_deopts += other.aggregate_deopts;
        self.call_sites += other.call_sites;
        self.specialized_calls += other.specialized_calls;
        self.call_fallbacks += other.call_fallbacks;
        self.rc_fallbacks += other.rc_fallbacks;
        self.deopts += other.deopts;
    }

    pub fn summary(&self) -> String {
        format!(
            "functions={} values={} decisions={} guards={} regions_rc={} deopts={} stack={} inline={} borrowed={} unique={} region={} static_owned={} rc={} destructure={} reuse={} agg_deopt={} release_points={} preserved_release_points={} elided_drops={} rc_dups={} rc_drops={} aliases={} region_resets={} calls={} specialized_calls={} call_fallbacks={}",
            self.functions,
            self.values,
            self.decisions,
            self.guards,
            self.rc_fallbacks,
            self.deopts,
            self.stack_values,
            self.inline_values,
            self.borrowed_values,
            self.unique_values,
            self.region_values,
            self.static_owned_values,
            self.reference_counted_values,
            self.aggregate_destructures,
            self.aggregate_reuses,
            self.aggregate_deopts,
            self.release_points,
            self.preserved_release_points,
            self.elided_drops,
            self.rc_dup_ops,
            self.rc_drop_ops,
            self.alias_ops,
            self.region_reset_ops,
            self.call_sites,
            self.specialized_calls,
            self.call_fallbacks,
        )
    }
}

/// A planned function: source snapshot, per-value decisions, operations and provenance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanFunction {
    pub name: SmolStr,
    /// Planning metadata supplied with the source function, kept so the verifier can reconstruct
    /// the source-use and constraint analysis.
    pub function_metadata: FunctionMetadata,
    /// Planning snapshot of the source function. Planning-created regions are appended to its
    /// `regions` arena; existing values and instructions are unchanged.
    pub source: Function,
    pub values: Vec<PlanValue>,
    pub params: Vec<ConventionDecision>,
    pub result: ConventionDecision,
    pub regions: Vec<PlanRegion>,
    pub guards: Vec<PlanGuard>,
    pub release_points: Vec<ReleasePoint>,
    pub blocks: Vec<PlanBlock>,
    pub decision_log: Vec<DecisionRecord>,
    pub function_constraints: FunctionConstraints,
    /// Static pure-data ownership plan, when the function is a pure-data array-mutation kernel
    /// eligible for static ownership and explicit copies.
    pub static_ownership: Option<StaticOwnershipPlan>,
    pub stats: PlanStats,
}

impl PlanFunction {
    pub fn value(&self, value: ValueId) -> Option<&PlanValue> {
        self.values.iter().find(|planned| planned.value == value)
    }

    pub fn value_mut(&mut self, value: ValueId) -> Option<&mut PlanValue> {
        self.values
            .iter_mut()
            .find(|planned| planned.value == value)
    }

    pub fn decision(&self, id: DecisionId) -> Option<&DecisionRecord> {
        self.decision_log.iter().find(|record| record.id == id)
    }

    pub fn guards_of(&self, purpose: GuardPurpose) -> Vec<&PlanGuard> {
        self.guards
            .iter()
            .filter(|guard| guard.purpose == purpose)
            .collect()
    }

    pub fn release_point(&self, id: ReleasePointId) -> Option<&ReleasePoint> {
        self.release_points.iter().find(|point| point.id == id)
    }

    /// Total planned RC duplicate and drop-like operations in the function.
    pub fn rc_or_drop_ops(&self) -> u32 {
        self.blocks
            .iter()
            .flat_map(|block| block.ops.iter())
            .filter(|op| op.is_rc_or_drop())
            .count() as u32
    }

    /// Deterministic multi-line report of this function's decisions and release points.
    pub fn report(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!(
            "fn {}: values={} region={} fallbacks={} deopts={}",
            self.name,
            self.values.len(),
            self.regions.len(),
            self.stats.rc_fallbacks,
            self.stats.deopts,
        ));
        for value in &self.values {
            let strategy = match &value.strategy {
                StrategyPlan::Selected {
                    strategy,
                    cost,
                    rule,
                } => format!("{strategy} cost={cost} rule={rule}"),
                StrategyPlan::RcFallback { reason, cost } => {
                    format!("rc-fallback cost={cost} reason={reason}")
                }
                StrategyPlan::Deopt { reason } => format!("deopt reason={reason}"),
            };
            lines.push(format!(
                "  %{} {} [{:?}] release={:?} aggregate={} guard={:?}: {}",
                u32::from(value.value.into_raw()),
                value.ty,
                value.shape.release(),
                value.release,
                aggregate_name(&value.aggregate.usage),
                value.guard,
                strategy,
            ));
        }
        for point in &self.release_points {
            lines.push(format!(
                "  release#{} block={:?} inst={} kind={:?} obligation={:?} preserved={}",
                point.id,
                point.block,
                point.inst_index,
                point.kind,
                point.obligation,
                point.preserved
            ));
        }
        for record in &self.decision_log {
            lines.push(format!(
                "  decision#{} {} {}: {} fallback={}",
                record.id,
                record.kind.name(),
                decision_subject_name(&record.subject),
                record.outcome,
                match &record.fallback {
                    Some(fallback) => format!("{fallback:?}"),
                    None => "missing".to_owned(),
                }
            ));
        }
        lines.join("\n")
    }
}

/// Module-level plan output.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanModule {
    pub functions: Vec<PlanFunction>,
    pub calls: Vec<PlanCallPlan>,
    pub stats: PlanStats,
}

impl PlanModule {
    pub fn function(&self, name: &str) -> Option<&PlanFunction> {
        self.functions.iter().find(|f| f.name == name)
    }

    /// Deterministic multi-line report of functions, values, calls and statistics.
    pub fn report(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!("stats: {}", self.stats.summary()));
        for function in &self.functions {
            lines.push(format!(
                "fn {}: values={} region={} fallbacks={} deopts={}",
                function.name,
                function.values.len(),
                function.regions.len(),
                function.stats.rc_fallbacks,
                function.stats.deopts,
            ));
            for value in &function.values {
                let strategy = match &value.strategy {
                    StrategyPlan::Selected {
                        strategy,
                        cost,
                        rule,
                    } => format!("{strategy} cost={cost} rule={rule}"),
                    StrategyPlan::RcFallback { reason, cost } => {
                        format!("rc-fallback cost={cost} reason={reason}")
                    }
                    StrategyPlan::Deopt { reason } => format!("deopt reason={reason}"),
                };
                lines.push(format!(
                    "  %{} {} [{:?}] release={:?} aggregate={} guard={:?}: {}",
                    u32::from(value.value.into_raw()),
                    value.ty,
                    value.shape.release(),
                    value.release,
                    aggregate_name(&value.aggregate.usage),
                    value.guard,
                    strategy,
                ));
            }
            for point in &function.release_points {
                lines.push(format!(
                    "  release#{} block={:?} inst={} kind={:?} obligation={:?} preserved={}",
                    point.id,
                    point.block,
                    point.inst_index,
                    point.kind,
                    point.obligation,
                    point.preserved
                ));
            }
            for record in &function.decision_log {
                lines.push(format!(
                    "  decision#{} {} {}: {} fallback={}",
                    record.id,
                    record.kind.name(),
                    decision_subject_name(&record.subject),
                    record.outcome,
                    match &record.fallback {
                        Some(fallback) => format!("{fallback:?}"),
                        None => "missing".to_owned(),
                    }
                ));
            }
        }
        for call in &self.calls {
            lines.push(format!(
                "call#{} f{}->f{} block={:?} cost={} spec={:?} fallback={}",
                call.site,
                call.caller,
                call.callee,
                call.block,
                call.cost,
                call.specialization,
                match &call.fallback {
                    Some(fallback) => format!("{fallback:?}"),
                    None => "missing".to_owned(),
                }
            ));
        }
        lines.join("\n")
    }
}

fn aggregate_name(usage: &AggregateUsage) -> &'static str {
    match usage {
        AggregateUsage::KeepValue => "keep",
        AggregateUsage::Destructure { .. } => "destructure",
        AggregateUsage::ReuseInPlace { .. } => "reuse",
        AggregateUsage::Deopt { .. } => "deopt",
    }
}

fn decision_subject_name(subject: &DecisionSubject) -> String {
    match subject {
        DecisionSubject::Value(value) => format!("%{}", u32::from(value.into_raw())),
        DecisionSubject::Param(index) => format!("param{index}"),
        DecisionSubject::Result => "result".to_owned(),
        DecisionSubject::Guard(guard) => format!("guard#{guard}"),
        DecisionSubject::Region(region) => format!("region#{}", u32::from(region.into_raw())),
        DecisionSubject::Release(point) => format!("release#{point}"),
        DecisionSubject::Function => "function".to_owned(),
        DecisionSubject::CallArg { call, index } => format!("call#{call}.arg{index}"),
        DecisionSubject::CallResult { call } => format!("call#{call}.result"),
    }
}

/// The cost model used by the memory-strategy planner.
///
/// Lower values are cheaper. Ties are resolved by strategy rank, region kind and region id so
/// planning is deterministic. The costs are planning units, not target instruction counts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CostModel {
    pub stack_value: u32,
    pub inline_field: u32,
    pub borrow_value: u32,
    pub unique_value: u32,
    pub region_alloc: u32,
    pub region_loop_reset: u32,
    pub region_function_reset: u32,
    pub rc_value: u32,
    pub rc_dup: u32,
    pub rc_drop: u32,
    pub release_point: u32,
    pub guard_units: u32,
    pub aggregate_destructure: u32,
    pub aggregate_reuse: u32,
    pub call_value: u32,
    pub call_borrow: u32,
    pub call_unique: u32,
    pub call_region: u32,
    pub call_rc: u32,
    pub call_deopt: u32,
}

impl Default for CostModel {
    fn default() -> Self {
        CostModel {
            stack_value: 1,
            inline_field: 1,
            borrow_value: 1,
            unique_value: 3,
            region_alloc: 1,
            region_loop_reset: 1,
            region_function_reset: 2,
            rc_value: 8,
            rc_dup: 3,
            rc_drop: 3,
            release_point: 2,
            guard_units: 1,
            aggregate_destructure: 1,
            aggregate_reuse: 1,
            call_value: 1,
            call_borrow: 1,
            call_unique: 2,
            call_region: 2,
            call_rc: 8,
            call_deopt: 16,
        }
    }
}

/// An input or planning failure returned before a plan is produced.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanError {
    pub function: Option<SmolStr>,
    pub message: String,
}

impl PlanError {
    pub fn new(function: Option<SmolStr>, message: impl Into<String>) -> Self {
        PlanError {
            function,
            message: message.into(),
        }
    }
}

impl fmt::Display for PlanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.function {
            Some(name) => write!(f, "fn {name}: {}", self.message),
            None => f.write_str(&self.message),
        }
    }
}

impl std::error::Error for PlanError {}

/// A plan verification error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanVerifyError {
    pub function: Option<SmolStr>,
    pub subject: String,
    pub kind: PlanErrorKind,
    pub message: String,
}

impl fmt::Display for PlanVerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.function {
            Some(function) => write!(
                f,
                "fn {function}: {} [{}]: {}",
                self.subject,
                self.kind.name(),
                self.message
            ),
            None => write!(
                f,
                "{} [{}]: {}",
                self.subject,
                self.kind.name(),
                self.message
            ),
        }
    }
}

/// The error classes checked by the plan verifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PlanErrorKind {
    DuplicateValue,
    MissingValue,
    UnknownValue,
    UnknownBlock,
    UnknownRegion,
    FactTransitionIncomplete,
    FactTransitionInvalid,
    FactStrengthening,
    UnjustifiedDecision,
    MissingFallback,
    InvalidGuardFallback,
    RegionLifetime,
    OwnershipAgreement,
    CallConventionMismatch,
    UnsoundCallConvention,
    UnsoundDropDecision,
    MissingReleasePoint,
    ReleaseOrder,
    UnsupportedRepresentation,
    OrphanRegion,
    ConstraintMismatch,
    MissingDecision,
    InvalidOperation,
}

impl PlanErrorKind {
    pub fn name(self) -> &'static str {
        match self {
            PlanErrorKind::DuplicateValue => "duplicate-value",
            PlanErrorKind::MissingValue => "missing-value",
            PlanErrorKind::UnknownValue => "unknown-value",
            PlanErrorKind::UnknownBlock => "unknown-block",
            PlanErrorKind::UnknownRegion => "unknown-region",
            PlanErrorKind::FactTransitionIncomplete => "fact-transition-incomplete",
            PlanErrorKind::FactTransitionInvalid => "fact-transition-invalid",
            PlanErrorKind::FactStrengthening => "fact-strengthening",
            PlanErrorKind::UnjustifiedDecision => "unjustified-decision",
            PlanErrorKind::MissingFallback => "missing-fallback",
            PlanErrorKind::InvalidGuardFallback => "invalid-guard-fallback",
            PlanErrorKind::RegionLifetime => "region-lifetime",
            PlanErrorKind::OwnershipAgreement => "ownership-agreement",
            PlanErrorKind::CallConventionMismatch => "call-convention-mismatch",
            PlanErrorKind::UnsoundCallConvention => "unsound-call-convention",
            PlanErrorKind::UnsoundDropDecision => "unsound-drop-decision",
            PlanErrorKind::MissingReleasePoint => "missing-release-point",
            PlanErrorKind::ReleaseOrder => "release-order",
            PlanErrorKind::UnsupportedRepresentation => "unsupported-representation",
            PlanErrorKind::OrphanRegion => "orphan-region",
            PlanErrorKind::ConstraintMismatch => "constraint-mismatch",
            PlanErrorKind::MissingDecision => "missing-decision",
            PlanErrorKind::InvalidOperation => "invalid-operation",
        }
    }
}

/// Returns the explicit representation conversion kind from `from` to `to`, or `None` when the
/// pair has no conversion or already has the same representation.
pub(super) fn conversion_kind(from: Repr, to: Repr) -> Option<ConversionKind> {
    if from == to {
        return None;
    }
    if to == Repr::Box {
        return Some(ConversionKind::Box);
    }
    if from == Repr::Box {
        return Some(ConversionKind::Unbox);
    }
    if to == Repr::InlineAggregate {
        return Some(ConversionKind::Inline);
    }
    if to == Repr::Ref {
        return Some(ConversionKind::ToRef);
    }
    if to == Repr::Region {
        return Some(ConversionKind::ToRegion);
    }
    None
}

/// Checks that a representation can hold a type under the shared fact vocabulary.
pub fn repr_matches_type(ty: &Type, repr: Repr) -> bool {
    match repr {
        Repr::Scalar(scalar) => match ty {
            Type::Int | Type::Bool => scalar == Scalar::I32,
            Type::Float => scalar == Scalar::F64,
            _ => false,
        },
        Repr::InlineAggregate => matches!(ty, Type::Record(_)),
        Repr::Box | Repr::Ref | Repr::Region => true,
    }
}

/// Validates an inline element layout against an array's element type.
pub fn array_layout_valid(elem: &Type, layout: &ArrayElementLayout) -> bool {
    match layout {
        ArrayElementLayout::Word => true,
        ArrayElementLayout::InlineAggregate { fields } => match elem {
            Type::Record(field_tys) => {
                fields.len() == field_tys.len()
                    && fields
                        .iter()
                        .zip(field_tys)
                        .all(|(repr, ty)| repr_matches_type(ty, *repr))
            }
            _ => false,
        },
    }
}

/// Whether an ownership value is at least as strong as another.
pub fn ownership_implies(stronger: Ownership, weaker: Ownership) -> bool {
    stronger == weaker
        || (matches!(stronger, Ownership::Unique | Ownership::Shared) && weaker == Ownership::Owned)
}

/// Returns whether `row` contains every atom of `inner`.
pub fn row_contains(row: &Row, inner: &Row) -> bool {
    inner.atoms().iter().all(|atom| row.atoms().contains(atom))
}

/// Whether an event is a release-relevant observation for planning.
pub fn is_with_release_event(event: &Event) -> bool {
    event.kind == EventKind::WithRelease
}
