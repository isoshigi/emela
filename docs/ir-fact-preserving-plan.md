# Plan IR and memory-strategy planner: foundation record

Status: implemented as an explicit layer in `crates/emela-ir/src/plan/` and covered by
`crates/emela-ir/tests/plan.rs` (44 tests) and the real-benchmark integration test
`crates/emela-driver/tests/ir_fact_plan.rs`. It is not connected to the existing
Core/LIR/codegen pipeline, changes no compiler or runtime behaviour, and adds nothing to
`spec/`. The fact vocabulary and SSA fragment it builds on are recorded in
[`ir-fact-preserving-design.md`](ir-fact-preserving-design.md),
[`ir-fact-preserving-hot-loops.md`](ir-fact-preserving-hot-loops.md) and
[`ir-fact-preserving-core-lowering.md`](ir-fact-preserving-core-lowering.md).

This record states the concrete Plan IR vocabulary, the constraint and cost model, the decision
and fallback rules, what the plan verifier checks, what remains trusted input, and what is not
yet integrated.

## 1. Where Plan IR sits

The layer sequence is the one in the planning record and in
[`ir-fact-preserving-design.md`](ir-fact-preserving-design.md): Core IR, Shape IR, Plan IR then
Low SSA. The implemented Plan IR sits on top of the fact-preserving SSA vocabulary
(`emela_ir::facts`, `emela_ir::ir`, `emela_ir::contracts`) and below target lowering.

- **Input:** one or more fact-preserving `Function`s, a direct-call list
  (`PlanInput`, `FunctionInput`, `CallSiteInput`) and explicit per-function planning metadata
  (`FunctionMetadata`). The metadata is where the fragment's type system cannot carry
  finalizer, `with` release, host-boundary, untracked-representation or unknown-obligation
  information; the planner never invents those facts.
- **Output:** `PlanFunction` and `PlanModule` containing per-value strategy, shape/layout,
  ownership/region facts, aggregate usage, release plan, guard records, release points,
  calling conventions, direct-call plans, a decision log with fact transitions and fallback
  plans, deterministic statistics and reports.
- **Not yet a rewrite of the source function:** `PlanFunction.source` is a snapshot of the
  fact-preserving input (with any planning-created regions appended to its region table). The
  selected strategies, conversions and release changes are decisions and planned operations in
  `PlanFunction.blocks`; materialising them into Low SSA and existing LIR passes is a later
  integration step. The existing compiler pipeline does not call this module.

The public surface is in `emela_ir::plan` (`crates/emela-ir/src/plan/mod.rs`):

- `ir.rs`: Plan IR vocabulary (values, shapes, strategies, constraints, release plans,
  guards, fallbacks, conventions, calls, decisions, statistics and `CostModel`).
- `planner.rs`: `plan_function`, `plan_module`, `plan_summary` and the decision rules.
- `verify.rs`: `verify_plan_function`, `verify_plan` (collects every error class).
- `execute.rs`: explicit reference translation and interpretation layer
  (`materialize_for_eval`, `interpret_plan`, `interpret_plan_with_limit`,
  `plan_op_counts`, `plan_op_counts_in_blocks`, `loop_body_blocks`).
- `cfg.rs`: dominance, natural-loop and edge helpers shared by the planner and verifier.

## 2. Vocabulary

### 2.1 Values, strategies and shapes

`PlanValue` records for one source `ValueId`:

- the input facts snapshot and the planned facts;
- `StrategyPlan`:
  - `Selected { strategy, cost, rule }` where `MemoryStrategy` is `Stack`, `Inline`,
    `Borrowed`, `Unique`, `Region(RegionId)` or `ReferenceCounted`;
  - `RcFallback { reason, cost }`;
  - `Deopt { reason }`.
  Reference counting is one selectable strategy in the same enum, not the default for every
  value; the planner selects it only as a fallback for a release obligation or when a shared or
  unknown constraint blocks a proved strategy, and pure inline/scalar/borrowed/unique/region
  plans use the other strategies.
- `ShapePlan`: a type-directed layout and release plan. Variants are `Scalar`, `String`,
  `Opaque`, `Record`, `Sum` and `Array`. Every variant carries its representation and a
  `ShapeRelease` (`NoDrop`, `RegionBulk`, `UniqueRelease`, `ReferenceCounted`,
  `ContainsRelease`, `Deopt`). Arrays carry an `ArrayElementLayout` (`Word` or
  `InlineAggregate { fields }`) and a recursive element shape, so nested arrays such as
  `Array[Array[Int]]` and record elements such as n-body's seven-`Float` `Body` have explicit
  layouts. Inline aggregate layouts are validated against the record field types and field
  representations.
- `AggregatePlan` with `AggregateUsage`: `KeepValue`, `Destructure { reason }`,
  `ReuseInPlace { reason }` or `Deopt { reason }`. The usage is one enum choice, so
  destructuring and in-place reuse are mutually exclusive. A choice records its proof rule,
  cost and fallback.
- `ReleasePlan`: `NoReleaseNeeded { reason }`, `RegionReclaimed { region, reason }`,
  `Explicit { sites, reason }` or `Deopt { reason }`.
- `ValueConstraints`: the obligations, escape state, function fail/suspend/host constraints,
  read/field-read/mutation/drop/share/store/return/call counts, read-only proof, fresh
  allocation flag, static-unique flag, container-storage flag and return flag used to justify
  the decision.

`PlanFunction` is the per-function product:

- `function_metadata` (the input metadata snapshot used for analysis and verification);
- `values` (one `PlanValue` per source value, in value-arena order);
- `params` and `result` calling-convention decisions;
- `regions` (`PlanRegion`: source or planning region, kind, scope block, parent, whether
  created by the plan);
- `guards` (`PlanGuard`: source guard condition, pass branch, fail branch, purpose and
  fallback);
- `release_points` (`ReleasePoint`: source position, `Drop` or `WithRelease`, obligation,
  preserved flag and reason);
- `blocks` (`PlanBlock` with `PlanOp` list and source terminator):
  `Source`, `Alias`, `RcShare`, `Release`, `Observe`, `ElideDrop` and `RegionReset`;
- `decision_log` (`DecisionRecord`: subject, kind, rule, outcome, detail, cost, fallback and
  fact transitions);
- `function_constraints` (`FunctionConstraints`: effective fail/suspend/host/with-release
  summary plus recorded local body facts, call-graph contributions, metadata overrides and
  metadata release-obligation presence) and `stats`.

`PlanModule` adds `calls: Vec<PlanCallPlan>` and merged statistics. `PlanCallPlan` records the
caller/callee, arguments and result, callee-side argument convention decisions, result
convention, effective and callee fail/suspend/host/with-release constraints, call-site
override provenance, argument escape states and overrides, the specialization choice, cost,
fallback and per-call decision records.

### 2.2 Facts and transitions

Every `PlanValue` carries `fact_transitions: Vec<PlanFactTransition>` and the same list is in
its `DecisionRecord`. A transition is one of:

- `Keep`: the planned fact equals the input fact.
- `Kill { reason }`: a present input fact is deliberately absent and the reason is non-empty.
- `Derive { fact, proof, sources }`: the planned fact is justified by a non-empty proof and
  existing source values (the value itself names its pre-plan snapshot when no other value is
  the source).

Every fact present on the input value must have exactly one transition; losing a fact without
a `Kill` is rejected as `FactTransitionIncomplete`. Type and provenance are kept by the
planner; representation, element layout, ownership and region changes are explicit `Derive`
entries; effects and defects rows are never strengthened. `PlanFactAction` is the Plan IR
counterpart of the foundation's keep/kill/derive vocabulary, and the plan verifier checks the
transition against the planned facts rather than trusting a decision outcome string.

## 3. Constraints, analysis and proof rules

### 3.1 Obligations and boundary constraints

`Obligations` has independent `finalizer`, `with_release`, `host_boundary`, `untracked` and
`unknown` flags. Metadata can attach them to a value or to a type; type obligations are merged
recursively through arrays, records and sum variants, so an array of records containing a
finalizer-bearing type is not pure data. The planner's decisions:

- `unknown`, `host_boundary` or `untracked`: `Deopt` with a `FallbackReason` naming the
  constraint (`UnknownConstraint`, `HostBoundary`, `UntrackedRepresentation`). No non-RC
  strategy is applied.
- `finalizer` or `with_release`: `RcFallback` with reason `FinalizerObligation` or
  `WithReleaseObligation`, shape release `ReferenceCounted`, and every local `Drop` release
  point preserved in source order. `Deopt` is also a safe fallback if a later integration
  chooses to keep the original operations; a non-RC strategy is never selected for such a
  value.

### 3.2 Escape, failure and suspension analysis

The planner scans all instruction operands, terminators, defect messages and direct call
sites. It records read-only uses, field reads, mutations/consumes (`ArraySetUnique` array
operand), drops, shares, container stores, returns, failures, defect-message uses and call
arguments. Every use of a block parameter is propagated to each branch argument along every
incoming CFG edge, transitively through joins, branches and loops, to a fixed point. Value-
aliasing instructions are propagated in the same fixed point: the result of `Share`,
`ReprConvert`, `ArraySetUnique` (its array result aliases the array operand) and a
heap-bearing `ArrayGet`/`ArrayGetProven`/`RecordGet`/`EnumField` extraction aliases its
operand/base, so all uses, block footprints, branch footprints, escape/use counts and call
effects of the alias result flow to the operand. The propagated use row includes reads,
mutations, stores, drops, shares, returns, failures, defect-message reads, block/branch
footprints, call counts/mutation/escape flags and borrow safety. Use counts saturate at a
small cap so cycles converge; merges are commutative, so the result does not depend on
traversal or call-list order. Loop-scope checks and strategy selection consume these
propagated alias uses, so an alias used outside an iteration prevents a loop region even when
the original operand is never used there directly.

Function summaries form a call-graph fixed point independent of the input call-list order:
each function joins its local body facts (`Fail`, `Observe(Suspend)`, `Observe(HostCall)`,
`Observe(WithRelease)`), the effective summaries of every outgoing call (the callee summary
joined with any explicit call-site override, where overrides can only add uncertainty or
known unsafety, never remove a callee obligation), and explicit metadata contributions. The
join is monotone under `Known(false) < Unknown < Known(true)`: a metadata `Known(false)` or a
call-site `Known(false)` is neutral and cannot suppress a body `Fail`/`Observe(Suspend)` or a
callee failure/suspension. The iteration includes multi-hop, self-recursive and mutually
recursive call graphs, and records local, call and metadata provenance fields on
`FunctionConstraints`.

Escape is propagated across functions on a global graph: a returned/failed value escapes, a
container result propagates escape to stored values, an extracted heap reference propagates
escape to its base, an alias result (`Share`, `ReprConvert`, `ArraySetUnique`) propagates
escape to its operand, branch parameters propagate escape to branch arguments, and a callee
parameter that escapes propagates escape to every caller argument. Call edges are always
included, so a call-site escape contribution is monotone under
`NonEscaping < Unknown < Escaping`: it may equal or add escape/uncertainty, and an attempt to
weaken a proved callee parameter escape (such as `NonEscaping` on an escaping parameter, or
`Unknown` on an escaping parameter) is rejected by planning and verification. Values whose
type cannot carry a heap/reference value do not propagate escape to an array/record base
through a scalar extraction.

After the summary and escape fixed points, use summaries are iterated with call-use
contributions: each caller argument inherits the callee parameter's final ownership use
(mutation/consume/store/drop/return/failure/share/nested call), escape state and call
fail/suspend/host constraints, then branch-parameter use propagation is re-run to a fixed
point. Bounds-deficit `Defect` blocks are not treated as `Fail` edges; they are explicit
guards/defects preserved by the source fragment.

### 3.3 Pure-data candidate rules

For pure-data values (no obligations):

- **Scalar `Int`/`Bool`/`Float`:** `Stack` if the scalar is pure and its escape state is not
  explicitly `Unknown`; planned representation is `Scalar(I32/F64)` (derived if the source
  representation differed).
- **Pure inline `Record`/`Sum` of scalar/record fields:** `Inline` when pure and escape is not
  explicitly `Unknown`; planned representation is `InlineAggregate` for a record or the source
  representation for a sum; shape release is `NoDrop`.
- **Pure inline values with explicit `EscapeState::Unknown`:** `Deopt` with
  `FallbackCode::EscapeUnknown` and shape release `Deopt`; the metadata `Unknown` adds
  uncertainty to source-derived facts, so even a scalar or heap-free inline aggregate falls
  back instead of claiming `Stack`/`Inline`.
- **`Array`/`String`:**
  - `Borrowed` when the value is read-only, non-escaping, not a fresh allocation, not stored
    or returned, not an instruction result whose static `Unique` contract token would be
    weakened (a read-only `Unique` parameter or block parameter may be borrowed), and every
    call use is a known total, non-escaping read-only call with a
    total/non-suspending/non-escaping function. The planned ownership is `Borrowed` derived
    from the read-only proof.
  - `Unique` when the input carries a static `Unique` ownership fact (the planner never creates
    uniqueness without one), the value has no `Share` use, is not stored into a container, and
    is either non-escaping or escapes only through a return/consuming in-place mutation with no
    escaping call. Ownership `Unique` is kept.
  - `Region(scope)` when the value is a fresh allocation (`ArrayRepeat`, `ArrayFromList`,
    `StringAppend`, `ArraySetCopy`), non-escaping, not returned, and its call uses are absent
    or known total read-only calls. A value defined in a natural loop whose uses — including
    uses of all transitive `Share`/`ReprConvert`/`ArraySetUnique`/heap-extraction aliases and
    aliases carried through branch parameters — stay inside one iteration and which is not
    stored, is not passed to a call and does not cross an iteration boundary gets a
    `LoopIteration` region scoped to the loop header with a `RegionReset` at the header.
    Loop-local alias chains inside the iteration are allowed. Otherwise it gets a `Function`
    region scoped to the entry block, and only when no function exit block lies inside a
    natural loop; the plan emits a `RegionReset` in every function exit block (`Return`,
    `Fail`, `Defect`, `Unreachable`) after the source operations. Planned facts derive the
    region, representation `Region`, and shape release `RegionBulk`. Value-strategy region ids
    are created only after a region candidate wins cost selection, so losing value candidates
    leave no orphan regions. A callee function region created to support possible region
    transfer is pruned when the final parameter convention is not `Region` (for example mixed
    `Region` and `Borrowed` callers choose `Deopt`).
  - **Record shell with nested heap fields:** inline only when pure, non-escaping,
    non-returned and the source representation is already inline; otherwise `Deopt` with the
    failed proof.
  - No proved candidate: `RcFallback` when the source already has an ownership fact and the
    escape state is known (with an explicit reason such as shared aliasing / not unique /
    proof unavailable), or `Deopt` when a constraint or obligation is unknown or boundary-like.
- **Sized containers:** arrays of records get `InlineAggregate { fields }` when the element
  record is pure data and the field representations are compatible; otherwise `Word`.
  Nested arrays use `Word` at each array level and recurse the element shape.

### 3.4 Aggregates, guards and releases

- `ReuseInPlace` requires a static `Unique` fact, a fresh constructed aggregate, a mutation in
  the same scope, no `Share`, no container storage and a non-escaping proof.
- `Destructure` requires a non-escaping pure-data record/sum with no heap fields, consumed
  only by field reads.
- `PlanGuard` records every source `Guard` terminator with its condition, pass/fail targets
  and a non-optional fallback in the planner (the verifier rejects `None`). Guard conditions
  are classified by dependency as bounds (`ArrayLen`), ownership (`OwnershipUnique`) or other.
  Value decisions that depend on a guard carry a `FallbackPlan::Guarded` naming that guard and
  its fail block.
- Every source `Drop` and `Observe(WithRelease)` becomes exactly one `ReleasePoint` at its
  source block/instruction position with an obligation:
  - finalizer/with-obligated values, `RcFallback` values, `Deopt` values, `Unique` values and
    preserved drops keep an explicit `Release`/`Observe` operation at the same source position;
  - pure-data `Region` drops are elided with reason `RegionBulk` only when the region has a
    valid scope reset (loop header or all function exits) and storage is reclaimed by that
    reset;
  - pure-data `Stack`/`Inline`/`Borrowed` drops are elided with reason `PureStorage` (a
    borrowed plan with a source Drop is rejected);
  - `WithRelease` observations are always preserved with their order token and position.
- The fallback plan on every decision is one of `Guarded { guard, fail_block, fallback }`,
  `ReferenceCounted { reason, release_sites }` or `Deopt { reason }`. Missing fallbacks are a
  verifier error.

## 4. Cost model and deterministic selection

`CostModel` (default values in `crates/emela-ir/src/plan/ir.rs`) defines planning units for
stack/inline/borrow/unique/region/RC costs, region resets, release points, aggregate
destructure/reuse, call conventions and guards. The planner:

1. builds the safe candidate strategies/regions for the value;
2. computes each candidate's cost plus a small shape leaf adjustment;
3. sorts candidates by `(cost, strategy rank, region kind rank)` without allocating regions
   for losing candidates; only the winning region candidate creates its region id;
4. records the chosen strategy's cost in `StrategyPlan` and the decision record.

Ties are deterministic; every report, decision log, value list and call list uses source arena
order and sorted region ids. Call conventions are derived from the final fixed-point
summaries, uses and escape states and use deterministic priority reasons rather than
call-list iteration order; reversing the call list yields equal per-function plans and call
decisions. Planning the same input twice produces equal `PlanModule`s and reports. The model
is a policy tool: tests show a higher region cost switches a fresh allocation from `Region` to
`Unique` while keeping the plan deterministic. It is not a measured target instruction count.

## 5. Calling conventions

Function parameters and results have `ConventionDecision`s (`Value`, `Borrowed`, `Unique`,
`Region(RegionId)`, `ReferenceCounted`, `Deopt`) with proof rule, cost, reason and required
fallback. Direct monomorphic calls carry the callee-side conventions on the caller side and a
`CallSpecialization` (`Borrowed`, `Unique`, `Region`, `RcFallback`, `Deopt`, `None`).

- Pure scalar/inline parameters and results use `Value` only when the corresponding callee
  value plan and every caller argument/result plan satisfy the verifier's `Value` checks
  (pure inline `Stack`/`Inline`, no heap reference, pure obligations). A pure inline value
  with explicit `EscapeState::Unknown` has a `Deopt` strategy, so its parameter convention is
  `Deopt`, a caller argument planned `Deopt` forces the callee parameter convention to
  `Deopt`, and a returned such value also makes the pure inline result convention `Deopt`;
  the planner never emits `Value` for a `Deopt` value plan.
- Read-only array/string parameters use `Borrowed` when the parameter's value plan is
  `Borrowed` with planned ownership `Borrowed`, every direct call is known total
  (fail/suspend false, no host interaction, argument escape false), every caller argument
  plan is `Borrowed`, and the function is safe. A monotone `Escaping`/`Unknown` call-site
  override on a read-only callee parameter is accepted as input when it adds escape or
  uncertainty rather than weakening a proved escape; it makes the call unsafe and changes the
  caller argument plan, and if no compatible non-RC convention applies the parameter
  convention falls back to `Deopt` (see the callee-plan compatibility rule below).
- A read-only parameter receiving region-stored arguments across safe calls uses `Region`
  (region transfer); its callee plan has a function region. Mixed callers whose argument
  plans are not all region-compatible, borrow-compatible or RC-compatible use `Deopt`.
- Fast conventions (`Borrowed`, `Unique`, `Region`) require the function constraints to be
  safe: `may_fail == false`, `may_suspend == false` and no host interaction. The planner also
  forbids fast heap strategies (`Borrowed`, `Unique`, `Region`, and inline/stack for heap
  containers) under the same safe-function condition; pure scalar/inline-record `Stack` and
  `Inline` strategies and `Value` conventions remain allowed in unsafe functions.
- A consuming/mutating parameter uses `Unique` only when every direct caller argument is
  proved uniquely owned (`Selected Unique` with planned `Unique` ownership) and every call is
  total, non-escaping and non-suspending/non-failing; otherwise it falls back to
  `ReferenceCounted` (known shared/not-unique/fail/suspend/escape) or `Deopt` (unknown
  constraint/boundary obligation).
- Any caller argument with a finalizer, `with` release, host boundary, untracked
  representation or unknown obligation forces `ReferenceCounted` or `Deopt`; a finalizer
  obligation is never passed as `Borrowed`/`Unique`/`Value`/`Region`. When a callee-only
  parameter obligation would choose `ReferenceCounted` but any caller argument plan is not
  RC/deopt-compatible (for example a pure caller plans the argument as `Borrowed`), the
  convention falls back to `Deopt` carrying the release obligation rather than emitting a
  convention the verifier cannot accept.
- Every chosen parameter convention must be compatible on both sides under the verifier
  rules: the callee's own parameter value plan must satisfy the callee convention checks, and
  every caller argument plan must satisfy the call-argument convention checks for the call's
  effective fail/suspend/host/escape constraints and obligations. If a candidate convention
  is incompatible on either side — for example a read-only `Borrowed` callee parameter whose
  callers fall back to `ReferenceCounted` under an allowed monotone `Escaping` override, a
  pure inline parameter whose callee value plan is `Deopt`, or a pure inline callee parameter
  whose caller argument is planned `Deopt` (such as an explicit `Unknown` escape) — the
  planner replaces the convention with `Deopt` with a `FallbackCode::CallConvention` reason
  and deopt fallback rather than emitting an unverifiable convention. Result conventions are
  likewise checked against both returned value plans and caller result value plans before
  calls are emitted; after that compatibility pass, planning validates every call argument
  and result against the chosen conventions and returns a structured `PlanError` if a
  verifier-incompatible combination remains.
- Function results: `Value` for pure inline/scalar results whose returned value plans are
  by-value compatible, `Unique` when every returned value is proved unique,
  `ReferenceCounted` for fallback/release obligations, `Deopt` for boundaries/unknown, for a
  pure inline result whose returned value plan is not by-value compatible, or when a
  callee-only result obligation would choose `ReferenceCounted` but a caller result value
  plan is not RC/deopt-compatible (for example the caller result value is planned
  `Borrowed`); a result is never `Borrowed` or `Region`. `Deopt` is compatible with the
  caller result value plan it preserves.
- **Call result slot input contract:** `CallSiteInput.result = None` is accepted only when
  the callee's planned result convention is `Value` or `Unique`. A callee result convention
  other than `Value`/`Unique` (`ReferenceCounted`, finalizer or `with` release fallback,
  `Deopt`, etc.) requires `result = Some(value)` so ownership and release semantics have a
  caller value to attach to. When a result-less call needs such a convention, `plan_module`
  returns a structured `PlanError` whose function is the callee and whose message begins
  `input contract:` and states that the convention requires a result slot; the verifier
  independently rejects a result-less call with a non-`Value`/`Unique` result convention.

The plan verifier checks the caller/callee convention agreement, call result agreement,
parameter/result value-plan compatibility on both sides, safe-function preconditions,
fallback presence and the soundness preconditions above.

## 6. What is verified, tested and trusted

### 6.1 Plan verifier checks (`emela_ir::plan::verify`)

`verify_plan_function` and `verify_plan` collect all errors with a function, subject, error
kind and message. They check:

- **Structure/source consistency:** plan values exist once and cover every source value;
  recorded input facts equal the source snapshot; plan blocks cover the source blocks; region
  ids are contiguous and agree with the source region table; scope blocks and parents exist;
  parameter/result convention counts match the source.
- **Fact transitions:** no duplicate or missing transitions, Keep equals the new fact, Kill
  has a non-empty reason and removes the fact, Derive has a non-empty proof, existing sources
  and the derived fact; Type is unchanged; planned representation is compatible with the type;
  element layouts are valid; effects/defects rows stay separate and never lose atoms; no
  unproved range narrowing; deopt keeps all input facts.
- **Decision justification:** every value decision record has a non-empty rule, a fallback
  and matches its value's transitions; selected strategies satisfy their structural proofs
  (Borrowed requires planned `Borrowed` and read-only/non-escaping proof; Unique requires the
  static `Unique` fact kept; Region requires a fresh non-escaping allocation and matching
  region fact; obligations forbid non-RC strategies; host/untracked force deopt; aggregate
  use decisions keep their proofs; shape release matches the strategy and obligations).
  Fast heap strategies (`Borrowed`, `Unique`, `Region`, and `Stack`/`Inline` for non-pure-
  inline types) require the function constraints to have `may_fail == false`,
  `may_suspend == false` and no host interaction, matching the planner's safe-function rule.
  `Stack` and `Inline` strategies also reject an `Unknown` escape constraint, including for
  pure inline scalars/records/sums, matching the planner's explicit-`Unknown` `Deopt` rule.
- **Source-analysis consistency:** the verifier re-runs the shared source-use/escape/call
  analysis, including value-alias use propagation through `Share`, `ReprConvert`,
  `ArraySetUnique` and heap-bearing extraction results and branch parameters. Local body
  facts, metadata overrides recorded on `FunctionConstraints`, the effective
  local/call/metadata join, every `ValueConstraints` field (obligations, use counts, escape,
  read-only implication, call contributions, fresh/static-unique/storage/return flags) are
  cross-checked; under-approximating source uses, forged summaries or cleared obligations are
  rejected. `verify_plan` additionally compares full-module fixed-point summaries, per-value
  constraints and call effective/callee/escape fields exactly, independent of call-list
  order.
- **Regions and resets:** region references exist; plan-created regions must be referenced by
  a value strategy or `Region` convention (orphan regions rejected). Every used loop-iteration
  region has exactly one reset at the start of its natural-loop header (before source
  operations) and no reset elsewhere; loop-region values are defined inside the loop body,
  never used in the header or outside the loop iteration, never returned/failed/stored or
  crossed through a branch argument out of the iteration. The loop-region scope check
  computes the transitive alias closure of the value through value-alias instructions
  (`Share`, `ReprConvert`, `ArraySetUnique` result/array, and heap-bearing
  `ArrayGet`/`ArrayGetProven`/`RecordGet`/`EnumField` result/base) jointly with block
  parameters and CFG branch arguments (including joins and branches) to a fixed point, so an
  alias passed through an alias instruction or inside the loop and then to an exit block
  parameter read after the loop is rejected as an escape. Every used function
  region resets
  exactly once in every function exit block after all source operations, never in non-exit
  blocks or inside a natural loop; function-region values are not returned/failed/escaping.
  Missing, duplicated, misplaced or unused resets are rejected, as is region drop elision
  without a reset.
- **Release semantics:** every source `Drop` and `Observe(WithRelease)` must have exactly one
  matching release point at the exact source location, value/order/detail and obligation;
  clearing release point records is rejected, as are duplicate or misplaced records.
  Finalizer/with, RC fallback, unique and deopt points must be preserved; pure
  region/stack/inline/borrowed drops must be explicitly elided with a reason (borrowed plans
  may not elide a source Drop); no release-obligated value may claim a no-drop shape; every
  source observation is preserved at its source position and order token; plan operations
  follow source instruction order and the terminator matches the source.
- **Guards:** every source `Guard` terminator with both branches must have exactly one
  matching `PlanGuard` record (condition, pass/fail targets, block); every guard has a
  fallback; guarded fallbacks name a recorded guard and its actual fail block; missing,
  duplicated or mismatched guard records are rejected.
- **Calling conventions:** argument conventions agree with callee parameter conventions;
  result conventions agree with the callee result; required fallbacks/decision records exist;
  by-value requires a pure inline stack/inline plan; borrowed requires a `Borrowed` plan with
  planned ownership `Borrowed`, read-only/non-escaping proof and a total non-escaping safe
  call; unique requires a unique value plan and a total non-escaping safe call; region
  requires a region-stored caller argument plan, safe call and existing callee region;
  reference-counted requires an RC fallback/deopt caller argument plan (and RC/deopt/unique
  owning callee parameter plan); deopt preserves the original convention/plan and is
  compatible with any caller result value plan; fast conventions require safe function
  constraints (no fail, suspend or host interaction); release obligations forbid fast
  conventions; value/borrowed/unique/region conventions require the callee parameter or
  returned value plan to match the convention preconditions (so `Value` cannot be attached
  to a `Deopt` plan and `ReferenceCounted` cannot be attached to a `Borrowed` parameter
  plan); specialization must match the argument/result conventions including `None` only
  when no special convention is present; call result values must exist and have `Some` value
  for every non-Value/Unique result convention and match the result convention (except
  `Deopt`, which preserves the original convention/plan); a call with `result = None` is
  rejected unless the result convention is `Value` or `Unique`; finalizer-bearing function
  parameters and results use reference counting or deopt.
- **Model checks:** every value, parameter, result and call decision has a decision log entry
  with a fallback; `None` fallbacks, empty reasons/rules and malformed debug/name fields are
  rejected.

### 6.2 What remains trusted

The verifier is structural. Like the foundation verifier, it does not prove arithmetic,
general alias/ownership balance, reference counts or the semantic truth of a proof string. It
trusts:

- `FunctionMetadata` obligations, value/type escape annotations and fail/suspend overrides
  supplied by the caller (a missing annotation defaults to pure data for the fragment's
  types; an explicit `Unknown` triggers fallback for heap-carrying and pure inline values
  alike, as well as for unknown obligations). Metadata is recorded on `PlanFunction`
  and the verifier checks that recorded constraints are consistent with it, but metadata
  itself remains the trusted upper-layer input;
- existing source facts (for example that a `Unique` fact is valid and an allocation has its
  layout/length fact) and guard Boolean formulas;
- the named proof rules recorded in `Derive` transitions, strategy rules and convention
  rules. The plan verifier checks the structural preconditions it can inspect; it does not
  re-prove an allocation is truly non-escaping or solve arithmetic constraints;
- the structural source-use/escape/call analysis is re-run by the verifier from the recorded
  source snapshot, metadata and call overrides, and the recorded `ValueConstraints` and
  `FunctionConstraints` are cross-checked exactly in module verification. The analysis is
  still a conservative structural analysis, not a proof of heap behavior or arithmetic.

### 6.3 Execution/translation layer and limits

`execute.rs` is an explicit reference translation for semantic tests, not a backend:

- `materialize_for_eval` translates a `PlanFunction` into a fact-preserving `Function` for the
  existing reference evaluator: `Alias` operations are removed and their uses substituted by
  the aliased value, `ElideDrop` operations are removed, `RcShare` becomes `Share`, preserved
  `Release` becomes `Drop`, `Observe` stays at its position, and `RegionReset` has no runtime
  instruction in this reference translation because the evaluator does not model region
  arenas. The materialised function is not claimed to pass the fact verifier; the plan
  verifier is authoritative for the plan and the source function verifier handles the source.
- `interpret_plan` runs that translation on the reference evaluator and returns both the
  evaluator outcome/trace and the plan-operation counts (`PlanOpCounts`).
- The traced evaluator (`emela_ir::eval_traced`, `eval_traced_with_limit`) records ordered
  observation events, drop events, defects and failures. Tests compare source and planned
  traces for finalizer/`with` fallback ordering.
- The evaluator does not run real finalizer callbacks, suspend or execute host calls; finalizer
  and `with` release semantics in this foundation are represented by preserved release points,
  obligations and ordered observation/drop events. No target code is generated from a plan.

## 7. Tests and evidence

`cargo test -p emela-ir` includes `crates/emela-ir/tests/plan.rs` (44 tests) covering:

- pure scalar and inline record plans: all pure values select Stack/Inline, no RC values,
  complete keep/kill/derive transitions, decision fallbacks, source/planned evaluator
  equality;
- pure-data read-only loop (`sum_loop`): array parameter `Borrowed`, planned ownership
  `Borrowed`, shape `NoDrop`, zero RC values/fallbacks/ops, zero RC/drop ops in loop blocks,
  source/planned evaluator equality (`36`);
- n-body-shaped `Array[Record[Float;7]]` loop: array layout
  `InlineAggregate { fields: [Scalar(f64); 7] }`, element record fields inline, parameter
  `Borrowed`, zero RC/fallback/ops and zero RC/drop ops in loop blocks, exact Float bits
  (3.5) equal to the reference evaluator;
- nested `Array[Array[Int]]` shape: explicit `Word` layout at both levels with nested element
  shape, outer and inner extracted array `Borrowed`, zero RC ops, evaluator equality;
- read-only `Share`: planned `Alias` with no `RcShare`, zero RC ops, evaluator equality;
- unique array store: static `Unique` kept, `UniqueRelease` shapes, zero RC values/ops,
  evaluator equality (`[7,2,3]`);
- fresh non-escaping allocation in a loop: `Region(LoopIteration)` scoped to the loop header
  with `RegionReset`, `RegionBulk` shape, source/planned evaluator equality (`20`); pure drop
  of a fresh non-escaping allocation elided with `elided_drops=1` and equality (`4`);
- function-region resets emitted on every function exit in source order, loop-region reset
  placement, rejection of missing/duplicated/misplaced/loop-body function resets and unused
  resets, and no orphan plan-created regions when a region candidate loses cost selection;
- branch-parameter use propagation through joins/loops for drops, mutations, stores, returns,
  shares and call uses, plus transitive two-branch chains;
- interprocedural fixed-point propagation across multi-hop, self/mutual-recursive call
  graphs including fail, suspension, host and mutation propagation, with both call-list
  orders producing equal per-function plans and call decisions;
- source-constraint cross-checks: forged function summaries, forged call summaries, forged
  read-only/drop/release-elision constraints and cleared obligations; complete release-point
  and guard records and their mismatch/duplication negative cases;
- call convention compatibility: borrowed value plan/convention requirement, reference-counted
  argument plan requirement, specialization `None` rejection for special conventions, and
  caller result existence/compatibility for non-Value/Unique result conventions;
- mixed region/borrowed callers on a read-only callee verify with no orphan callee region and
  a `Deopt` convention; callee-only finalizer/`with` obligations on parameters and results with
  Shared/Unique caller plans fall back to verifier-compatible `Deopt` conventions;
- verifier rejects forged fast strategies and `Borrowed` parameter conventions in functions
  with fail, suspend or host interaction; loop-region alias-closure regression rejects an
  escaping block-parameter chain while a loop-local alias verifies; `Share` and `ReprConvert`
  aliases escaping a loop through join/exit block parameters are rejected (planner chooses a
  function region and a forged `LoopIteration` plan fails verification with `RegionLifetime`)
  while loop-local aliases of both kinds keep a valid `LoopIteration` region;
- monotone escape overrides reject weakening (including `NonEscaping`/`Unknown` on escaping
  parameters), accept equal/stronger or conservative overrides, and metadata `Known(false)`
  cannot suppress body facts; a read-only callee override matrix (`None`, `NonEscaping`,
  `Unknown`, `Escaping`) plans and verifies, with the allowed `Escaping` override producing
  `Deopt` parameter/call conventions instead of an incompatible `ReferenceCounted` convention
  on a `Borrowed` callee plan;
- result-less calls: a finalized or `with`-release result with `result = None` returns a
  structured input-contract `PlanError` naming the callee and required result slot, while
  ordinary `Value` and `Unique` resultless calls plan and verify;
- pure inline scalar, record and sum parameters with explicit metadata
  `EscapeState::Unknown` plan a `Deopt` strategy with `FallbackCode::EscapeUnknown` and a
  `Deopt` parameter convention, and the resulting plan verifies;
- pure inline scalar, record and sum callees called with `Deopt` caller arguments (explicit
  caller metadata `Unknown` escape) plan a `Deopt` callee parameter convention and matching
  call argument convention/specialization, and verify;
- deterministic planner/verifier self-consistency matrix across strategies, conventions,
  escape overrides, alias kinds, safe/unsafe metadata, pure-inline callees with `Deopt`
  caller arguments (scalar/record/sum), and expected input errors: every successful
  `plan_module` output satisfies `verify_plan`, identical inputs produce equal plans or equal
  structured errors, and expected errors carry the documented messages;
- finalizer and `with` release fallback: finalizer and with obligations produce
  `RcFallback` reasons, release obligations in order
  `[WithRelease, Finalizer, WithRelease, WithRelease]` all preserved, plan operation order
  `Observe/Release/...`, projected `explicit` release sites, source/planned traces equal and
  equal to the expected observation/drop sequence;
- unknown escape and host boundary: explicit `Deopt` reasons and preserved input facts;
- type obligations through records: a record containing a finalizer-bearing `String` triggers
  `RcFallback`, `ReferenceCounted` shape release and representation derivation;
- direct-call module: borrowed read-only call convention agrees across caller and callee with
  `CallSpecialization::Borrowed`; unique consuming call agrees with
  `CallSpecialization::Unique`; fail, unknown-suspend, escape and finalizer cases produce
  explicit `ReferenceCounted`/`Deopt` fallbacks and matching conventions; region transfer
  produces matching `Region` conventions and verifies;
- deterministic equal plans/reports and cost-model selection switching `Region` to `Unique`
  with recorded costs;
- verifier negative cases for every class: incomplete/invalid transitions and fact
  strengthening; missing fallback, empty rule, missing decision log and unjustified unique
  claim; missing/invalid guard fallback; region scope, escape, missing reset and unknown
  region; release omission, unpreserved finalizer point, no-drop shape on a finalizer value,
  missing/with observation ordering; call convention mismatch, unsound unique call with
  unknown suspension, missing call/convention fallback, wrong result convention,
  finalizer-borrowing call and finalizer-bearing parameter non-RC convention.

`crates/emela-driver/tests/ir_fact_plan.rs` lowers and plans the real benchmark hot functions:
fannkuch-redux `run`, `next`, `count_flips`, `flip`, `shift`, `refill` and n-body `planets`,
`offset_momentum`, `energy$outer`, `attract`, `positions`, `velocities`, `simulate`. Every
plan verifies. The test compares source and planned-translation reference evaluation for
fannkuch `run` at `n=5` and n-body `planets`/`offset_momentum`/`energy` initial energy bits
(`0xbfc5a441459acfc8`). The test asserts zero RC duplicate/release operations in the loop
bodies of the real lowered n-body functions `planets`, `offset_momentum`, `energy$outer`,
`attract` and `positions`. Fannkuch `run` currently has 6 `RcShare` operations in its plan (8
counted across loop-block queries) and 0 release operations because the lowered facts do not
prove the shared array tokens unique/shared-free; the test asserts those fallback counts.
Those are planner fallbacks, not claims of a zero-RC proof for unannotated real fannkuch
shares; the representative tests above pin the zero-RC plan with static unique/borrow facts.

## 8. Remaining integration work

The foundation deliberately does not change the default pipeline. Remaining work for the
next integration task:

- Feed real analysis proofs (ranges, sizes, uniqueness, escape, purity) into
  `FunctionMetadata`/input facts instead of relying on hand-built facts and annotations.
- Materialise selected plan operations into the fact-preserving SSA/Low SSA fragment:
  insert/remove `ReprConvert`, region resets, explicit guard/fallback branches, release
  operations and call instructions; add calls to the Low SSA fragment and backends.
- Replace `Share` aliases/RC fallback only when the plan proves value semantics preserved;
  keep explicit COW/guard fallbacks for unproven shared arrays.
- Connect the plan layer to the existing Core/LIR/codegen pipeline for the benchmark hot
  functions and measure real target code; once replacements are complete, retire the
  equivalent Heap/LIR analyses and passes.
- Prove region lifetimes and ownership across loops/calls with a stronger verifier
  (including translation validation for each materialised transformation), and model real
  finalizer/`with` release actions and host boundaries in execution tests.
- Add per-shape cost measurements so the planning cost model can be calibrated; the current
  costs are deterministic policy units, not measured native costs.
