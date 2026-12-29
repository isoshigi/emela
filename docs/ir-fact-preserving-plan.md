# Plan IR and memory-strategy planner: foundation record

Status: implemented as an explicit layer in `crates/emela-ir/src/plan/` and covered by
`crates/emela-ir/tests/plan.rs` (44 tests), `crates/emela-ir/tests/analysis_materialize.rs`
(60 proof-analysis and materialisation tests), and the real-benchmark integration test
`crates/emela-driver/tests/ir_fact_plan.rs`. An explicit non-default C emission path for the
materialised Low SSA is implemented in `emela-codegen-c::low`, recorded in
[`ir-fact-preserving-low-ssa-c.md`](ir-fact-preserving-low-ssa-c.md) and covered by
`crates/emela-codegen-c/tests/low.rs` and `crates/emela-driver/tests/ir_fact_low_c.rs` (30
differential tests), with an explicit opt-in driver boundary in
`emela_driver::fact_pipeline` covered by `crates/emela-driver/tests/ir_fact_plan_pipeline.rs`
(7 tests) and recorded in
[`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md). The Plan IR and
its C path are not connected to the default Core/LIR/codegen pipeline, change no compiler or
runtime behaviour, and add nothing to `spec/`. The fact vocabulary and SSA fragment
they build on are recorded in [`ir-fact-preserving-design.md`](ir-fact-preserving-design.md),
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
- **Materialisation:** `materialize_function` and `materialize_module` turn a verified
  `PlanFunction`/`PlanModule` into verified executable Low SSA functions and explicit
  `DirectCall` operations. `PlanFunction.source` remains an immutable snapshot; the materialised
  function inserts explicit conversions, aliases, RC shares, releases, region resets and
  direct-call instructions. The existing compiler pipeline does not call this module.

The public surface is in `emela_ir::plan` (`crates/emela-ir/src/plan/mod.rs`):

- `ir.rs`: Plan IR vocabulary (values, shapes, strategies, constraints, release plans,
  guards, fallbacks, conventions, calls, decisions, statistics and `CostModel`).
- `planner.rs`: `plan_function`, `plan_module`, `plan_summary` and the decision rules.
- `verify.rs`: `verify_plan_function`, `verify_plan` (collects every error class).
- `analysis.rs`: public proof analysis and derived-input API (`analyze_function`,
  `analyze_function_with_metadata`, `analyze_plan_input`, `derive_function_metadata`,
  `derive_plan_input`, `derive_plan_input_from_functions`, `derive_type_obligations`,
  `core_type_obligations`, `analyze_core_function_obligations`,
  `derive_core_function_metadata`).
- `materialize.rs`: verified Low SSA materialisation (`materialize_function`,
  `materialize_module`, `verify_materialized_function`, `verify_materialized_module`,
  `MaterializedFunction`, `MaterializedModule`, `MaterializedCall`, `MaterializedConversion`,
  `MaterializeError`, `MaterializationStats`).
- `execute.rs`: explicit reference translation and interpretation layer
  (`materialize_for_eval`, `interpret_plan`, `interpret_plan_with_limit`,
  `plan_op_counts`, `plan_op_counts_in_blocks`, `loop_body_blocks`).
- `cfg.rs`: dominance, natural-loop and edge helpers shared by the planner and verifier.
- `proofs.rs`: shared sound range/size and unique/shared-free proof inference used by the
  planner, verifier and public analysis.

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

### 3.2.1 Real proof analyses derived from lowered IR and Core shapes

`plan::analysis` exposes the facts the planner derives instead of requiring hand-built
annotations:

- **Escape and read-only:** `analyze_function` / `analyze_plan_input` report per-value escape
  (`NonEscaping`, `Escaping`, `Unknown`), read-only classification, fresh-allocation flags and
  call-use flags. Escape flows through record/sum/array extraction, container stores, `Share`,
  `ReprConvert`, `Alias`, branch parameters and interprocedural direct-call edges; an unknown
  case stays `Unknown` instead of being treated as non-escaping.
- **Uniqueness and shared-free flow:** a value is `proven_unique` when it carries a static
  `Unique` fact with no `Share` use on it or its alias flow, or when it is an
  `Alias`/`ReprConvert` of such a value, or a branch/loop parameter whose incoming arguments are
  all proven unique and shared-free (a self back edge passing the same token is not a second
  owner). A static `Unique` fact does not bypass a `Share` use: `proven_unique` is false when any
  `Share` or alias flow can add an owning reference. `ownership_observable` propagates
  symmetrically across storage-alias edges (`Share`, `ReprConvert`, `Alias`, `ArraySetUnique`
  results, and heap-bearing `ArrayGet`/`ArrayGetProven`/`RecordGet`/`EnumField` result/base
  extraction edges), branch parameter/argument edges and direct-call edges (both
  `InstOp::DirectCall` by unique callee name and explicit `PlanInput.calls`), so a probe on any
  alias or callee parameter taints every value sharing its storage; a fresh `ArraySetCopy`
  result is an independent allocation and is not linked into the source storage component;
  unresolved direct-call arguments are marked observable conservatively. Unknown or shared
  values remain `proven_unique = false` and the planner keeps its reference-counted or deopt
  fallback. In the
  real lowered n-body functions this proves two derived join parameters unique in
  `offset_momentum` (four unique values total, one RC fallback value); `attract` proves four
  static shared-free values and `planets` one. Other static `Unique` values in fannkuch and the
  n-body functions are disqualified when `Share`/alias flow can add an owner, and fannkuch keeps
  its explicit `Share` fallback.
- **Purity, failure, suspension, host and `with` release:** effects and defects rows are derived
  from actual instruction contracts, result rows, `Observe` events and `Defect`/`Fail`
  terminators. A `DirectCall` contributes unknown fail/suspend, host interaction and
  `with`-release conservatively, so a function containing an unresolved call never reports
  `Known(false)` for fail or suspend. `analyze_plan_input` joins resolved callee effect/defect
  rows for both `InstOp::DirectCall` (by unique function name) and explicit `PlanInput.calls`
  (by caller/callee index), unioning rows; unresolved, duplicate or cyclic-only call
  dependencies stay unknown (`None`). A single-function `derive_function_metadata` only sees
  direct-call instructions in that body; interprocedural call-site effects/constraints are
  represented by `analyze_plan_input`. `FunctionProofs` reports the effect/defect union, `pure`,
  effective `may_fail`/`may_suspend`, `host_interaction` and `has_with_release`.
  `derive_function_metadata` records derived unknown fail/suspend conservatively for such
  functions.
- **Type obligations:** `derive_type_obligations` propagates rules through records, sums and
  arrays. `core_type_obligations` and `analyze_core_function_obligations` classify monomorphic
  Core types recursively through arrays, tuples, enum variants and type arguments:
  `Handler`/`Evidence`/`Cell` propagate `finalizer`, `Any`/`Fn`/external enums and
  uninstantiated parameters propagate `untracked` (or `unknown` outside a definition), and a
  `WithBind` with a release marks its type (and containing containers) `with_release`.
  `derive_core_function_metadata` combines those rules with the lowered-function proof into
  planner metadata and joins Core `fails`/`suspends` flags.
- **Ranges and sizes:** `infer_ranges_and_sizes` trusts explicit `Facts::range` and derives ranges
  from constants, non-wrapping arithmetic, comparisons, `ArrayLen` of established constant sizes
  and the hull of branch arguments. Loop inductives or arithmetic that do not reach a stable
  bounded fixed point widen to unknown (`None`). Size facts start from explicit facts and add
  sound constant lengths for `ArrayFromList`, constant non-negative `ArrayRepeat` and preserved
  lengths on stores/aliases. Unknown ranges remain `None`; no fact is invented.

`derive_function_metadata` derives escape, `may_fail` and `may_suspend` metadata from the source
body. `derive_plan_input` enriches supplied metadata without overriding obligations or explicit
annotations, and `derive_plan_input_from_functions` builds a `PlanInput` from lowered functions
and calls. The plan verifier re-runs the same analysis and cross-checks recorded `proven_unique`,
`range`, `sizes`, effects/defects and constraints, so a forged proof is rejected. For
`ownership_observable`, single-function plan verification requires the recorded value to be at
least the local source analysis (call-propagated observations may make it conservatively true),
while full-module `verify_plan` compares the complete fixed-point `ValueConstraints` exactly.
`MaterializedFunction` does not carry an `ownership_observable` field and
`verify_materialized_module` does not re-check that plan field; materialisation relies on the
verified plan and its Low SSA verifier checks.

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
  - `Unique` when the value has a proved shared-free uniqueness fact (`proven_unique`, static or
    derived by the analysis), the value has no `Share` use, is not stored into a container, and
    is either non-escaping or escapes only through a return/consuming in-place mutation with no
    escaping call. Ownership `Unique` is kept or derived from the listed proof sources.
  - `Region(scope)` when the value is a fresh allocation (`ArrayRepeat`, `ArrayFromList`,
    `StringAppend`, `ArraySetCopy`), non-escaping, not returned, not stored into a container
    (`stored_into_container` must be false), has no ownership-count observation
    (`OwnershipUnique` on it or its alias flow; `ownership_observable` is recorded and
    verified), has no `Share` use that must materialise as `RcShare` (`share_rc_required`
    propagates over storage/branch/call edges and is false only when every `Share` result is
    read-only, non-escaping and eligible for the `Borrowed` alias plan), and its call uses are
    absent or known total read-only calls. A `Share` use is allowed only when
    `share_rc_required` is false; in that case the plan materialises the share as a non-owning
    `Alias`. When an ownership-count observation exists (for example a COW `OwnershipUnique`
    branch), the value is stored into a container, or a `Share` result is dropped/escaped/unsafe
    and needs `RcShare`, `Region` is rejected and the `Share` is kept as an explicit `RcShare`.
    A fresh independent `ArraySetCopy` result is not part of the source array's region even when
    the source is region-allocated; a returned fresh copy is allowed. A region value may flow
    through an ordinary branch block parameter (SSA forwarding alias). A value defined in a natural loop whose uses — including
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

### 3.5 Low SSA materialisation boundary

`materialize_function` and `materialize_module` are the executable, verified boundary between
Plan IR and the fact-preserving Low SSA fragment. The materialiser first runs the plan verifier
and its own fallback/guard/release-emission checks, then builds Low SSA and verifies it with
`emela_ir::verify`; it never returns a function or module that fails verification.

**Low SSA vocabulary added for materialisation:**

- `InstOp::Alias { value }`: a non-owning alias with the source value's type and representation.
  It performs no reference-count increment, must claim `Borrowed` (or absent) ownership rather
  than `Owned`/`Unique`/`Shared`, and must preserve the source's region, range, element layout
  and size facts. A derived alias provenance must name its source. A borrowed alias remains
  valid only while its source token is live: `Alias` and `ReprConvert` form an undirected
  equivalence class in the consume dataflow, so consuming/dropping either a source or its alias
  invalidates both directions (and through branch/loop paths), and an alias use after source
  consumption is `UseAfterConsume`. A plan `Alias` is allowed only when source and result
  are proved non-ownership-observable and the result is a `Borrowed` view; a plan `RcShare`
  remains `InstOp::Share` whenever sharing/COW or owner-count semantics are observable.
- `InstOp::RegionReset { region }`: an explicit region reclamation operation with no result. The
  verifier checks that the region exists, belongs to a value in the function, and has kind
  `Function` or `LoopIteration`. Region/storage aliases are computed to a fixed point over
  `ReprConvert`, `Alias`, `Share`, consumed `ArraySetUnique` results and branch parameters.
  Heap-bearing container extraction results (`ArrayGet`, `ArrayGetProven`, `RecordGet`,
  `EnumField`) are independent of the container's region component only when the result facts
  claim ownership. An owning result (`Shared`, `Owned` or `Unique`; source lowering emits
  `Shared`) denotes a distinct heap element, is not required to be the container's unique owner,
  and survives the container's reset. A scoped-region container requires an owning extraction
  result: a non-owning result (`Borrowed` or absent ownership) from a scoped-region container is
  rejected (`InvalidRegionReset`) even for local uses before reset, and the evaluator does not
  tag extracted objects with a container region. A non-owning extraction result from a
  non-region container is a borrowed view valid only while the container token is live: the
  consume dataflow unites it with the container, `Alias` and `ReprConvert` results join the same
  lifetime class, and branch parameters/arguments and container aliases preserve the dependency,
  so using or returning the view after the container is consumed by `Drop` or `ArraySetUnique`
  is `UseAfterConsume`; local uses before consumption, `Alias` forwarding and branch-parameter
  forwarding remain valid while the container is live. Storing a non-owning view into a record,
  sum or array slot retains one owning reference to the underlying array object in that slot, so
  the stored value stays backed after the source container token is consumed while the stored
  container lives; a later non-owning extraction from the stored container follows that
  container's lifetime. A heap-bearing extraction result cannot carry a scoped region fact; such
  a claim is rejected whether the result is owning or non-owning.
  Values in a scoped region's storage component may be `Unique` owners, forwarding SSA aliases
  (block parameters and region-preserving conversions with `Owned`/`Unique` forwarding facts,
  which do not create a second owner), or non-owning `Borrowed` `Alias` views produced for a
  non-observable `Share`; direct region-fact values still require `Unique` (or a `Borrowed`
  alias). Additional owning/shared values (`Shared` `Share` results, unaliased `Shared`/`Owned`
  values and `None`-ownership values other than non-owning `Borrowed` alias views), storing a
  region value into an aggregate/array, `Share` with `Shared`, `Drop`, conversion-derived
  return/fail/defect use, and out-of-loop uses are rejected, and a reset cannot target a
  multiply-owned or live-owner object. A `ReprConvert` or array store result may introduce a
  scoped region fact only on a uniquely owned fresh allocation result (`ArrayRepeat`,
  `ArrayFromList`, `StringAppend`, `ArraySetCopy`); a conversion or array store result that would
  place an owning extraction result, alias, `Share` result, conversion result or other
  independently owned object in a scoped region is rejected with `InvalidRegionReset`, and an
  array store result may carry a scoped region fact only when its array operand already carries
  the same region or is a uniquely owned fresh allocation with no other region. `ReprConvert`
  cannot change an existing scoped region id to a different one (region-preserving,
  fresh-allocation absent-to-region and region-to-absent roundtrips are allowed), and a storage
  component containing more than one scoped region is rejected.
  `ArraySetUnique` results alias their consumed source token; `ArraySetCopy` results are fresh,
  independent allocations and are not linked into the source region component. Legitimate
  roundtrip conversions, branch-parameter forwarding and non-escaping `Borrowed` alias reads
  remain valid. A loop-iteration reset is the leading instruction(s) of a natural-loop header and
  appears once; loop-iteration values are defined inside (not at) the loop header/body and used
  only within the loop body, and may not cross a branch argument out of the iteration. A
  function-region reset is at the end of every function exit block after all other instructions,
  appears once per exit block, and never inside a natural loop. Static/Heap/Host regions cannot
  be reset.
- `InstOp::DirectCall { callee, args }`: an explicit direct call with a callee name and argument
  values. The single-function verifier checks the callee name and argument dominance. The module
  verifier (`verify_materialized_module`) checks the call record against the callee signature,
  argument/result types and uniqueness of non-empty function names, scans every function
  instruction for `DirectCall` and requires exactly one matching record, checks argument
  convention count and that `Borrowed`/`Region` cannot be result conventions, requires a result
  slot for non-`Value`/`Unique` results and for `Value`/`Unique` results whose callee return type
  is heap-bearing (a resultless `Value`/`Unique` call is valid only for a scalar or inline
  return type), rejects unrecorded source `DirectCall` instructions, checks specialization
  agreement, and requires fast ownership conventions (`Borrowed`, `Unique`, `Region`) only when
  fail/suspend are `Known(false)` and host interaction is false (`Unknown` is not safe). The
  module verifier refuses a `Borrowed`/`Region` callee parameter used by `Drop`, `Share`,
  `ArraySetUnique`, `ArraySetCopy` (array or value), `OwnershipUnique`, `RecordNew`, `EnumNew`,
  `ArrayFromList`, `ArrayRepeat` value, owning `ArrayGet`/`ArrayGetProven`/`RecordGet`/`EnumField`
  extraction, `ReprConvert` to `Region`, escaping `Return`/`Fail`/defect message, or a
  non-borrowing direct call; the alias closure follows `Alias`, `ReprConvert`, heap-bearing
  extraction results, container results and branch parameters so only read-only non-retaining
  uses are accepted. For `Unique` transfers it requires non-region `Owned`/`Unique` argument and
  result tokens (rejecting a `facts.region` fact or `Repr::Region` representation, including
  region-stored results), builds an undirected token equivalence over `Alias`, `ReprConvert`,
  `ArraySetUnique` results and non-loop-local branch argument/parameter pairs, rejects duplicate
  or mixed-convention same-call uses of the same token through any alias, and propagates the
  transferred token flow-sensitively after the call: fresh instruction results replace their
  value with a new token, branch parameters are reassigned from their arguments, and loop-local
  back-edge values do not alias the previous iteration's header token. This rejects post-call uses
  of the consumed token or its aliases (including a use of the original value after a branch or
  conversion alias was transferred) while accepting loop-carried `Unique` transfers whose back
  edge carries a fresh allocation or fresh call result. `Value` scalar/inline pass-by-value is not an
  ownership-cleanup fast convention, matching the planner and plan verifier, so it stays valid on
  failing, suspending or host calls. The explicit non-default C path in `emela-codegen-c::low`
  emits `DirectCall` with the materialised call records and the finalized shared-heap contract:
  `Value` is heap-free by value, `Borrowed`/`Region` are read-only zero-copy views (read-only and
  region-lifetime rules checked by the module verifier), `Unique` is a zero-copy ownership
  transfer with verifier-enforced last-use, and `ReferenceCounted`/`Deopt` deep-copy heap
  arguments at the call boundary and transfer results without a copy back (see
  [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md) and
  [`ir-fact-preserving-low-ssa-c.md`](ir-fact-preserving-low-ssa-c.md)). Target call ABIs for
  the default backends and real finalizer/host callbacks remain future work. Both the reference
  evaluator (`eval_module`, `eval_module_traced_with_limit`, shared heap without implicit
  boundary operations) and the convention-aware materialised-module evaluator
  (`eval_materialized_module`, `eval_materialized_module_traced_with_limit`) share heap objects
  across calls; the convention-aware API applies the same boundary copies/transfers as emitted C.

**What is kept, killed and derived:**

- **Kept:** source type, instruction semantics and evaluation order, source control flow,
  observation events and order tokens, explicit drops preserved by release points, source `Share`
  operations selected as `RcShare`, and the input value facts needed by source instructions.
- **Derived:** every planned representation change becomes an explicit `ReprConvert` with a
  derived value carrying the planned facts; `PlanOp::Release` becomes an explicit `Drop`,
  `PlanOp::RcShare` becomes `Share`, `PlanOp::Alias` becomes `Alias`, `PlanOp::Observe` keeps its
  event, and `PlanOp::RegionReset` becomes `RegionReset`. Dominated instruction and terminator
  uses are rewritten to the converted values where the consumer accepts the planned
  representation (array/string consumers, returns, allowed terminator operands); where a source
  instruction requires its original representation an explicit roundtrip `ReprConvert` is
  inserted before the instruction or terminator, so converted values feed all consumers and the
  result still verifies. `Alias` results carry the planned non-owning `Borrowed` ownership merged
  with the source's region/range/layout/size facts.
- **Killed:** plan-only decision metadata, strategy labels, cost values, proof strings and fallback
  decisions stay in the plan report rather than in executable instructions; `PlanOp::ElideDrop`
  removes a pure-data source `Drop` only when the plan proved a stack/inline/borrowed/region or
  unique release path. Source values keep their input facts (including contract-required
  ownership, effects, defects, layout and size facts for `Share` and other primitive contracts),
  so a verified plan whose result strategy changes e.g. `Share` to `Borrowed` still materialises a
  contract-valid `Share` result. Planned `Borrowed`/derived `Unique` facts that do not change
  representation remain plan proofs; representation changes are represented by conversions and
  roundtrips.

**Fallbacks and guards:** source `Guard` terminators keep their explicit pass and fail branches;
materialisation refuses a plan guard with a missing branch or fallback. A `Deopt` plan keeps the
original source operations on the fallback path. A guarded decision keeps its source guard
branch as the explicit fallback path; no hidden failure is introduced. The materialiser refuses
plans with missing decision/guard/call fallbacks, dropped finalizer or `with` releases, invalid
region resets, unsafe fast conventions or unproved fast strategies, with structured
`MaterializeErrorKind` errors.

**Reference evaluator semantics:** Region tags pair a region id with the call-frame identity of
the invocation that tagged the object. `RegionReset` marks every live heap object tagged with the
current invocation's frame and region as freed (owners zero), so later reads observe an ownership
defect; loop-iteration regions reset prior iterations within the same invocation frame; `ArrayLen`,
`OwnershipUnique`, `Alias`, array reads/stores, `Share`, `Drop`, `tag_region` and `export`
reject freed or unowned arrays with an `OwnershipViolation` defect; `ReprConvert` to a region
tags the underlying array object with the result value's region fact and rejects tagging a
freed or unowned object, or a scoped-region object with an owner count other than one, with
`OwnershipViolation`; heap extraction
instructions retain one reference to nested array results only when the result facts claim
ownership (`Shared`, `Owned` or `Unique`), while a non-owning borrowed view does not change
owner counts, and every container field or element slot construction, repeat, store or copy
retains the nested array references of its value, including a stored non-owning view, so the
stored slot keeps that array object live; `Alias` returns the same runtime value with no
reference-count change;
`DirectCall` evaluates its arguments on the shared heap, checks recursive argument liveness and
the call-depth limit (64), applies the call record's argument conventions (deep copies for
`ReferenceCounted`/`Deopt`, no copy for `Value`/`Borrowed`/`Region`/`Unique`), runs the callee as
a child frame over the same `SharedState { heap, trace, steps, trace_enabled, call_depth,
next_region_frame }` with a fresh call-frame identity and parameters bound to those arguments,
binds the returned value without a copy back, and propagates defects, failures and ordered trace
events; `OpCounts` counts aliases, region resets and direct calls. Each invocation gets a unique
frame identity (including recursive and mutually recursive invocations of the same function), so
a callee's region reset does not reclaim caller region storage. The bare `eval_module*` APIs use the same shared heap without
convention boundary copies; the convention-aware `eval_materialized_module*` APIs apply the
recorded boundary copies and transfers. Real finalizer callbacks and host calls are not modelled
by the reference evaluator; release ordering is represented by preserved `Drop` and
`Observe(WithRelease)` events and compared through `eval_traced_with_limit` for standalone
functions and `eval_materialized_module_traced_with_limit` for materialised modules.

**Supported fragment and structured refusals:** direct-call materialisation requires a call block
and supports resultless calls for scalar/inline `Value`/`Unique` results (heap-bearing results
require a result slot), unused result slots, and call result slots used only by dominated
terminators. Result-slot analysis checks source instructions before conversion insertion, then
collects the original slot and its materializer-inserted conversion chain; a fresh `DirectCall`
result replaces dominated terminator uses of converted values with the same type and
representation, and inserts an explicit roundtrip `ReprConvert` before the terminator when the
consumer (for example a branch-argument block parameter) requires another representation of the
same type. A terminator use with a different type or an unavailable conversion is refused.
A source instruction using the result slot returns `UnsupportedCall`; a representation change
without a valid `ConversionKind` returns `ConversionImpossible`; any plan or Low SSA verification
failure returns `PlanInvalid`, `MissingRelease`, `InvalidRegionReset`, `UnsafeConvention`,
`UnsoundProof` or `VerificationFailed`.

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
  The materialised-call verifier additionally refuses a result-less `Value` or `Unique` call
  when the callee return type is heap-bearing, because discarding the returned owning value
  would lose its ownership; scalar and inline results remain valid result-less calls. A
  heap-bearing `Value`/`Unique` result therefore requires `result = Some(value)` as well.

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
  without a reset. A scoped-region container requires an owning heap extraction result; a
  non-owning extraction result from such a container is rejected. A representation conversion or
  array store result may introduce a scoped region fact only on a uniquely owned fresh
  allocation result (or preserve a region the input already carries); a conversion, array store
  result or extraction that would place an independently owned object in a scoped region is
  rejected.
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

`execute.rs` keeps the earlier explicit reference translation for semantic tests, and
`materialize.rs` is the verified Low SSA materialisation described in §3.5. Neither is a target
backend. `materialize_for_eval` translates a `PlanFunction` into a fact-preserving `Function` for
the existing reference evaluator:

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
  obligations and ordered observation/drop events. No target code is generated from a plan by
  this evaluator or by the default compiler pipeline; the separate explicit C emission path in
  `emela-codegen-c::low` (reachable through the explicit opt-in driver boundary
  `emela_driver::fact_pipeline`, recorded in
  [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md)) generates C for
  verified materialised Low SSA functions and likewise records ordered events rather than
  invoking callbacks.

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

`crates/emela-ir/tests/analysis_materialize.rs` (60 tests) covers the proof analyses and
materialisation:

- escape/read-only proofs through record extraction, returned containers and interprocedural
  direct calls;
- unique/shared-free proofs through branch joins, loop header parameters, self back edges,
  `Share` disqualification and `ReprConvert` aliases, plus planner selection of derived unique
  strategies;
- purity, effect/defect rows, fail/suspend/host/defect terminators and events;
- type obligations through IR records/sums/arrays and monomorphic Core arrays, tuples, enums,
  `Cell`/`Evidence`/`Any` and `with` release containers;
- established constant ranges/sizes and unknown loop-inductive ranges, plus deterministic
  analysis/planning;
- verified materialisation of pure values, unique stores, read-only aliases, region loops (with
  explicit `ToRegion`/`RegionReset` and evaluator reset counts), finalizer/`with` release traces,
  elided pure drops, and direct-call modules with `DirectCall` execution;
- COW/Share differential probe: a fresh array with `Share`, `OwnershipUnique` and
  `ArraySetUnique`/`ArraySetCopy` keeps an explicit `Share` in the plan and materialised function
  and returns `0` as the source does; a forged `Region` plan with an ownership-count observation
  is rejected; static `Unique` with a `Share` use is not `proven_unique`;
- direct-call proof probes: resolved effectful/defective callee joins effect/defect rows and
  unknown fail/suspend, unresolved callees keep rows unknown, and `derive_function_metadata`
  records unknown constraints; module verifier negatives for unrecorded source `DirectCall`,
  duplicate function names, wrong convention counts, `Borrowed`/`Region` result conventions,
  `Unknown` fast-call constraints, resultless non-Value/Unique results and orphan call records;
- Share contract probe: an `RcFallback` source with a `Borrowed` `Share` result materialises a
  contract-valid `Share` with `Shared` result ownership and evaluates equally;
- conversion-consumer probes: Box conversion feeds a return terminator and Region conversion
  feeds `ArrayLen`, with verification and evaluator equality;
- Low SSA verifier probes for missing function/loop resets, returned region values,
  function-region resets inside loops, multiply-owned reset values, alias region/range/ownership
  violations, and evaluator freed `ArrayLen`/region-tag/export defects;
- symmetric `ownership_observable` probe across branch parameters, `Share` aliases and
  `PlanInput.calls` (callee `OwnershipUnique` taints caller argument and keeps `RcShare`),
  effect/defect proof joins across explicit `PlanInput.calls`, region storage-alias probes
  (region value stored in returned record, region->ref converted return, region->ref Share,
  borrowed alias after source `Drop`), a positive region roundtrip-conversion-in-loop verifier
  and materialiser test, a suspending-callee `Convention::Value` materialisation test, and a
  converted direct-call result-slot materialisation test; non-observable Region + Share plan
  materialising a Borrowed Alias; Region container-storage rejection agreed by planner and
  materialiser; Region source with `ArraySetCopy` returning the independent fresh copy; and
  undirected consume-alias equivalence (conversion dropped then source used, branch parameter
  alias dropped then parameter used) plus branch-argument result-slot roundtrip conversion;
  Region with dropped Share planning `RcShare` and materialising balanced Share/Drop; Region
  value flowing through an `Owned` block parameter; and rejecting a `ReprConvert` that retags a
  scoped region id (with evaluator defect confirmation); rejecting a `ReprConvert` that
  introduces a scoped `Function` or `LoopIteration` region on an owning extraction result
  (shared-owner repro, new-region and no-explicit-share variants, `Alias`/box-conversion/`Share`
  intermediate sources) or an `ArraySetUnique` result that introduces a scoped region not
  carried by its array operand, while a `ReprConvert` introducing a scoped region on a unique
  fresh allocation still verifies and evaluates; a non-region non-owning extraction view stored
  into a record or array slot verifies and evaluates with the slot retaining the underlying
  array after the inner token is dropped and the source container slot is overwritten by
  `ArraySetUnique`;
- nested `Array[Array[Int]]` region-extraction probes: a fresh outer array planned as a function
  region with `ArrayGetProven` and a read-only `Share`/`ArrayLen`, and the same shape planned as
  a loop-iteration region with `ArrayGet` and `ArrayLen`, both materialise, verify as Low SSA
  and match the source evaluator outcome with region resets; an extracted `Shared` element
  returned across an outer function-region reset verifies and evaluates to the live inner array
  (the independent owning view is not freed by the outer reset), while region container storage
  rejection remains covered; a forged scoped region fact on the extracted result with `Unique`
  ownership is rejected;
- extraction ownership probes: `Borrowed` and absent-ownership extraction results for all four
  operations (`ArrayGet`, `ArrayGetProven`, `RecordGet`, `EnumField`) from function- and
  loop-iteration-region containers are rejected with `InvalidRegionReset` whether used locally
  or returned, including mixed owning and non-owning extraction from the same container, an
  independent `Shared` owner outside the region, branch-parameter forwarding and two regions
  sharing an element; owning `Shared`/`Owned`/`Unique` extraction results for all four
  operations survive function and loop resets and evaluate to the live inner array (including
  the independent owner and two-region cases); a non-region container with a non-owning
  extraction result permits local uses before consumption and `Alias`/branch forwarding, rejects
  uses and returns after `Drop` or `ArraySetUnique` with `UseAfterConsume`, and evaluator probes
  confirm owning extraction retains nested references while non-owning extraction leaves owner
  counts unchanged, and storing a non-owning view in a container slot retains a reference to the
  underlying array; stored and aliased non-owning views from region containers are rejected
  with the region rule isolated from alias fact errors.

`crates/emela-driver/tests/ir_fact_plan.rs` lowers and plans the real benchmark hot functions:
fannkuch-redux `run`, `next`, `count_flips`, `flip`, `shift`, `refill` and n-body `planets`,
`offset_momentum`, `energy$outer`, `attract`, `positions`, `velocities`, `simulate`. Every
plan verifies. The test derives metadata with `derive_core_function_metadata`, checks deterministic
`analyze_function` proofs, materialises every plan with `materialize_function`, verifies every
materialised function, and compares source, plan-translation and materialised Low SSA traces and
outcomes. The expected materialised trace is computed from the source trace by removing exactly
the drop occurrences assigned to a plan-elided release point using per-value release-point
occurrence order (not by retaining every drop of a value with any preserved point); repeated
occurrences reuse the last flag for loop executions. Observations, defects, failures and their
order must match exactly. The mapping uses static release-point order per value; the drivers in
this test do not mix preserved and elided points for the same value across unordered branches. The materialised benchmark functions evaluate to fannkuch `(11, 7)` at
`n = 5` and n-body initial, one-iteration and two-iteration energy bits
`0xbfc5a441459acfc8`, `0xbfc5a43f830e2430` and `0xbfc5a43dbe5b5e1a`. The test asserts zero static
RC duplicate/release operations in the loop bodies of the real lowered n-body functions
`planets`, `offset_momentum`, `energy$outer`, `attract` and `positions`; the materialised
loop-block RC/drop instruction count equals the plan count for every function. It also asserts
948 dynamic `Share` executions for materialised fannkuch `run` at `n = 5` (source and materialised
outcomes and traces match).
Honest residual counts after the ownership-observation guard: all real fannkuch/n-body functions
plan `Region` 0 because their array functions contain `OwnershipUnique`/COW probes, so
materialised conversions and region resets are 0 in these real functions. Fannkuch `run` keeps 6
static `RcShare`/`Share` instructions (8 loop-block fallback operations), 0 releases and 948
dynamic Share executions at `n = 5`; `next`/`count_flips`/`flip`/`shift`/`refill` keep 3/1/1/1/1
static Share instructions and 1/1/0/0/0 loop-block fallback operations. N-body
`planets`/`offset_momentum`/`energy$outer`/`attract`/`positions` have zero static loop RC/drop
operations, but the materialised functions still contain fallback RC operations outside loops
(`offset_momentum` 0, `energy$outer` 0, `attract` 1, `positions` 1, `velocities` 2 and `simulate`
4 static `Share` instructions; `energy$outer` has one materialised `Alias`), so this is not a
claim that the whole functions are RC-free. The shared-free analysis proves two derived join
parameters unique in `offset_momentum` (four unique values total, one RC fallback), four static
shared-free values in `attract`, one in `planets`; static `Unique` values with `Share`/alias flow
in the other functions are not claimed shared-free, and fannkuch `Share`/COW sharing remains a
conservative fallback.

## 8. Remaining integration work

The foundation deliberately does not change the default pipeline. The real analyses and the
verified Low SSA materialisation are implemented above, an explicit native C emission path for
the materialised Low SSA is implemented in `emela-codegen-c::low` and recorded in
[`ir-fact-preserving-low-ssa-c.md`](ir-fact-preserving-low-ssa-c.md), and an explicit opt-in
driver boundary in `emela_driver::fact_pipeline` lowers/plans/materialises/emits supported
monomorphic Core functions, reports per-function residual counts and falls back to the existing
native compiler for whole-program entries; it is recorded in
[`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md). Remaining work:

- Replace the default pipeline in a controlled integration: the explicit driver boundary is not
  used by default `emela run`/`CoreC`; connect the materialised Low SSA functions and `DirectCall`
  operations to the default Core/LIR/codegen path, keep the fallback until whole-program
  differential checks pass, and only then remove old passes. WASM/JS lowering and the remaining
  language features (effects, handlers, closures, host boundaries, error construction) are still
  outside both the evaluator slice and the C path.
- Call ownership contract: the shared-heap contract is finalized and differentially tested for
  `Value`/`Borrowed`/`Region`/`Unique` and value-copy `ReferenceCounted`/`Deopt` boundaries in
  [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md). A target
  reference-count ABI without copies for fallback calls, real callbacks/host boundaries and
  cross-target (WASM/JS) call lowerings remain future work.
- Model real finalizer/`with` release callbacks and host call boundaries; the C path preserves
  and tests ordered `Observe(WithRelease)`/`Drop` trace events (including through the explicit
  driver boundary) but does not execute callbacks, and the reference evaluator likewise only
  records order.
- Replace `Share` aliases/RC fallback only when a stronger proof establishes shared-free
  semantics; keep explicit COW/guard fallbacks for unproven shared arrays such as the real
  fannkuch arrays. The current Low SSA region verifier is a structural CFG/fact check (not a
  runtime reachability proof) and the materialiser keeps source contract facts with explicit
  roundtrip conversions; evidence/closure/host call models and richer alias/region proofs remain
  open.
- Add proof-producing guard elimination (`ArrayGetProven` conversion) and translation validation
  for each materialised transformation; the current range/size analysis is sound but
  deliberately conservative for unbounded loops and unknown values.
- Extend the C path's canonical value layout if target work needs real boxed/ref/region storage
  for non-array values (currently `ReprConvert` is an explicit value-preserving conversion and
  region tag boundary), and add per-shape cost measurements so the planning cost model can be
  calibrated; the current costs are deterministic policy units, not measured native costs.
