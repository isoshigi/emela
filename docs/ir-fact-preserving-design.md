# Fact-preserving SSA IR: foundation design

Status: design record and implemented foundation. The crate is `crates/emela-ir`
(`cargo test -p emela-ir`). It is not connected to the compiler pipeline, does not change
Emela observable behaviour, and does not add or change anything in `spec/`. A separate
monomorphic Core lowering slice for the fannkuch/n-body hot functions now lives in
`crates/emela-ir/src/from_core.rs` and is documented in
[`ir-fact-preserving-core-lowering.md`](ir-fact-preserving-core-lowering.md). A Plan IR and
memory-strategy planner foundation lives in `crates/emela-ir/src/plan/` and is documented in
[`ir-fact-preserving-plan.md`](ir-fact-preserving-plan.md); an explicit non-default C emission
path for its verified Low SSA is in `emela-codegen-c::low` and documented in
[`ir-fact-preserving-low-ssa-c.md`](ir-fact-preserving-low-ssa-c.md), with an explicit opt-in
driver boundary in `emela_driver::fact_pipeline` documented in
[`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md). The rest of the
Core / Shape layers and default pipeline integration are not implemented there.

This record states the concrete vocabulary and rules of the foundation. The existing
optimisation architecture is in [`optimization.md`](optimization.md).

## 1. Invariant

An analysis result is not a side table that a later pass may forget. The facts a pass needs are
attached to values, and a transformation that replaces or rewrites a value must state, for every
fact it touches, whether the fact is kept, killed or derived. The verifier rejects a missing
statement.

A transformation states three things:

1. **Preserved semantics**: evaluation order, effect order and count, defect order, Float bits,
   `with` release order, failure edges, and suspension points. All seven obligations must be
   claimed; a false obligation is rejected rather than treated as a weaker rewrite.
2. **Fact transition**: keep, kill, or derive for every fact present on the replaced value, with
   a reason for a kill and sources plus a rule for a derive. No fact present on the old value may
   disappear without a transition.
3. **Fallback**: what happens when the proof does not hold. Every contract states a fallback;
   omitting it is a verifier error.

The rule for all layers is: lowering may reduce abstraction, but it may not silently erase a
fact. If a fact is no longer used, it is killed with a reason; if the lower layer cannot represent
it, the boundary mapping states the kill rather than dropping the annotation.

## 2. Fact kinds

A fact is either present with a value in its domain or absent. Absence means "not established"
(unknown), never the negation of the proposition. An empty row is different from an absent row:
`None` is unknown and `Some(Row::pure())` is a proof that the category does not occur.

`Facts` in `emela_ir::facts` carries:

| Kind | Domain | Meaning | Presence |
|---|---|---|---|
| Type | `Int`, `Bool`, `Float`, `String`, `Array[T]`, `Record[T...]`, `Sum[[T...]...]`, `Error` | Core type of the value. A `Sum` is a tagged enum type; a single-variant enum is lowered to `Record`. | Always present. |
| Representation | `Scalar(i32 \| f64)`, `InlineAggregate`, `Box`, `Ref`, `Region` | How the value is held by the lowered program. | Always present; must be compatible with Type. |
| Ownership | `Owned`, `Borrowed`, `Unique`, `Shared` | Ownership relation to the value's storage or references: owning token (unproven uniqueness is not claimed), read-only view owning nothing, sole owning token, or one of several owning references. | Optional. |
| Region | `RegionId` into the function's region table; regions have `Function`, `LoopIteration`, `Static`, `Heap`, or `Host` kind and a name | Storage lifetime or domain the value belongs to. | Optional; the referenced region must exist. |
| Range | inclusive `lo..=hi` over `Int` (`i128` storage, checked against `i32`) | Every runtime value of the integer lies in the interval. | Optional; only on `Int`, `lo <= hi`, within `i32`. |
| Size relationship | `SizeFact { relation, other }`, where `relation` is `Equal`, `AtMost`, `AtLeast` or `LessThan`, and `other` is a constant length, `Length(ValueId)`, or `Int(ValueId)` | How the length/size of the carrying value relates to another length term or integer ghost/loop bound. | Optional list; only on `String`, `Array`, or `Record`. |
| Element layout | `ArrayElementLayout`: `Word` (one scalar or reference word per element) or `InlineAggregate { fields: Vec<Repr> }` (record fields stored inline in field order) | How the elements of an array value are laid out. The inline field list must match the record element's field count and each field representation must be compatible with its field type. | Optional; only on `Array` types. |
| Effects | `Option<Row>` of `EffectAtom`: `ReadMemory`, `WriteMemory`, `Allocate`, `Free`, `HostCall`, `Output`, `Suspend` | Read/write/external effects that may occur. The empty present row is proven pure for effects. | Optional. A defect atom in this row is a verifier error. |
| Defects | `Option<Row>` of `DefectKind`: `DivideByZero`, `IndexOutOfBounds`, `OwnershipViolation`, `AssertFailed`, `HostException`, `Panic` | Failures that may be raised as defects. The empty present row is proven free of defects. | Optional. An effect atom in this row is a verifier error. |
| Provenance | `Parameter`, `Instruction`, `Derived { rule, sources }` | Origin of the value: a function or block parameter, the defining instruction, or a named derivation from other values. | Always present; rule and sources are checked according to the value's definition. |

The type/representation compatibility rule is: `Scalar(i32)` for `Int` and `Bool`;
`Scalar(f64)` for `Float`; `InlineAggregate` for `Record`; `Box`, `Ref` and `Region` may hold any
type. Other combinations are rejected as a fact-integrity error.

Effects and defects are separate facts for a reason: "the operation has no memory effect" and
"the operation cannot raise a defect" are different claims and are preserved by different
obligations. Defect order is observable (the first defect wins), while counts and order of
effects are preserved independently. The verifier explicitly checks both row directions, so a
malformed row cannot hide a defect inside effects.

## 3. Keep, kill and derive

A fact transition is one entry in a rewrite contract:

- `Keep`: the replacement carries the same fact. The verifier requires equality between the old
  fact and the replacement's fact. Type and Representation must be kept by a value replacement;
  changing representation is an explicit `ReprConvert` instruction, not a value replacement.
- `Kill { reason }`: the fact is deliberately not carried. The reason must be non-empty. Killing a
  fact that is not present on the replaced value is rejected.
- `Derive { fact, sources, rule }`: the replacement carries `fact`, and that fact equals the
  replacement's fact of that kind. `rule` must be non-empty and `sources` non-empty; every source
  must exist and must not be the replacement value itself. Provenance facts that name sources
  are additionally checked for availability at the value's definition.

Completeness is checked against the facts present on the replaced value. Every present fact needs
one transition; a missing entry is reported as `SilentFactLoss` and is the mechanical form of the
no-silent-drop rule. A duplicate entry for one kind is rejected. A Derive entry may introduce a
fact that the old value did not have; Keep and Kill on an absent fact are rejected.

Per-kind rules when a value is replaced or rewritten:

- **Type**: Keep only. A different type is a different computation, not a replacement of this
  value. Sum types `Type::Sum` are part of the type domain; single-variant Core enums lower to
  `Type::Record`, multi-variant enums to `Type::Sum`.
- **Representation**: Keep only in a value replacement. Box/unbox/inline/ref/region changes are
  explicit conversion nodes. A conversion result has the same Type, a different Representation,
  and `Derived` provenance naming its input. A conversion preserves Ownership, Range, Size
  relationships, Element layout, Effects row and Defects row exactly as they are on its input;
  it may only change the representation selected by its conversion kind and change the Region
  under the scoped-region rules below (preserve the region, drop it on a region-to-absence
  conversion, or introduce it on a conversion of a uniquely owned fresh allocation result).
- **Ownership**: Keep if the replacement has the same ownership fact. Kill with the reason why
  the claim no longer applies. Derive when a proof establishes a new relation (for example an
  ownership-taking operation produces a `Unique` token, or a view becomes `Borrowed`). A
  replacement that changes ownership must not silently Keep it. A `ReprConvert` does not change
  Ownership: the result must carry the input's ownership fact exactly, so a conversion cannot
  strengthen a shared token into a unique one or hide a weakening before another instruction.
- **Region**: Keep only if the same `RegionId` is present. A region fact is killed when storage is
  no longer tied to that region, and derived when an allocation, copy or conversion places the
  result in a known region. A conversion or array store result may introduce a scoped (`Function`
  or `LoopIteration`) region fact only on a uniquely owned fresh allocation result (or preserve
  the same region already carried by the input); it cannot place an independently owned
  extracted, shared, aliased or converted object in a scoped region. Every referenced region must
  exist.
- **Range**: Keep only for the identical interval. A narrower or otherwise changed interval is
  derived from its proof sources (guard, arithmetic rule, loop induction); shifting, wrapping or
  unknown arithmetic kills the old range. The verifier checks the transition structure, not
  the arithmetic proof itself.
- **Size relationship**: Keep for the same relation and terms. Derive from array/string
  construction, a guard that establishes a length relation, or a layout plan. Kill when a layout
  change, reallocation or removed term invalidates the relation. Every non-constant term must be
  an available value of the right type.
- **Element layout**: Keep for the same layout (same word/inline choice and field
  representations). Derive from array construction or a layout plan; kill with a reason when an
  array representation or element layout changes. A claimed inline layout must match the record
  element's field count and field types.
- **Effects row**: Keep for an equal row. Derive a row (for example a proven-pure row or a union
  of source rows) with its proof rule; kill only with an explicit reason. A defect atom may
  never appear in this row.
- **Defect row**: Keep for an equal row, independently of effects. Derive a new row (for example
  an empty row when a dominating explicit guard proves the guarded operation safe) from the
  guard proof and the operation's contract; kill only with an explicit reason. Effect atoms may
  never appear in this row. Preserving first-defect position also requires the preserved
  `defect_order` obligation and observation ordering.
- **Provenance**: Keep only for identical provenance. A transformed value normally derives new
  provenance whose `sources` include the old value (and proof inputs) and whose rule names the
  transformation; the replacement's provenance must match the derived fact. Killing provenance is
  allowed only when the replacement has an independent origin, and provenance itself is still
  always present and checked.

A rewrite is recorded in the function as `RewriteRecord { from, to, old_facts, contract }`.
`replace_value` validates the contract and then verifies the complete candidate function on a
clone before committing, so a failed rewrite leaves the original function unchanged. The
candidate check rejects a replacement that is undefined or does not dominate every rewritten
use, and rejects rewrites that make the replacement's defining instruction use the replacement
itself. On success, uses of `from` become `to` in instruction operands, branch arguments, and
fact references of values that are not rewrite endpoints; the replaced value's own fact
snapshot, the replacement's facts, and the facts of every earlier rewrite endpoint stay
untouched so chained rewrites keep their snapshots valid. The old definition remains in its
reachable block as dead code and the record is appended. The verifier checks the snapshot
against the old value, checks the contract, and then checks the whole resulting function.

## 4. Minimal SSA IR specification

The crate defines one-function modules. Values are arena-allocated `ValueData { hint, facts }`;
blocks are arena-allocated `Block { name, params, insts, term }`. A function has parameters, a
return type, an entry block, a region table, and rewrite records.

### 4.1 Values, definitions and control flow

- A value has exactly one definition: a function parameter, a block parameter, or an instruction
  result. An allocated value with no definition is an error; two definitions of one value are an
  error.
- Control flow is explicit. Blocks end in one of `Br`, `CondBr`, `Guard`, `Defect`, `Fail`,
  `Return`, or `Unreachable`. Missing terminators and unreachable blocks are errors. Dead values
  and dead instructions inside reachable blocks are allowed (a value rewrite leaves its old
  definition in place); unreachable blocks must be removed by canonicalisation before
  verification.
- The entry block must have no parameters, because function entry supplies no branch arguments.
- Branches carry argument values matched against the target block's parameters in count, type and
  representation. The argument and parameter types and representations must be equal on every
  incoming edge. The remaining facts on a block parameter must be implied by the facts of every
  incoming argument:
  - absence of a parameter fact is weakening to unknown; an argument without a fact cannot
    create a parameter fact;
  - ownership is equal, except that `Unique` or `Shared` may be weakened to `Owned`;
  - a claimed parameter region must equal the argument's region;
  - a claimed parameter range must contain the argument's range;
  - every claimed parameter size fact, after substituting the target block's parameters by that
    edge's arguments, must appear unchanged in the argument's size facts;
  - a claimed parameter element layout must equal the argument's element layout;
  - a claimed parameter effects or defects row requires the argument to have that row, and the
    parameter row must be a superset of the argument's row.
  A block parameter's provenance is `Parameter` (the block-entry origin); incoming provenance is
  not copied. Strengthening, contradiction or fact creation on any edge is `FactFlow`. These
  rules apply to loop headers and backedges as to any other edge: a loop-carried array can keep
  its size, element layout, ownership and region when every entry and back-edge argument implies
  the header parameter facts.
- Uses must be dominated by their definition. Function parameters are available everywhere;
  block parameters at entry to their block and dominated blocks; instruction results after the
  instruction in the same block and in dominated blocks. Branch arguments are evaluated at the end
  of the branching block. Instructions are ordered; using a later instruction's result or a value
  from a non-dominating sibling block is `UseNotDominated`.
- Facts may refer to other values through size terms and provenance sources; those references
  are checked for existence, type, self-reference and availability at the fact's definition point.

### 4.2 Total instructions and explicit partiality

Instructions are total computations, observation events, or conversions:

- `Const`, total `Binary` (`Add`, `Sub`, `Mul`, `And`, `Or`, `Eq`, `Lt`, `Le`), total `Unary`
  (`Neg`, `Not`), and `ArrayLen`. `ArrayLen` reads the length of an `Array` or a `String`; its
  operand must have type `Array` or `String` and representation `Ref` or `Region`, and its
  result is `Int` with `Scalar(i32)`.
- Scalar operands have explicit representations: the Int/Bool arithmetic and unary instruction
  operands, array indices and guard conditions are `Int` or `Bool` with `Scalar(i32)`. Float
  values use `Scalar(f64)` and have their own `FloatBinary` and `Sqrt` instructions (below). A
  boxed or otherwise converted operand is rejected with `ReprMismatch`; the program must use an
  explicit `ReprConvert`. The array operand of `ArrayGet` must be an `Array` with
  representation `Ref` or `Region`, and its index and guard are scalar `Int`/`Bool`.
- `ArrayGet { array, index, guard }` is the only partial-shaped read in this fragment. Its guard
  must be a scalar `Bool` value that is the condition of a `Guard` terminator whose block
  strictly dominates the read block, whose pass target dominates the read block, and whose fail
  branch target cannot reach the read block in the CFG (including reachability through loops).
  There is no hidden failure in an instruction; a failed check is an explicit branch to a block
  ending in `Defect` (or `Fail`). Integer division is absent from the total instruction set;
  `BinaryOp::Rem` is accepted only with a nonzero constant divisor other than `-1`, so it cannot
  divide by zero or overflow and is total for that form. A guarded division is expressed with a
  guard and the corresponding total contract when that contract exists, never as an implicitly
  failing instruction.
- `Terminator::Guard` has a condition, a `pass` branch and a `fail` branch. Both branches are
  required; missing either is `MissingGuardBranch`. `Defect` and `Fail` terminate a path and
  carry their order token. A `Defect` also carries a `DefectMessage`: none, a static string, a
  `String` value evaluated on the defect path, or the structured `Array.set` index/size pair.
  The verifier checks that message value operands are dominated and typed (`String` for a
  value message and scalar `Int` for the structured pair), and the consume dataflow and value
  rewrites include those operands.
- `ReprConvert { value, to, kind }` converts one value to a different representation with
  `kind` in `Box` (any non-box source to `Box`), `Unbox` (`Box` source to a non-box target),
  `Inline` (any non-inline source to `InlineAggregate`), `ToRef` (any non-ref source to `Ref`),
  or `ToRegion` (any non-region source to `Region`). The source and result types agree, the
  target representation differs from the source, the conversion kind agrees with the
  target/source, and the result's provenance is `Derived` naming the input. A conversion is a
  value-preserving representation change: Ownership, Range, Size relationships, Element layout,
  Effects row and Defects row on the result must equal the input's facts exactly (including
  absent facts), with no strengthening or weakening of those facts. The Region may stay the
  same, be dropped when a region value converts to another representation, or be introduced
  under the scoped-region rules; introducing a scoped region fact on the result is accepted
  only when the input already carries the same region or is a uniquely owned fresh allocation
  result, and changing an existing scoped region id is rejected with `InvalidRegionReset`. Type
  and Representation facts are not freely rewritten through `replace_value`; conversion is the
  explicit operation.
- The hot-loop extension adds the vocabulary needed by the hot-loop slices: strict IEEE-754 `FloatBinary`
  (`Add`, `Sub`, `Mul`, `Div`, comparisons), `FloatNeg` (sign-bit negation without arithmetic
  reassociation) and pure external `Sqrt` (no reassociation, contraction or reordering; `Eq` is
  false and `Ne` true for NaN; `-0.0` keeps its sign bit); `RecordNew` and `RecordGet` for
  records with `InlineAggregate` or boxed/reference representations; `Type::Sum` with `EnumNew`,
  `EnumTag` and `EnumField` for tagged enums; `Share` for duplicating an array owning token
  without copying elements; `ArrayRepeat` and `ArrayFromList` for shape-specialised allocation;
  `ArrayGetProven` for a read proved by an index range fact and an array size fact;
  `ArraySetUnique` and `ArraySetCopy` for the explicit in-place and copy-on-write branches
  (each with an explicit bounds guard and, for the unique arm, a static `Unique` fact or a
  dominating uniqueness guard whose value is the `OwnershipUnique` result for the same array);
  `OwnershipUnique` for the run-time uniqueness probe; `StringAppend`; and `Drop` for releasing
  an owning token. Element layout facts validate against record field types; allocations
  require an element layout and matching length fact (`ArrayRepeat`/`ArrayFromList`), stores
  preserve the source layout and size facts, and array reads and writes check the element
  representation against the layout. `Share` requires its source to carry an owning ownership
  fact (`Owned`, `Unique` or `Shared`) and its result to preserve the source element layout and
  size facts. Reading an array out of a record, sum or array yields a `Shared` owning fact and
  the reference evaluator retains the nested array reference; every container field or element
  slot written by a constructor, allocation, repeat, store or copy retains the nested array
  references of its value, including duplicate aggregate references, and overwriting a slot
  releases that old slot's nested references. A bounds guard is checked for existence, dominance and
  fail-branch reachability; its Boolean formula is trusted annotation, not formula-checked.
- Primitive contracts are centralised in `emela_ir::contracts` (`CONTRACTS`,
  `ContractId`, `ContractSpec`, `contract`, `contract_for_op`). Each contract states semantics,
  effects, defects, guard kinds, consumed arguments and result ownership, and target-lowering
  notes. The verifier enforces the machine-readable fields: result ownership; an explicit
  effects row on result-bearing contract instructions that contains the contract effects; any
  claimed result defect must belong to the contract defect set; guard checks are dispatched
  from `spec.guards`; and consumed operands must carry an owning fact. `semantics` and
  `lowering` are normative documentation for transformations, the evaluator and targets, not
  statements proved by the structural verifier; `Drop` has no result facts and is enforced
  through its contract, consume check and evaluator count. Contract entries cover `alloc`,
  `drop`, `array_size`, `array_get`, `array_set` (unique and copy branches), `string_append`,
  the Float operations, `float_neg`, `sqrt`, `share`, record construction/field read, enum
  construction/tag/field and the uniqueness probe. `DefectKind::Panic` covers Core
  `panic`/`todo` defects and the recognized bounds-check fail branch.
- A lightweight ownership/consume check runs a forward possibly-consumed dataflow over the
  CFG: `ArraySetUnique` consumes its array token and `Drop` consumes its operand; any use
  after consumption on a path is rejected. The dataflow resets on SSA definitions and block
  parameters (a loop backedge may bind a fresh token), so it is sound for the fragment but
  conservative across loops. It checks token use, not reference counts or aliasing soundness.

### 4.3 Observation events and order tokens

Observable points are explicit:

- `Observe(Event)` with `EventKind` (`Effect`, `WithRelease`, `Suspend`, `HostCall`), an
  `OrderToken`, and optional detail. It has no result.
- `Defect` and `Fail` terminators also carry an `OrderToken`, because the first defect and a
  failing path are observable.

Every order token in a function must be unique. Within a block, the tokens of observation events
in instruction order and of a defect/fail terminator must be strictly increasing. Across blocks,
take the CFG edges except back edges whose target dominates their source. For any two blocks A
and B where B is reachable from A through such non-back edges, every token in A must be less
than every token in B; this is checked over the transitive closure, so an empty intermediate
block cannot hide an inversion. A back edge starts the next iteration and resets the token
sequence: a loop header's tokens precede tokens in the loop body, and the body may return to
the header tokens on the next iteration. Mutually exclusive branches have no order constraint
until they merge, and at a merge the merged block's tokens must follow every reachable branch's
tokens. A non-back cycle carrying tokens cannot satisfy a strict order and is rejected.

Pure instructions may be moved only if no observation event, defect or fail point is crossed,
and the rewrite contract still states the preserved semantics. Tokens are attached to
`Defect` and `Fail` terminators as well as `Observe` events, so defect and failure order is
checked in the same sequence as effects, releases, suspensions and host calls.

### 4.4 Regions, ownership and provenance

Region facts refer to the function's region table; unknown regions are errors. Ownership facts
and region facts are independent facts on values and follow the keep/kill/derive and branch-flow
rules above; the verifier checks their structural well-formedness, not reference counts,
aliasing or ownership balance. Provenance is mandatory: parameters have `Parameter`; instruction
results have `Instruction` or a valid `Derived` naming available sources; representation
conversions require `Derived` and must name the conversion input. The verifier checks provenance
shape, non-empty rules, source existence, self-reference and availability. It does not prove the
semantic rule behind a `Derived` label; proving the rule and recording the proof belongs to the
transformation that creates the annotation.

## 5. Layer boundaries

The new IR is designed for the layer sequence in the planning record. The crate implements the
Low SSA fragment and the shared fact/contract vocabulary; the other layers are not wired.

| Layer | Responsibility | Facts authoritative or carried | What becomes explicit |
|---|---|---|---|
| Core IR | Pure equality rewrites, fusion, pre-monomorphisation simplification; ANF evaluation order | Type, Effects row, Defects row, Range and Size where analyses establish them, Provenance origin | Evaluation order; no representation or region policy yet |
| Shape IR | Monomorphisation, closure/evidence/value specialisation, ghost lengths and ranges, collection/loop-nest dialect | Refined Type, Size relationships and Ranges, Effects/Defects rows | Specialised shapes and ghost length relations; fallback forms for eager rewrites |
| Plan IR | Ownership, region, representation, calling convention and memory strategy; guards and per-site fallback; RC only where chosen | Ownership, Region, Representation, Provenance decision log, together with carried Type/rows/Range/Size | Explicit keep/kill/derive for decisions; guards and fallback paths; conversions to be materialised |
| Low SSA | Explicit CFG, memory operations, checks, observation events and order tokens; no hidden failure or hidden runtime meaning | Representation, Ownership, Region, Effects/Defects rows, Range, Size and Provenance needed by lowering and backends | Blocks and terminators, Guard/Defect/Fail, Observation events, ReprConvert, regions and rewrite records |

At every boundary the mapping states, for each fact present on the upper value, whether the lower
value keeps it, kills it with a reason, or derives a lower fact from it. A lower layer may omit a
fact only when its typed value representation has no slot for it (a typed kill); it may not leave
the fact unmentioned. The crate is the Low SSA contract plus the shared vocabulary that the
boundary mappings will use; it does not implement Core/Shape conversion. The Plan IR foundation
in `crates/emela-ir/src/plan/` sits above this vocabulary and records ownership, region,
representation, calling-convention and memory-strategy decisions with a keep/kill/derive decision
log, guards/fallbacks and release points. Its proof analysis derives planner facts from lowered
functions and Core shapes (including direct-call effect/defect joins and conservative unknown
constraints, shared-free uniqueness flow, and nested type obligations), derives a static
pure-data ownership plan for pure-data loop kernels (`ownership.rs`: explicit entry/operand/
extraction copies, `Share` moves/copies and static resolution of `OwnershipUnique` COW probes),
and its verified materialisation emits Low SSA with explicit `ReprConvert`, `Alias`, `Drop`,
`Share`, `Observe`, `RegionReset`, `DirectCall`, `Move` and `CopyValue` operations; static plans
set `Function.static_pure_data` so evaluator/C semantics skip nested retains/releases and owner
counts while executing explicit copies/moves; static in-place stores use the owner-count-free
slot helper while non-static stores keep the runtime owner-count check. Static `ArraySetCopy`
omits the overwritten slot from its deep copy in both the evaluator and a generated C skip-copy
helper. The Low SSA verifier
checks static-mode invariants (no reachable `Share`/`Drop`/ownership probe/uniqueness guard,
region reset, representation conversion, alias, string append or `Fail` terminator, exact
`Move` ownership, representation, effects and defects preservation, and
well-formed `Move`/`CopyValue` facts) in addition to strict scoped-region lifetimes across
storage aliases
(allowing `Unique` owners, forwarding SSA block parameters/conversions and non-owning
`Borrowed` alias views while owning `Shared`/`Owned`/`Unique` extraction results remain
independent and scoped-region containers require owning extraction results, rejecting region
retagging and scoped-region introduction on extracted, shared, aliased or converted values,
and treating fresh `ArraySetCopy` results independently), undirected
`Alias`/`ReprConvert` consumption equivalence, borrowed-view container lifetime in the consume
dataflow for non-region extraction results (including `Alias`, `ReprConvert` and
branch-parameter forwarding, with container slots retaining stored values), and non-owning alias
fact preservation; the reference evaluator rejects freed-object reads, exports and scoped-region
tagging of multiply-owned objects, and retains nested references only for owning heap extraction
results while container slots always retain stored values.
It is not yet wired into Core/LIR/codegen. Its vocabulary, cost model, proofs, materialisation
boundary and remaining integration work are in
[`ir-fact-preserving-plan.md`](ir-fact-preserving-plan.md).

## 6. Verifier checks, tests, and deliberate limits

The verifier in `emela_ir::verify` collects all errors instead of stopping at the first. It
reports an error kind, the function, the block when applicable, and a message naming the value
or block involved. Its checks are:

- CFG and SSA: entry and target blocks exist, the entry block has no parameters, every block
  has a terminator, every block is reachable, every value has one definition, definitions are
  unique, and every use is dominated. Branch argument counts, types and representations match
  block parameters, and argument facts imply parameter facts on every incoming edge
  (weakening allowed, strengthening and fact creation rejected).
- Instruction typing: constants, total arithmetic, `ArrayLen`, `ArrayGet`, `ReprConvert` and
  `Observe` have the required operands and result presence; scalar operands and conditions
  have scalar representations; `ArrayLen` array/string operands and `ArrayGet` array operands
  have `Ref` or `Region`; return and fail values have the expected types; `ArrayGet` has a valid
  dominating guard proof whose fail branch cannot reach the read.
- Fact integrity: type/representation compatibility, existing region, valid `Int` range, sized
  subject and well-typed available terms for size facts, row separation in both directions, and
  provenance rules (parameter/instruction origin, derived rules and sources, conversion
  provenance).
- Guards and observation order: guard pass and fail branches are present; order tokens are
  unique in the function, strictly increasing within a block, and ordered across blocks along
  non-back CFG paths. A guard proof does not accept a read when the fail branch can reach it
  without re-entering the guard block (re-entering the guard re-evaluates its condition), so a
  fail path rejoining the pass path is rejected.
- Contracts and ownership: instruction results carry the contract's required ownership and an
  explicit effects row including the contract's may-effects; a claimed defect belongs to the
  contract's defect set; guard checks are dispatched from the contract's declared guards
  (including uniqueness guard derivation from `OwnershipUnique`); consumed arguments carry an
  owning fact; `Share` requires an owning source fact and preserved element layout and size
  facts; `Drop` and `ArraySetUnique` uses follow the consume dataflow; `ArrayGetProven` has a
  valid range/size fact proof with checked arithmetic; allocations and stores have the
  required shape facts; element layouts validate against element types, operands and results;
  record and Float operands have the expected types and scalar representations; defect
  message operands are dominated and typed.
- Rewrite records: non-empty rule, explicit fallback, complete preserved-semantics claim, valid
  values and matching `old_facts` snapshot, no duplicate transition, no silent fact loss, equal
  facts for Keep, non-empty reason for Kill, matching fact/sources/rule for Derive, Type and
  Representation kept, and no Keep/Kill of an absent fact. `replace_value` validates the
  contract and the complete candidate function on a clone before committing, rejecting
  dominance, self-dependency and undefined-value failures and preserving earlier snapshots and
  rewrite-endpoint facts across chained rewrites.

`crates/emela-ir/tests/hot_loops.rs` tests the hot-loop vocabulary (including the added
`FloatNeg`, constant `Rem`, `Share`, `Sum`/enum and `Panic` cases), contracts, interpreter,
loop-carried facts, element layout, consume balance, fannkuch/n-body models and pre/post guard
removal; the details and recorded counts are in
[`ir-fact-preserving-hot-loops.md`](ir-fact-preserving-hot-loops.md).
`crates/emela-ir/tests/from_core.rs` unit-tests the monomorphic Core lowering API, including
recursive nested patterns, nested array ownership, defect messages, nested non-recursive calls,
external `sqrt` validation, and structured recursion/unsupported-feature errors, and
`crates/emela-driver/tests/ir_fact_core_lowering.rs` performs the real benchmark differential
checks; both are described in
[`ir-fact-preserving-core-lowering.md`](ir-fact-preserving-core-lowering.md).
`crates/emela-ir/tests/plan.rs` unit-tests the Plan IR planner, verifier, static pure-data
ownership plan, reference translation
and deterministic reports, and `crates/emela-driver/tests/ir_fact_plan.rs` plans the real lowered
benchmark functions and compares planned-translation evaluation with the reference evaluator;
both are described in [`ir-fact-preserving-plan.md`](ir-fact-preserving-plan.md).

The integration tests in `crates/emela-ir/tests/foundation.rs` cover an accepted program with
explicit guard/defect, observation events, conversions, regions, ownership, ranges and size
facts; an accepted value replacement using Keep, Kill and Derive; branch fact weakening and
strengthening for ownership, region, range, size, effects and defects on multiple incoming
edges; parameter substitution in size facts; guard fail-branch bypass; cross-block order and
loop back-edge reset; boxed scalar and array operands; `ArrayLen` on strings and invalid
operands; cross-block dominance; `Fail`/`Return` typing; size-term type and availability
failures; entry block parameters; chained rewrites and fact-reference replacement; rewrite
dominance, self-dependency and undefined-target rejection; kill of an absent fact; and the
earlier negative cases for missing terminator, unreachable block, undefined value, duplicate
definition, use before definition, branch arity/type mismatch, wrong guard condition, missing
guard branch, missing guard proof, wrong provenance, fact-integrity violations, unknown region,
defect mixed into effects, effect mixed into defects, duplicate and out-of-order observation
tokens, an event with a result, conversion-kind mismatch, silent fact loss, keep mismatch, kill
without reason, derive mismatch, derive without sources, keep of an absent fact, Type killed
instead of kept, duplicate transition, missing fallback, unsound semantics, empty rule, and
stale snapshot.

These tests pin the verifier's structural contract, not the full language semantics. In
particular the verifier is deliberately a structural checker:

- It does not prove arithmetic, effects, ownership or region soundness of an annotation.
  Ownership facts (`Owned`, `Borrowed`, `Unique`, `Shared`) are structural annotations only:
  they are checked for fact integrity and branch-flow implication, not for reference counts,
  aliasing or ownership balance. A `Derive` claim is accepted when its fact is present, its
  sources exist and the provenance shape is valid; the transformation must carry its own proof
  or rule.
- It checks one function only. Interprocedural contracts, call effects/defects and boundary
  mappings are later layers.
- Order-token checking is static over CFG reachability with dominance-defined back edges; it
  does not evaluate dynamic branch conditions or the number of loop iterations. A back edge
  resets to the loop header's token sequence, and a non-back cycle carrying tokens is rejected.
- The instruction set remains a small fragment: the hot-loop vocabulary adds strict Float,
  record, array allocation/get/set, ownership-probe, string-append and drop instructions and the
  primitive contract registry, but there are still no interprocedural calls, finalizer or
  `with` release semantics, handler/fiber operations or the full language type system. Dead
  values and instructions in reachable blocks are allowed, while unreachable blocks are rejected
  until canonicalisation removes them.
- A reference interpreter (`emela_ir::eval`) executes the fragment deterministically and counts
  operations by semantic category for the hot-loop models; its scope, runtime ownership model
  and limits are recorded in [`ir-fact-preserving-hot-loops.md`](ir-fact-preserving-hot-loops.md).
  The verifier remains structural: range, size, layout and ownership annotations are trusted
  facts, not proofs discharged by a solver or ownership checker.
- It does not implement optimization passes, Core/Shape/Plan IR boundaries, SMT or e-graph
  proofs or backend lowering. The primitive contract registry, reference evaluator and a
  monomorphic Core lowering slice for the benchmark hot functions are implemented in this
  crate; the lowering is a separate API and is not connected to the compiler pipeline. The
  residual measurement tooling lives in `benchmark/ir-measurement/` and is recorded in
  [`ir-fact-preserving-measurement.md`](ir-fact-preserving-measurement.md); what remains there
  is integrating the new IR facts, guards and rewrite records into measurement output and
  comparing real backend code. The semantics tests added with lowering are the real benchmark
  differential checks in `crates/emela-driver/tests/ir_fact_core_lowering.rs` (strict Float
  bits, outputs against the existing compiler path, explicit guards, fact provenance, residual
  counts); optimization-off vs optimized differential runs, `with` release checks and
  translation validation for each future transformation remain open.

## 7. Out of scope for the foundation

Deliberately not in this change:

- No change to `spec/`, `tools/spec`, language semantics, or runtime observable behaviour.
- No connection from the existing compiler pipeline to the new crate; `emela-core`, `emela-lir`
  and codegen behaviour are untouched. `emela-ir` reads monomorphic Core only through its
  separate lowering module and test API.
- No hot-loop optimization (bounds/COW check removal, unique arrays, aggregate arrays, fusion,
  specialization).
- No full Core / Shape IR implementation or automatic boundary mapping. Plan IR is implemented
  as a separate foundation layer with a verifier and reference translation, not yet applied to
  the pipeline or target lowering.
- No target call ABI/backend lowering for the plan vocabulary, finalizer/`with` callback
  execution semantics, ownership or region balance proof beyond the structural verifiers and
  reference evaluator, or effects/handler state machines. The Low SSA fragment has explicit
  `Alias`, `RegionReset`, `DirectCall`, `Move` and `CopyValue` operations with verifier and
  reference-evaluator semantics, plus the static pure-data ownership mode for pure-data loop
  kernels; `DirectCall` uses the shared-heap ownership/calling-convention contract recorded in
  [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md) (including
  convention-aware evaluator APIs and value-copy fallback boundaries). A separate non-default C
  emission path for verified materialised Low SSA exists in `emela-codegen-c::low`
  ([`ir-fact-preserving-low-ssa-c.md`](ir-fact-preserving-low-ssa-c.md)), reachable through the
  explicit opt-in driver boundary; default target codegen and default pipeline replacement remain
  future work.
- No replacement of existing analyses (`Values`, `ArrayElementForm`, `sizes`, `ranges`,
  ownership, effects) yet; their facts are the source vocabulary this design consolidates.
