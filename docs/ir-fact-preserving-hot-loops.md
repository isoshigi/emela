# Fact-preserving hot-loop extension: vocabulary, contracts, models and reference evaluator

Status: implemented in `crates/emela-ir` and covered by `crates/emela-ir/tests/hot_loops.rs`.
This document records the hot-loop extension inside the IR crate. A separate monomorphic Core
lowering slice using this vocabulary for the real benchmark hot functions is implemented in
`crates/emela-ir/src/from_core.rs` and recorded in
[`ir-fact-preserving-core-lowering.md`](ir-fact-preserving-core-lowering.md). A Plan IR and
memory-strategy planner foundation on top of these facts and hot-loop models is recorded in
[`ir-fact-preserving-plan.md`](ir-fact-preserving-plan.md); it does not replace the reference
models or wire into the default compiler pipeline yet. An explicit opt-in driver boundary and the
finalized shared-heap direct-call contract are recorded in
[`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md).

## 1. Scope

The hot-loop extension extends the foundation fact-preserving SSA fragment so the fannkuch and
n-body hot-loop slices can be expressed, verified and executed as reference models:

- strict IEEE-754 Float values, constants, arithmetic, sign-bit `FloatNeg`, comparisons and
  pure `sqrt`;
- tagged sums (`Type::Sum`) with `EnumNew`, `EnumTag` and `EnumField` for multi-variant enums;
  single-variant enums (such as n-body `Body`) lower to records;
- `Share` for duplicating an array owning token without copying elements, with source
  ownership and size-preservation checks;
- records (`RecordNew`, `RecordGet`) for the seven-field n-body `Body` and inline/boxed/ref
  representations;
- arrays with shape-specialised allocation (`ArrayRepeat`, `ArrayFromList`), `ArrayLen`,
  guarded `ArrayGet`, fact-proven `ArrayGetProven`, explicit guarded `ArraySetUnique` and
  `ArraySetCopy`, `OwnershipUnique`, `Share`, `StringAppend` and `Drop`;
- restricted Int remainder (`BinaryOp::Rem`, accepted only with a nonzero constant divisor
  other than `-1`) and explicit `Panic` defects;
- an array element layout fact (`ArrayElementLayout`) in the fact system, branch fact flow,
  rewrite contracts and verifier;
- a central primitive contract registry (`emela_ir::contracts`);
- a lightweight ownership/consume balance check;
- a deterministic reference evaluator (`emela_ir::eval`) with outcome reporting and operation
  counts by semantic category.

The new IR is still a single-function fragment. It does not add closures, irreducible loops,
finalizer/`with` callback semantics, handler/fiber state machines or backend lowering. The Plan
IR materialiser adds explicit Low SSA operations `Alias`, `RegionReset` and `DirectCall` with
verifier and reference-evaluator semantics (see
[`ir-fact-preserving-plan.md`](ir-fact-preserving-plan.md)); source lowering itself still emits
only the vocabulary above.

## 2. Vocabulary and invariants

### 2.1 Float

`InstOp::FloatBinary` performs `Add`, `Sub`, `Mul`, `Div`, `Eq`, `Ne`, `Lt`, `Le`, `Gt` and
`Ge` on `Float`/`Scalar(f64)` operands. `InstOp::FloatNeg` negates the IEEE-754 sign bit
(preserving NaN payload bits and `-0.0`). `InstOp::Sqrt` is a pure external square root. Int
division is absent from the total instruction set; `BinaryOp::Rem` is accepted only with a
nonzero constant divisor other than `-1`.

The Float contracts fix the observable semantics: IEEE-754 binary64 with
round-to-nearest-ties-to-even, operand order fixed, no reassociation, no contraction into FMA
and no reordering. `Eq` is false and `Ne` true for NaN; ordered comparisons are false for NaN;
`-0.0` keeps its sign bit; negative square roots produce NaN. The contracts carry empty effects
and empty defects rows. Float values are scalars, record fields and array elements.

### 2.2 Records and representations

`Type::Record(Vec<Type>)` with `RecordNew` constructs fields in order and `RecordGet` reads a
field by index. `Repr::InlineAggregate` is the inline record representation; `Box`, `Ref` and
`Region` remain available and are changed only by explicit `ReprConvert`. A `ReprConvert`
preserves ownership, range, size facts, element layout, effects and defects of its input
exactly; only the representation selected by the conversion kind changes, and the region may be
preserved, dropped or introduced under the scoped-region fresh-allocation rules. The n-body `Body`
record is `Record[Float; 7]` in field order `x, y, z, vx, vy, vz, mass`, normally
`InlineAggregate`; a Core single-variant enum lowers to this record. A Core multi-variant enum
lowers to `Type::Sum` with `EnumNew`, `EnumTag` and `EnumField`, and `Ref` representation.

### 2.3 Arrays, bounds and COW

- `ArrayRepeat { value, len }` and `ArrayFromList { elems }` allocate fresh uniquely owned
  arrays. A non-positive repeat length produces an empty array. Their result ownership fact is
  `Unique`; the verifier requires an `element_layout` fact and a matching length fact
  (`Equal Int(len)` for repeat, `Equal Const(elems.len())` for from-list).
- `ArrayLen` returns the length of an array or string. Array/string operands must have `Ref` or
  `Region` representation; the result is scalar `Int`.
- `ArrayGet` requires a dominating `Guard` proving `0 <= index < len` on its pass branch. The
  array operand has `Ref` or `Region`; index and guard are scalar `Int`/`Bool`.
- `ArrayGetProven` is the fact-proved read: the verifier checks that the index has an `IntRange`
  fact with a non-negative lower bound and that the array has a size fact proving length at
  least `hi + 1` (a `Const` or a ranged `Int` term with `Equal` or `AtLeast`). This is a
  structural fact check, not an arithmetic proof search.
- `ArraySetUnique { array, index, value, bounds_guard, unique_guard }` writes in place,
  consumes the array token and returns a unique array. It needs a dominating bounds guard and
  either a static `Ownership::Unique` fact (when `unique_guard` is absent) or a dominating
  uniqueness guard whose value is the `OwnershipUnique` result for the same array argument. The
  result must carry the same type, representation, element layout and size facts as the source.
- `ArraySetCopy { array, index, value, bounds_guard }` is the explicit shared/copy fallback.
  It borrows the source array, copies it into a fresh unique array, writes one element and
  returns the copy; the source is unchanged. It needs a dominating bounds guard and preserves
  the source element layout and size facts on its result. The evaluator retains the nested
  array references held by the copied slots and releases the replaced slot's references.
- Reading an array out of a record field, sum variant field or array element creates a
  `Shared` owning reference in source lowering because the container keeps its own reference;
  the ownership fact on an extraction result determines the Low SSA lifetime rule: a
  `Shared`/`Owned`/`Unique` owning result is independent of the container's scoped region and
  survives its reset, while a `Borrowed` or absent-ownership result from a scoped-region
  container is rejected by the verifier. A non-owning extraction result from a non-region
  container is a borrowed view whose lifetime is tied to the container token in the consume
  dataflow: consuming the container with `Drop` or `ArraySetUnique` invalidates later uses and
  returns of the view, while local uses before consumption and forwarding through `Alias`,
  `ReprConvert` and branch parameters remain valid. Storing a non-owning view into a record,
  sum or array slot retains one owning reference to the underlying array object in that slot, so
  the stored value remains backed after the source container token is consumed while the stored
  container lives. A `ReprConvert` or array store result may introduce a scoped region fact only
  on a uniquely owned fresh allocation result; a conversion or array store result that would
  place an owning extraction, alias, `Share` result, conversion result or other independently
  owned object in a scoped region is rejected by the verifier, and the evaluator rejects tagging
  a scoped-region array object unless it is live and has exactly one owner. The reference evaluator retains the nested
  array on `RecordGet`, `EnumField`, `ArrayGet` and `ArrayGetProven` only when the result facts
  claim ownership (`Shared`, `Owned` or `Unique`); a non-owning extraction leaves owner counts
  unchanged. Every
  container field or element slot retains the nested array references of the value written to
  it on `RecordNew`, `EnumNew`, `ArrayFromList`, `ArrayRepeat`, `ArraySetUnique` and
  `ArraySetCopy`, including duplicate aggregate references, and overwriting a slot releases the
  old slot's nested references.
- A bounds guard is checked structurally for existence, dominance and the fail-path reachability
  rule above. Its Boolean formula is trusted annotation, not verified to express the bounds
  predicate; `ArrayGetProven` checks range/size fact containment instead.
- A COW branch is ordinary CFG: bounds `Guard` (fail to an `IndexOutOfBounds` defect block),
  then `OwnershipUnique` as the condition of another `Guard` (pass to the in-place
  `ArraySetUnique`, fail to `ArraySetCopy`). The fallback is an explicit CFG branch, not an
  implicit runtime behaviour inside the store.
- `OwnershipUnique { value }` is the pure boolean probe used by that branch.
- `Share { value }` requires the source to carry an owning ownership fact (`Owned`, `Unique`
  or `Shared`) and requires the result to preserve the source type, representation, element
  layout and size facts; the verifier rejects a missing or `Borrowed` source ownership and
  dropped or changed size facts.
- `Drop { value }` releases an owning token; its operand must carry an owning fact
  (`Owned`, `Unique` or `Shared`), and `ArraySetUnique` has the same consumed-token rule.
- `StringAppend { lhs, rhs }` reads two strings and returns a fresh unique string, with
  explicit effects `ReadMemory`, `Allocate`, `WriteMemory`.

### 2.4 Element layout fact

`Facts::element_layout: Option<ArrayElementLayout>` is a first-class fact alongside type,
representation, ownership, region, range and size. Its domain:

- `ArrayElementLayout::Word`: one machine word per element (a scalar or a reference);
- `ArrayElementLayout::InlineAggregate { fields: Vec<Repr> }`: record elements stored inline,
  with one representation per field in field order.

`FactKind::ElementLayout` is included in `FactKind::ALL`, `Fact::ElementLayout` and rewrite
contracts. The verifier requires the fact to be on an `Array` value; an inline layout requires
the element type to be `Record` with the same field count and compatible field representations.
Array allocations, reads and writes check element/value representations against the layout.
Branch fact flow requires a claimed parameter layout to equal every incoming argument's layout;
dropping the fact on the parameter is weakening, creating or changing it is `FactFlow`.
Rewrites cover it like every other fact: `Keep` requires an equal layout, `Kill` needs a reason,
and `Derive` must state the replacement layout.

### 2.5 Defect messages and ownership/consume balance

Defect terminators carry a `DefectMessage`: `None`, `Static(SmolStr)`,
`Value(ValueId)` for a `String` value resolved on the defect path, or
`ArraySetOutOfRange { index, size }` for the `Array.set` bounds message. The verifier checks
that message value operands are dominated and typed (`String` for `Value`, scalar `Int` for
the structured operands), the consume dataflow counts them as terminator uses, and value
rewrites substitute them. The evaluator formats the structured message as
`Array.set was given position <index> in an array of size <size>`.

The verifier runs a forward possibly-consumed dataflow over the CFG. Consumption sites come
from the contract registry (`Drop` consumes its operand; `ArraySetUnique` consumes its array
argument). A use after consumption on any path is `UseAfterConsume`. The dataflow resets a
value's consumed state at its definition and resets block parameters at block entry, which
models a fresh token arriving over a loop back edge; passing an already consumed value as a
branch argument is still rejected as a use at the terminator. This is a sound token-use check
for the fragment, not reference-count or alias verification.

## 3. Primitive contract registry

`emela_ir::contracts` is the single source of `ContractSpec` entries. Each entry has semantics,
effects, defects, guard kinds, consumed arguments, result ownership and target-lowering notes.
`contract_for_op` maps instructions to contracts. The verifier enforces the machine-readable
fields: result ownership; an explicit effects row on every result-bearing contract instruction,
which must include all contract effects; any claimed result defect must belong to the contract's
defect set; guard checks are dispatched from `spec.guards`; and consumed operands must carry an
owning fact. `semantics` and `lowering` are normative contract documentation for transformations,
the evaluator and target owners, not claims proved by the structural verifier. `Drop` has no
result value to carry an effects row: its contract entry (including the `Free` effect), consume
check and evaluator count are the enforcement points. The current entries are:

| Contract | Effects | Defects | Guards / ownership |
|---|---|---|---|
| `alloc` (`ArrayRepeat`, `ArrayFromList`) | Allocate, WriteMemory | none | result Unique; result needs element layout and matching length fact |
| `drop` | Free | OwnershipViolation | consumes arg 0 (owning fact required) |
| `array_size` | none | none | pure; result Int |
| `array_get` (guarded and proven) | ReadMemory | IndexOutOfBounds | Bounds (dominating guard or range/size fact proof) |
| `array_set` unique arm | ReadMemory, WriteMemory | IndexOutOfBounds, OwnershipViolation | Bounds + UniqueOwnership (static Unique fact or guard derived from `OwnershipUnique` on the array); consumes arg 0; result Unique |
| `array_set_copy` arm | ReadMemory, WriteMemory, Allocate | IndexOutOfBounds | Bounds; borrows source; result Unique |
| `string_append` | ReadMemory, Allocate, WriteMemory | none | result Unique |
| `float_add`, `float_sub`, `float_mul`, `float_div` | none | none | strict IEEE-754 binary64 |
| `float_compare` | none | none | IEEE NaN comparison rules; result Bool |
| `float_sqrt` | none | none | pure external `sqrt`; result Float |
| `float_neg` | none | none | IEEE sign-bit negation; result Float |
| `share` | none | none | duplicate an array owning token; source ownership `Owned`/`Unique`/`Shared`; result ownership `Shared`; result preserves layout and size facts |
| `record_new` / `record_field` | none | none | construct/read record field |
| `enum_new` / `enum_tag` / `enum_field` | none | none | construct a sum, read its tag or a variant field |
| `ownership_unique` | none | none | array ownership probe; result Bool |

The lowering notes state the contract each target must implement (for example C direct field
store for `ArraySetUnique` versus allocate/copy for `ArraySetCopy`, C `-ffp-contract=off` for
Float arithmetic, WASM `f64.add`/`f64.sqrt`, JS number operations). They are contract notes for
compiler lowering, not a backend implementation.

## 4. Reference evaluator

`emela_ir::eval` executes a function deterministically:

- `EvalValue` includes primitive scalars, strings, records (tuples/single-variant enums),
  arrays, errors, and `Sum { variant, fields }` for tagged sums; `Outcome` is
  `Returned(EvalValue)`, `Defect { kind, order, message }`, `Failed { error, order }`,
  `Unreachable`, `StepLimit`, or `InvalidProgram(String)`. `DefectKind::Panic` is evaluated as
  an ordinary defect; a `Fail`
  terminator carries its order token even when the failure leaves the function. Defects from a
  `Defect` terminator carry its order token and resolve its `DefectMessage` to the exported
  message string; defensive instruction-level defects (for example an out-of-range
  `ArrayGetProven` on a wrong fact) have `order: None` and are still counted.
- `EvalResult` carries the outcome, `steps` and `OpCounts`. Counts classify instructions into
  constants, Int/Bool ops, Float ops (arithmetic, comparisons and sqrt), array length, guarded
  get, proven get, unique set, copy set, allocation, array heap objects created (including
  parameter imports and recursive copies), record create/read, ownership checks,
  string appends, drops, conversions, observations, branches, bounds/ownership/other guards and
  defects raised.
- Guard roles are counted by a static dependency heuristic, not by analysis: `OwnershipUnique`
  dependencies classify a guard as ownership, `ArrayLen` dependencies classify it as bounds,
  and everything else is other. A condition depending on both counts as ownership because
  ownership is checked first; a condition passed through a block/function parameter counts as
  other. `Br`/`CondBr` count as branches. Models keep bounds and ownership guards separate.
- Int is modelled as wrapping 32-bit two's complement; Float operations use Rust `f64`
  operations with fixed operand order and no reassociation (bit checks are in the tests);
  String length is byte length for `ArrayLen`, and `StringAppend` concatenates strings.
- Arrays are heap objects with an explicit owner count. Function inputs marked `Shared` or
  `Borrowed` start with two owners (representing an external holder), others with one.
  `ArrayRepeat`/`ArrayFromList`/`ArraySetCopy` create one-owner objects; `ArraySetUnique`
  requires one owner and returns the same object; `OwnershipUnique` reports `owners == 1`;
  `Drop` decrements the count and marks the object freed at zero. (`Function.static_pure_data`
  materialised by the Plan layer instead uses the static pure-data mode recorded in
  [`ir-fact-preserving-plan.md`](ir-fact-preserving-plan.md) and
  [`ir-fact-preserving-low-ssa-c.md`](ir-fact-preserving-low-ssa-c.md): no nested retains/releases,
  default `ArraySetUnique` in-place after static proof through a slot helper without an
  owner-count check, explicit deep-copy `CopyValue`, static `ArraySetCopy` copying every source
  element except the overwritten slot, and no reachable
  owner-count probes; source hot-loop models keep the owner-count semantics described here.)
  Records and sums are
  values; array references nested in records, sums and arrays are retained on every
  construction/store slot (`RecordNew`, `EnumNew`, `ArrayFromList`, `ArrayRepeat`,
  `ArraySetUnique`, `ArraySetCopy`) and on extraction with an owning result (`RecordGet`,
  `EnumField`, `ArrayGet`, `ArrayGetProven`), and overwriting a slot releases that old slot's
  nested references.
  Construction also retains the writer's SSA token, immutable SSA values and dead tokens are
  not released, freed array objects do not cascade release element references, and aggregate
  `Drop` does not release nested references; owner counts are therefore conservative and can
  force copy arms more often than a releasing implementation. The lowering emits explicit
  `Share` for duplicated top-level array tokens; nested aggregate references are accounted per
  container slot and extraction by the evaluator.
- `ArrayGet`, `ArrayGetProven`, `ArraySetUnique` and `ArraySetCopy` defensively check bounds
  during interpretation and report `IndexOutOfBounds` if a wrong fact or guard let an invalid
  access through; `ArrayGetProven` does not add a guard operation count. The evaluator never
  invokes undefined behaviour.
- The default step limit is 10,000,000 operations; `eval_with_limit` sets another limit.
- Effects and observation events are counted but the evaluator does not model host calls,
  suspension scheduling, `with` releases or finalizers. The `Fail` terminator returns
  `Outcome::Failed` with its error value and order token. Source lowering emits no `DirectCall`;
  the Plan materialiser adds explicit `DirectCall` operations with shared-heap evaluation
  (`eval_module*` shared heap; `materialized_module` convention-aware APIs) as described in
  [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md).

## 5. Models and expected results

### 5.1 Fannkuch

The model function `fannkuch_run(n, perm1)` returns `Record[Int, Int]` `(sum, most)` and
implements the C baseline algorithm with loops for refill, perm copy, flip counting and
reversal, max/alternating-sum update, and next-permutation rotation. `perm` and `count` are
allocated with `ArrayRepeat`; `perm1` is an array input. Every read and write has an explicit
bounds guard to a defect block. Arrays are statically `Unique`, so stores use
`ArraySetUnique`; the separate COW and own-loop tests exercise the uniqueness guard and copy
fallback.

Tests verify the model and compare outputs with the C baseline compiled from
`benchmark/problems/fannkuch-redux/c/main.c`:

| Input | Expected C output `(sum, most)` | Result |
|---|---|---|
| `n = 5` | `(11, 7)` | matches, both verified |
| `n = 7` | `(228, 16)` | matches, both verified |

### 5.2 N-body

The model functions are `nbody_energy(bodies, n)`, `nbody_attract(bodies, n, dt)` and
`nbody_positions(bodies, n, dt)`. `Body` is `Record[Float; 7]`; `Array[Body]` uses
`InlineAggregate { fields: [Scalar(f64); 7] }`. Energy mirrors the nested `energy` loops with
record field reads, strict Float operations and `Sqrt`. Attract mirrors the nested
velocity-update loops with record construction and store branches. Positions mirrors the
position update loop.

The bodies input is the n-body initial state after `planets()` and `offset_momentum()`, with
the exact f64 bit patterns derived from the C baseline's operation order. Both attract and
positions model the input array as `Shared`, so `OwnershipUnique` takes the copy arm once and
the unique arm on the remaining iterations when the loop carries the new unique array.
Test expected values from the C baseline:

| Point | Energy bits | Rounded `energy * 1e9` |
|---|---|---|
| initial state | `0xbfc5a441459acfc8` | `-169075164` |
| after 1 step | `0xbfc5a43f830e2430` | `-169074954` |
| after 2 steps | `0xbfc5a43dbe5b5e1a` | `-169074743` |

The energy model matches the exact bits; attract then positions then energy matches the
1-step and 2-step bits and rounded values.

### 5.3 Pre/post guard removal

`pre_post_bounds_guard_removal_counts` builds the same sum loop twice over an `Array[Int]` of
length 8 with a loop header index range `[0..7]`:

- pre: an explicit per-iteration bounds guard (`ArrayGet`);
- post: `ArrayGetProven`, using the index range fact and the array size fact `Equal Const(8)`
  with no per-iteration bounds guard.

Both return the same sum (`28` for input `[1..8]` and `n = 7`). Recorded counts from the tests:

| Version | Instructions | Int ops | ArrayLen | Guarded get | Proven get | Bounds guards | Branches |
|---|---:|---:|---:|---:|---:|---:|---:|
| pre explicit guard | 66 | 43 | 1 | 7 | 0 | 7 | 16 |
| post fact-proven | 37 | 22 | 0 | 0 | 7 | 0 | 16 |

The delta is 29 fewer instructions, 21 fewer Int operations, one fewer ArrayLen, 7 guarded gets
replaced by 7 proven gets and all 7 bounds guards removed. Compiler lowering must produce the
range and size facts from analyses and proofs rather than asserting them by hand.

## 6. Residual counts and interpretation

Recorded from the tests (run with `-- --nocapture` to print the same lines):

- `fannkuch_run n=5`: `instr=29294 int=19897 float=0 len=1 aget=2497 aproven=0 aset_u=2198
  aset_c=0 alloc=2 rec_new=1 rec_get=0 own_chk=0 str_app=0 drop=0 alias=0 copy=0 reset=0 call=0
  conv=0 obs=0 br=5996 guards(bounds=4695,own=0,other=0) defects=0`.
- `fannkuch_run n=7`: `instr=1855641 int=1251258 float=0 len=1 aget=161058 aproven=0
  aset_u=141130 aset_c=0 alloc=2 rec_new=1 rec_get=0 own_chk=0 str_app=0 drop=0 alias=0 copy=0
  reset=0 call=0 conv=0 obs=0 br=340514 guards(bounds=302188,own=0,other=0) defects=0`.
- `nbody_energy n=5`: `instr=374 int=86 float=160 len=1 aget=15 aproven=0 aset_u=0 aset_c=0
  alloc=0 rec_new=0 rec_get=75 own_chk=0 str_app=0 drop=0 alias=0 copy=0 reset=0 call=0 conv=0
  obs=0 br=42 guards(bounds=15,own=0,other=0) defects=0`.
- `nbody_attract` (one step, shared input): `instr=628 int=126 float=250 len=1 aget=15
  aproven=0 aset_u=14 aset_c=1 alloc=0 rec_new=20 rec_get=140 own_chk=15 str_app=0 drop=0
  alias=0 copy=0 reset=0 call=0 conv=0 obs=0 br=57 guards(bounds=30,own=15,other=0) defects=0`.
- `nbody_positions` (one step, shared input): `instr=143 int=41 float=30 len=1 aget=5
  aproven=0 aset_u=4 aset_c=1 alloc=0 rec_new=5 rec_get=35 own_chk=5 str_app=0 drop=0 alias=0
  copy=0 reset=0 call=0 conv=0 obs=0 br=17 guards(bounds=10,own=5,other=0) defects=0`.

These are reference-model baselines, not compiler measurements. They classify the residual
work in the hot loops:

- fannkuch's model still pays one bounds guard per array access (4,695 for n=5 and 302,188 for
  n=7) because every get/set is explicitly guarded; the unique static ownership path already
  has no COW check. Proving loop/index bounds from the range and size facts, as demonstrated
  by the small pre/post test, is the target for guard removal.
- n-body energy keeps 15 bounds guards for its 15 reads and has no ownership work (read-only).
  Attract keeps 30 bounds guards (15 gets + 15 sets) and 15 ownership checks/guards because the
  shared input requires a COW decision per write loop iteration; only one write copies while
  the remaining iterations take the unique arm. Positions keeps 10 bounds guards (5 gets + 5
  sets) and 5 ownership checks/guards with one copy. Hoisting/eliminating bounds and ownership
  checks using loop-invariant facts is the residual target.

## 7. Reproduce and limits

Commands:

```console
cargo test -p emela-ir
cargo test -p emela-ir --test hot_loops -- --nocapture
cargo clippy -p emela-ir --all-targets -- -D warnings
```

The verifier is structural: range, size, layout and ownership facts are trusted annotations,
the `ArrayGetProven` check is a containment check over annotations, and the default evaluator
is a reference execution model, not a compiler backend. The models demonstrate the intended
hot-loop vocabulary and the observable differences between guarded and fact-proven operations;
they do not execute the Emela compiler or replace the existing LIR pipeline.

## 8. Remaining work for compiler lowering

- The Core hot-function lowering slice and differential checks against the existing compiler
  path are implemented and recorded in
  [`ir-fact-preserving-core-lowering.md`](ir-fact-preserving-core-lowering.md). It covers
  ANF/call-by-value order, explicit bounds/COW guards, record and sum layouts, strict Float
  order, structured errors and reference-evaluator residual counts in real lowered Core.
- Produce the range/size/ownership proof facts from actual analysis rather than hand
  annotations; replace the pre/post demonstration with a real guard-removal pass and
  translation validation on the lowered Core slice.
- Add aggregate destruction and a `Drop` pass that releases nested array references so owner
  counts can prove more unique stores instead of conservatively taking the copy arm.
- Integrate the contract registry with the C/WASM/JS lowering paths and measurement
  instrumentation; record real backend measurements instead of the reference-model and
  reference-evaluator counts.
- Complete the surrounding language semantics not in this fragment (whole-program calls,
  output/host operations, finalizers, `with` release order, suspend/fail landings,
  strings/show), or document where a lower layer handles them, before wiring the new lowering
  into the default compiler pipeline.
- The Plan IR foundation (`crates/emela-ir/src/plan/`) plans these shapes with explicit element
  layouts, borrow/unique/region/RC strategies, static pure-data ownership strategies for loop
  kernels, release points and direct-call conventions, verifies the decisions and materialises
  them into verified Low SSA. The static pure-data ownership plan (`plan/ownership.rs`)
  eliminates runtime `Share`/`OwnershipUnique` COW probes and reference-counted/drop operations
  from the real pure-data hot loops using explicit `CopyValue`/`Move` operations and a
  `Function.static_pure_data` execution/C mode; the source-level hot-loop models and
  reference-evaluator owner-count semantics in this record are unchanged. An explicit non-default
  native C path for those materialised functions exists in `emela-codegen-c::low`
  ([`ir-fact-preserving-low-ssa-c.md`](ir-fact-preserving-low-ssa-c.md)), and an explicit opt-in
  driver boundary in `emela_driver::fact_pipeline` lowers/plans/materialises/emits/executes
  supported monomorphic Core functions with structured fallback and per-function reports
  ([`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md)); neither is used
  by the default LIR pipeline yet.
