# Fact-preserving Core lowering: real benchmark slice, differential results and residual guards

Status: implemented as a separate lowering slice in `crates/emela-ir/src/from_core.rs`,
unit-tested in `crates/emela-ir/tests/from_core.rs`, and differentially tested in
`crates/emela-driver/tests/ir_fact_core_lowering.rs`. It is not wired into the existing
Core/LIR/codegen pipeline; the reasons and the remaining integration steps are in
[§7](#7-remaining-gaps-and-pipeline-status). The separate Plan IR layer now derives a static
pure-data ownership plan for the real lowered hot functions with array-mutation loops and
removes their loop RC/drop/ownership-probe operations through explicit copies/moves in the
explicit Plan-to-C path; the source lowering and reference-evaluator counts in this record are
unchanged and remain the source-level baseline.

This record covers the second vertical slice after the vocabulary and hot-loop models in
[`ir-fact-preserving-hot-loops.md`](ir-fact-preserving-hot-loops.md): monomorphic Core IR from
the real fannkuch-redux and n-body benchmark projects is lowered to fact-preserving SSA,
verified, executed by the reference evaluator, and compared with the existing native compiler
path.

## 1. API and supported Core subset

The entry points are:

```rust
pub fn lower_function(core: &Module, root: FnId) -> Result<Function, Vec<LowerError>>
pub fn lower_monomorphic(core: &Module, roots: &[FnId]) -> Result<Vec<Function>, Vec<LowerError>>
```

`LowerError` carries the function name, a `LowerErrorKind` (`UnsupportedFeature`,
`RecursiveCall`, `InvalidCore`, `TypeMismatch`) and a message. Unsupported constructs fail
with a structured error rather than a placeholder value or a fabricated fact.

The supported subset is the monomorphic Core shape produced for the benchmark hot functions:

- `Int`, `Bool`, `Float`, `String`, `Unit`, tuples, arrays, non-error enums (single-variant and
  multi-variant), and the corresponding locals, literals, fields and constructors;
- Int and Bool arithmetic/comparisons, short-circuiting `&&`/`||`, unary negation/not; `%` only
  with the verifier's nonzero constant divisor constraint (no constant `-1`); no Int division;
- strict IEEE-754 Float arithmetic, comparisons, `FloatNeg` from unary `-`, and direct calls to
  a pure external `sqrt` lowered to `InstOp::Sqrt`. The external must be pure (no failure,
  suspension or constant semantics), take exactly one `Float` parameter, return `Float`, and
  have expected sqrt host bindings (`Global("sqrt")`, `Global("Math.sqrt")`, or an `Import`
  of `sqrt` from the named module `env`); other external functions and impure, wrong-signature
  or wrong-binding external functions named `sqrt` return structured errors;
- `let`, direct non-recursive calls (inlined in call-by-value order; arguments are evaluated in
  the caller before the callee is entered, so nested calls to a non-recursive callee are not
  misclassified as recursion), `if`, `match` over constructors/tuples/literals with recursive
  nested constructor and literal subpatterns, `Loop`/`Recur` produced by Core loopification,
  `assert`, and `panic`/`todo` as explicit defects;
- `Array.size`, `Array.fill`, `Array.from_list` with a list literal, `Array.set`, and the
  optimized bounds-check shapes around `$Array.load_unchecked`.

Recursion that remains as a direct or mutual call after loopification is rejected with
`RecursiveCall`. Indirect calls, effect operations, failures/`escape`, `with`/release, handlers,
fibers, lambdas, strings/interpolation, lists outside `Array.from_list`, non-`sqrt` external
calls, error enums and unsupported scalar types return `UnsupportedFeature`.

### Type lowering

| Core type | `emela-ir` type and representation |
|---|---|
| `Int`, `Bool` | `Type::Int` / `Type::Bool`, `Scalar(i32)` |
| `Float` | `Type::Float`, `Scalar(f64)` |
| `String` | `Type::String`, `Ref` |
| `Array[A]` | `Type::Array(A)`, `Ref` |
| tuple `(A, B, ...)` | `Type::Record([A, B, ...])`, `InlineAggregate` |
| one-variant enum (for example n-body `Body`) | `Type::Record(field types)`, `InlineAggregate` |
| multi-variant enum (for example fannkuch `Step`) | `Type::Sum(variant field type lists)`, `Ref` |

A single-variant enum has no tag to inspect, so its fields are lowered as an inline record; a
multi-variant enum uses `EnumNew`, `EnumTag` and `EnumField` over `Type::Sum`. This matches the
hot-loop models' `Body` record and adds the tagged sum needed by `Step.Next` / `Step.Done`.

## 2. Bounds guards, defects and `Array.set` copy-on-write

Every array read is behind an explicit dominating guard; no lowering path relies on an
unproved fact or on `ArrayGetProven`.

Two Core shapes produce guarded reads:

1. The optimized `at` shape
   `if (0 <= i && i < Array.size(a)) { let x = load_unchecked(a, i); x } else { panic(msg) }`
   (and the simplified `0 < Array.size(a)` for index `0`) is recognized structurally. The
   lowering evaluates the array and index operands, constructs the canonical guard
   `0 <= i && i < Array.size(a)`, and emits `Guard` with a pass block containing
   `ArrayGet { array, index, guard }` and a fail block ending in `Defect(Panic, msg)`.
2. Any other `$Array.load_unchecked(a, i)` (for example the loop-bound load in
   `offset_momentum`, where Core hoisted `Array.size` into a loop bound) is lowered with a
   synthesized canonical bounds guard at the load site. Its fail block ends in
   `Defect(IndexOutOfBounds)` with the static message `"index out of bounds"`; the guard is
   explicit and executable rather than taking an unchecked access on trust.

`panic(msg)` keeps the message text observable: a string literal becomes a static defect
message, while a non-literal message expression is evaluated first and its `String` value is
carried by a value defect message and resolved when the defect is raised. `todo` raises a
`Panic` defect with the fixed message `"not yet implemented"`.

`Array.set(a, i, v)` is lowered in Core argument order:

1. Evaluate `a`, `i`, `v` left to right and compute
   `0 <= i && i < Array.size(a)`.
2. Emit `Guard` on that condition: pass to the bounds-pass block, fail to a block ending in
   `Defect(IndexOutOfBounds)` whose structured message names the index and the `Array.size`
   value, so the evaluator reports `Array.set was given position <index> in an array of size
   <size>` as required by `[api.std.array]`.
3. In the bounds-pass block emit `OwnershipUnique { value: a }` and a second `Guard`:
   pass to the unique arm, fail to the copy arm.
4. The unique arm contains `ArraySetUnique { array: a, index: i, value: v, bounds_guard,
   unique_guard }`; the copy arm contains `ArraySetCopy { array: a, index: i, value: v,
   bounds_guard }`.
5. Both arms branch to a join block with a block parameter carrying the resulting array. The
   join parameter keeps the array type, `Ref` representation and deterministic element layout,
   drops the arms' size facts (its size list is empty), and weakens ownership to `Owned` so
   callers cannot rely on a branch-local ownership claim without rechecking.

This gives an explicit `OwnershipUnique` control-flow branch and explicit join parameter; the
copy path is never hidden inside the unique store.

The verifier checks the bounds guard for existence, dominance and fail-branch
non-reachability, and checks the uniqueness guard on the unique arm is the `OwnershipUnique`
result for the same array. The Boolean formula of a bounds guard is the canonical expression
emitted above and the recognized Core condition was matched against the same array/index
shapes; the verifier itself still checks dominance rather than re-proving arithmetic.

## 3. Facts, provenance and contracts

The lowering attaches facts with the following provenance rules:

- Mandatory facts: precise `Type`, natural `Representation`, and `Provenance` (`Parameter` for
  function and block parameters, `Instruction` for instruction results). Block and branch join
  facts are weakened; strong branch-local facts are not created at joins.
- Arrays always carry the deterministic `ElementLayout` for their element type: `Word` for
  scalar/reference elements and `InlineAggregate { fields }` for record elements. `Array[Body]`
  therefore carries `InlineAggregate { [Scalar(f64); 7] }` and its element values use
  `InlineAggregate`.
- Ownership: input array parameters are `Shared` (a caller may retain another owning token);
  `ArrayRepeat`, `ArrayFromList`, `ArraySetUnique` and `ArraySetCopy` results are `Unique` as
  their contracts require; `Share` results are `Shared`; array values extracted from a record,
  sum variant field or array element are `Shared`, because the container retains its own
  reference; array block parameters, join parameters and loop-carried tokens are `Owned`
  (unproven uniqueness) unless a `Unique` value is immediately weakened into a parameter at a
  binding. A value whose contract produced `Unique` is weakened to `Owned` before it can be
  shared or passed through a join, so a stale `Unique` fact is not claimed on a value that may
  later have another owner.
- Size facts appear only where an allocation contract requires them: `ArrayRepeat` carries
  `Equal Int(len)` only in the guarded arm where `0 < len` holds (the non-positive arm is an
  empty `ArrayFromList` with `Equal Const(0)`), and `ArrayFromList` carries `Equal Const(count)`.
  Stores preserve source sizes; loop/join parameters drop size facts they do not prove. No
  index range fact, no loop bound fact and no `ArrayGetProven` fact is invented.
- `Share` creates a second owning token for an array without copying elements and carries the
  `Shared` ownership contract result. Lowering inserts it only when a consuming Core use of an
  array variable can still be followed by another syntactic use, or when an outer array token
  is consumed inside a loop body; otherwise a single-use token is transferred directly. The
  verifier requires the `Share` source to carry an owning ownership fact (`Owned`, `Unique` or
  `Shared`) and the result to preserve the source element layout and size facts.
- Nested array ownership: the reference evaluator counts an owning reference for every nested
  array reachable through a container slot. Construction (`RecordNew`, `EnumNew`,
  `ArrayFromList`, `ArrayRepeat`) and stores (`ArraySetUnique`, `ArraySetCopy`) retain the
  nested array references of every field or slot they write, including duplicate occurrences of
  the same record, sum or tuple value; `ArraySetCopy` also retains the copied source slots.
  Overwriting a slot releases exactly that old slot's nested references. Extraction
  instructions (`RecordGet`, `EnumField`, `ArrayGet`, `ArrayGetProven`) retain the extracted
  value when creating the result token, and the lowering marks array-typed extraction results
  `Shared`. The lowering's explicit `Share` still duplicates top-level array tokens for
  consuming uses that can repeat; aggregate values containing arrays have no aggregate-level
  `Share`, because each container store and extraction accounts for its nested references at
  run time. An array still reachable from another live aggregate, array slot or extraction
  therefore keeps an owner count above one, and `ArraySetUnique` cannot mutate it in place.
  Counts are conservative: construction and slot retention also count the writer's SSA token
  as a separate reference, immutable SSA values and dead tokens are not released by a `Drop`
  pass, freed array objects do not cascade release their element references, and aggregate
  `Drop` does not release nested references. These overcounts can force copy arms more often
  than a releasing implementation would; they never make a live shared array appear unique.
- Every result of a primitive with a contract carries explicit effects and defect rows from the
  contract registry. Guarded reads and stores set the defect row to the empty row because the
  dominating guard discharges the raw index defect; store results carry the contract's
  effects (`ReadMemory`/`WriteMemory`, plus `Allocate` for the copy arm). Plain scalar/ADT
  operations carry empty effects and defects rows. `DefectKind::Panic` is the defect kind for
  Core `panic`/`todo` and the recognized bounds fail branch. Defect terminators carry a
  `DefectMessage`: none, a static string, a `String` value evaluated on the defect path, or the
  structured `Array.set` index/size pair. The verifier checks that value operands are dominated
  and typed (`String` for a value message, `Int` for the structured operands), consume dataflow
  and value rewrites include those operands, and the evaluator resolves the message when the
  defect is raised.

Contracts added to `emela_ir::contracts` for this slice are `float_neg`, `share`, `enum_new`,
`enum_tag` and `enum_field`, alongside the existing Float, record, array, allocation and
ownership contracts. `ContractSpec` ownership is machine-checked on results; the prose
semantics and target lowering notes are normative documentation for future backends. The
verifier checks `EnumNew` variant/field types, `EnumTag`/`EnumField` sum operands and indices,
`Share`'s source ownership (`Owned`, `Unique` or `Shared`) and preservation of array
type/representation/layout/size facts, and `FloatNeg`'s Float scalar type.

## 4. Unit tests

`cargo test -p emela-ir` runs:

- the original foundation tests (47) and hot-loop model tests (25, including the `FloatNeg`,
  constant `Rem`, `Share`, `Sum`/enum and `Panic` vocabulary tests, the Share source/size
  verifier checks, and defect message type/dominance checks);
- `crates/emela-ir/tests/from_core.rs` (11 tests): scalar arithmetic/`%`/`FloatNeg` lowering;
  single-variant enum to record and multi-variant enum to sum construction/field access;
  recursive nested tuple, single-variant and multi-variant patterns with nested list
  rejection; repeated array extraction from aggregates, duplicated records/sums/tuples
  containing arrays with slot overwrites, and nested array copy/construction value semantics;
  dynamic panic and `Array.set` defect messages; nested non-recursive calls; external `sqrt`
  purity/signature/binding validation; structured errors for recursion, Int division and
  unsupported external calls; and the synthesized explicit guard/defect for an unchecked
  array load.

## 5. Differential integration tests and results

`crates/emela-driver/tests/ir_fact_core_lowering.rs` compiles the actual benchmark projects
through the public frontend (`emela_driver::check` with `Lower` targeting native), obtains the
real monomorphic Core module, lowers and verifies the hot functions, executes them with
`emela_ir::eval_with_limit`, and compares against the existing compiler path by building and
running the native C backend on the same source with the same arguments. The old path is not
replaced or bypassed; the native executable's stdout is parsed and compared.

### Fannkuch-redux

Lowered and verified functions: `run`, `next`, `count_flips`, `flip`, `shift`, `refill`.
`run` is executed with concrete initial arrays `Array.from_list(0..n)` and all-zero count array,
using both `n = 5` and `n = 7`. The returned pair is compared with the old native compiler's two
output lines and with the published C baseline:

| Input | old native compiler output | lowered evaluator result | C baseline |
|---|---|---|---|
| `n = 5` | `11`, `7` | `(11, 7)` | `(11, 7)` |
| `n = 7` | `228`, `16` | `(228, 16)` | `(228, 16)` |

### N-body

Lowered and verified functions: `planets`, `offset_momentum`, `energy$outer` (the loopified
`energy` loops), `attract`, `positions`, `velocities`, `simulate`. The concrete initial bodies
are produced by executing the lowered `planets()` and then the lowered `offset_momentum(...)`,
not by pasting the initial state.

- Initial energy exact bits: `0xbfc5a441459acfc8`; rounded `-169075164`. This equals the known
  C baseline bits and the old compiler's first output line for arguments `0`, `1` and `2`.
- After 1 step (`simulate(bodies, 1)`): exact bits `0xbfc5a43f830e2430`; rounded `-169074954`,
  equal to the old compiler's second output line for argument `1`.
- After 2 steps: exact bits `0xbfc5a43dbe5b5e1a`; rounded `-169074743`, equal to the old
  compiler's second output line for argument `2`.
- Direct execution of lowered `positions(velocities(bodies, 0, 0.01), 0, 0.01)` produces the
  same exact bits as one `simulate` step.
- Lowered `attract` executes with both unique and copy arms and returns an array of five
  bodies. A lowered Core wrapper calls `attract` once and returns both the original and updated
  arrays from the same evaluation: the original array equals the input bodies and its energy
  remains `0xbfc5a441459acfc8`, while the updated array differs, proving the copy-on-write path
  preserves its input inside one evaluated function.

### Residual counts and remaining explicit guards

Counts from the passing tests (`OpCounts` plus the enum and share counters; `instr` includes
all instruction executions, guards and branches are instructions where applicable):

| Workload | instr | int | float | len | aget | aproven | aset_u | aset_c | own_chk | guards bounds/own | sum new/tag/field | share |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| fannkuch `run` n=5 | 33894 | 15538 | 0 | 3495 | 1897 | 0 | 828 | 770 | 1598 | 3495 / 1598 | 120 / 121 / 357 | 948 |
| fannkuch `run` n=7 | 2128121 | 987751 | 0 | 231628 | 125778 | 0 | 66083 | 39767 | 105850 | 231628 / 105850 | 5040 / 5041 / 15117 | 47325 |
| n-body `planets` | 81 | 0 | 20 | 0 | 0 | 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 / 0 | 0 |
| n-body `offset_momentum` | 144 | 32 | 36 | 8 | 6 | 0 | 0 | 1 | 1 | 7 / 1 | 0 / 0 / 0 | 0 |
| n-body `energy` initial | 436 | 86 | 160 | 15 | 15 | 0 | 0 | 0 | 0 | 15 / 0 | 0 / 0 / 0 | 5 |
| n-body `simulate` 1 step | 957 | 175 | 280 | 67 | 20 | 0 | 13 | 7 | 20 | 40 / 20 | 0 / 0 / 0 | 8 |
| n-body `simulate` 2 steps | 1911 | 349 | 560 | 134 | 40 | 0 | 26 | 14 | 40 | 80 / 40 | 0 / 0 / 0 | 15 |
| n-body `velocities` | 773 | 131 | 250 | 51 | 15 | 0 | 9 | 6 | 15 | 30 / 15 | 0 / 0 / 0 | 6 |
| n-body `positions` | 173 | 41 | 30 | 16 | 5 | 0 | 4 | 1 | 5 | 10 / 5 | 0 / 0 / 0 | 1 |
| n-body `attract` | 274 | 36 | 100 | 14 | 4 | 0 | 3 | 2 | 5 | 9 / 5 | 0 / 0 / 0 | 1 |

`defects = 0` in every run. `aproven = 0` everywhere: the lowering does not use
`ArrayGetProven` or attach index range/loop-bound proof facts. Every array read and write keeps
its explicit bounds guard, and every `Array.set` keeps its explicit `OwnershipUnique` branch.
`len` is high in fannkuch and n-body because each bounds guard evaluates `Array.size` at the
access site; there is no hoisting or guard-removal pass in this slice. The `Share` instructions
explain why some `OwnershipUnique` probes take the copy arm even inside later loop iterations:
without a `Drop` pass, token counts are conservatively over-approximated, so copy semantics are
preserved at the cost of extra copies. The `n-body energy` guard count is 15 bounds guards for
15 array reads (one per body read inside the nested loop), and `simulate` keeps both arms active
(unique and copy) across its loop state.

## 6. Reproduce

```console
cargo test -p emela-ir
cargo test -p emela-driver --test tests ir_fact_core_lowering -- --nocapture
cargo clippy -p emela-ir --all-targets -- -D warnings
cargo fmt --all -- --check
PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover -s benchmark/ir-measurement/tests -v
```

The integration tests need the native C toolchain (`cc`; `EMELA_CC` may override it). They build
the benchmarks with the existing native backend into temporary directories outside the
repository and remove them after each run. The measurement scripts and the existing compiler
output are untouched by this slice.

## 7. Remaining gaps and pipeline status

This slice does not connect the new lowering into the compiler pipeline. The existing
Core/LIR/codegen path and its observable output are unchanged. The reasons are concrete:

- The fragment has no output/host-call, failure/`escape`, `with`/release, handler, fiber, lambda,
  or general string/show operation vocabulary, so it cannot yet replace the whole-program
  benchmark entry points; the tests lower the hot functions and compare them with the old path.
- The new lowering is a reference evaluator and verifier slice, not a C/WASM/JS backend. A
  separate explicit C emission path for the tested Low SSA materialisation exists in
  `emela-codegen-c::low` (see [`ir-fact-preserving-low-ssa-c.md`](ir-fact-preserving-low-ssa-c.md)),
  and an explicit opt-in driver boundary in `emela_driver::fact_pipeline` (see
  [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md)) runs supported
  monomorphic Core functions through plan/materialise/Low C with per-function reports and falls
  back to the existing native compiler for unsupported whole-program entries. Neither is wired
  into the default `emela-core`/`emela-lir`/codegen pipeline, and no default-behaviour env hook or
  default replacement was added.
- This slice deliberately does not perform fact-producing analyses or guard removal. The Plan
  layer (`crates/emela-ir/src/plan/ownership.rs`) now proves static pure-data ownership for the
  real lowered hot functions with loops, replacing their generated `Share`/COW probes and
  reference-counted fallbacks with explicit entry/snapshot copies, static COW-arm resolution and
  a `static_pure_data` Low SSA/C mode with no loop RC/drop/retain/release/share/probe
  operations. The next steps are bounds/range/size proof production, `ArrayGetProven` conversion
  with translation validation, copy hoisting/minimization, aggregate destruction / `Drop`
  balancing for non-static paths, and gradual default pipeline integration with differential
  checks against the existing compiler on the full benchmark suite.
- The residual measurement tooling (`benchmark/ir-measurement/`) already collects real Core/LIR
  evidence and is described in
  [`ir-fact-preserving-measurement.md`](ir-fact-preserving-measurement.md). What remains is
  feeding these new-IR operations, guard counts and rewrite records into that measurement
  output and comparing real backend code, not just the reference evaluator, against the
  baselines. The counts above are reference-evaluator counts for the lowered real Core IR, not
  native code measurements.
