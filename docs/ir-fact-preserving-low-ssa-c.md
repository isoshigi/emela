# Fact-preserving Low SSA C emission: explicit native path, layout, semantics and limits

Status: implemented as a separate, explicit C emission path in `emela-codegen-c::low`
(`crates/emela-codegen-c/src/low.rs`) with the minimal runtime shim
`crates/emela-codegen-c/src/emela_low_runtime.{h,c}`. It consumes verified
`emela_ir::plan::MaterializedFunction` and `MaterializedModule` values and is covered by
`crates/emela-codegen-c/tests/low.rs` (4 emission/refusal tests) and
`crates/emela-driver/tests/ir_fact_low_c.rs` (33 differential tests). The explicit opt-in driver
boundary (`emela_driver::fact_pipeline`) and the finalized shared-heap direct-call contract are
recorded in [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md). It is
not connected to the default Core/LIR/codegen pipeline, changes no compiler or runtime behaviour,
leaves the existing Heap IR C runner and `emela_runtime.c` untouched, and adds nothing to
`spec/`.

This record covers the supported fragment, the deterministic C layout and ABI, runtime and
ownership/region/COW semantics, guard and defect behaviour, the direct-call shared-heap ABI,
differential evidence against the reference evaluator and existing native compiler path,
residual reference-count/drop measurements, and the gaps left for later work.

## 1. Placement and API

The generation API lives in `emela_codegen_c::low` because C backend ownership of the emitted
layout and ABI keeps it usable by a future pipeline replacement without depending on the driver
or spawning processes:

- `emit_low_module(&MaterializedModule) -> Result<LowCModule, LowCError>`
- `emit_low_function(&MaterializedFunction) -> Result<LowCModule, LowCError>`
- `emit_low_harness(&MaterializedModule, entry, &[EvalValue]) -> Result<String, LowCError>`
- `emit_low_program(&MaterializedModule, entry, &[EvalValue]) -> Result<LowCProgram, LowCError>`
- `emit_low_function_program(&MaterializedFunction, &[EvalValue]) -> Result<LowCProgram, LowCError>`
- `LOW_RUNTIME_H_FILE`, `LOW_RUNTIME_C_FILE`, `LOW_RUNTIME_FILES`

`LowCModule` carries deterministic `source`, the C function `symbols` in module order, and static
per-function call-site statistics (`LowCStats`/`LowCFunctionStats`). `LowCProgram` combines the
module source and harness into one C translation unit. `emit_low_module` and `emit_low_function`
first run the Low SSA verifiers (`verify_materialized_module`/`verify_materialized_function`);
the harness path also verifies the module, argument count and argument types.

Compilation and execution are deliberately not hidden in the codegen crate. The driver test
harness writes the emitted source and `LOW_RUNTIME_FILES` to a temporary directory outside the
repository, compiles with `emela_driver::cc_command()` and `build_executable` (the repository's
native flags `-std=c11 -O2 -ffp-contract=off -fno-strict-aliasing -pthread -I.` and `-lm`), runs
with `run_native`, parses the deterministic output and removes the directory. A future pipeline
replacement can use the same codegen API and the existing driver build helpers.

`LowCError` refusals are structured (`LowCErrorKind`): `InvalidModule` (Low SSA verifier
failure, including missing, mismatched or duplicate direct-call records in the module APIs that
run `verify_materialized_module`), `UnsupportedLayout` (missing or conflicting element layout),
`UnsupportedOperation` (unsupported instruction/operand shape), `UnsupportedCall` (a `DirectCall`
in the single-function API, which has no module call records, or an emitter-level call-shape
check; the module APIs report call-record mismatches as `InvalidModule`), `HarnessMismatch`
(argument count/value type) and `InvalidEntry`.

## 2. C value model, layout and ABI

The C model is type-directed and canonical; representation facts on non-array values are
verified and converted explicitly at `ReprConvert` nodes, while the C value of a type has one
layout:

| IR type | C value | Notes |
|---|---|---|
| `Int`, `Bool` | `int32_t` | Bool is `0`/`1`; Int wraps modulo 2^32 through unsigned helpers. |
| `Float` | `double` | Strict binary64 operations; bit helpers preserve NaN payloads and `-0.0`. |
| `String` | `em_low_str { const char *data; int32_t len; }` | Immutable byte view; no refcount and `Drop` is a no-op, matching the evaluator. `StringAppend` allocates fresh bytes owned by the evaluation context. |
| `Record` | generated `emela_low_t<type_index>` struct | Fields are C values of the field types, in field order; empty records carry a dummy byte. |
| `Sum` | generated `emela_low_s<type_index> { int32_t tag; union { ... } u; }` | Each variant is a struct of its field C values; empty variants carry a dummy byte. |
| `Array(T)` | `em_low_array *` | Heap object with length, owner count, freed tombstone, region tag, element mode/size, data pointer and a registry link. |
| `Error` | `em_low_error { em_low_str message; }` | Used by `Fail` and harness values. |

`Type` indices are assigned deterministically by walking module functions in module order and
values in arena order, registering nested field/element types before their parent. Type names,
helper names and function symbols are deterministic and independent of hash-map iteration:

- `emela_low_t<N>` / `emela_low_s<N>` for record/sum types;
- `emela_low_retain_t<N>`, `emela_low_release_t<N>`, `emela_low_check_live_t<N>` for aggregate
  types that recursively contain an array (emitted once per type, prototypes before
  definitions). `emela_low_export_live_t<N>` for arrays whose element type recursively contains
  an array and for record/sum types containing arrays (recursive export liveness for `Return`
  and direct-call arguments). Generated helpers are `static inline`;
- `emela_low_copy_t<N>` for array types and record/sum types that recursively hold arrays, used
  by the value-copy boundary of `ReferenceCounted`/`Deopt` direct-call arguments (arrays are
  fresh one-owner objects with recursively copied elements; scalar fields copy by value);
- `emela_low_fn_<module_index>_<sanitized_name>` for functions;
- `v<raw_value_index>` for SSA values, `low_tmp<N>` for emitter temporaries and
  `emela_low_b<raw_block_index>` for block labels;
- module-global region ids are assigned sequentially over functions and their region arenas, and
  tag helpers pair them with a fresh per-invocation frame identity obtained from the context, so
  shared-heap calls, including recursive and mutually recursive calls of the same function, cannot
  confuse a caller region with a callee region.

### 2.1 Array element layout

All array types share `em_low_array`; the emitted code passes the expected element byte size and
mode to every allocation/access helper, and the runtime rejects a size or mode mismatch as a
defined `EM_LOW_ERROR` instead of reading through a wrong layout:

- `ArrayElementLayout::InlineAggregate { fields }` requires a `Record` element type and stores
  the record C struct inline (`elem_mode = EM_LOW_ELEMENT_INLINE`, `sizeof(struct)` per element).
  Nested record fields are C structs in field order.
- `ArrayElementLayout::Word` stores one scalar or pointer cell per element:
  - `Int`/`Bool`/`Float`: the scalar C value (`sizeof(int32_t)` or `sizeof(double)`);
  - `Array`: the `em_low_array *` pointer;
  - `String`/`Record`/`Sum`/`Error`: a pointer to a context-owned heap copy of the C value,
    stored in the word slot and copied back on load.

`emela_low_array_new` records the requested element size and mode without validating them (the
caller already derived them from the type layout). The runtime checks the mode and element size
on checked get, unique set and copy paths, and the generated recursive export-liveness helpers
check them before reading array elements; a mismatch is a defined `EM_LOW_ERROR` with message
`array element layout mismatch` instead of a wrong-layout read. The element size and mode used
by the harness for input and result printing come from the value facts' element layout (with
the same deterministic default as Core lowering when a nested value has no explicit fact).

### 2.2 Runtime shim layout and memory

`emela_low_runtime.h` defines the public value/context ABI; `emela_low_runtime.c` implements it.
The default Heap IR runtime is not included or modified.

- `em_low_array` fields: `owners` (uint32), `len`, `region` (`EM_LOW_REGION_NONE` or a
  module-global region id), `region_frame` (the tagging invocation's frame identity),
  `elem_mode`, `freed`, `elem_size`, `data`, `next`. Headers remain
  registered in the context after becoming freed so stale pointers are diagnosed; element
  buffers are released when the object becomes freed by owner count zero or a region reset.
- `em_low_ctx` carries the outcome status, defect/failure fields, message storage, the ordered
  trace of observation/drop/defect/fail events, the array registry, the list of context-owned
  allocations (word-layout boxes and appended-string buffers), the active direct-call depth and
  the invocation frame counter used for region tags.
  Order tokens are stored as `uint32_t` in trace events and context outcome fields; an absent
  defect order is represented by `has_defect_order` (and `has_fail_order` tracks the failure
  order), so token `0` remains distinct from absence. The harness prints order tokens as
  unsigned decimal `uint32_t` values matching the evaluator's decimal output.
  `emela_low_ctx_destroy` frees remaining headers, element buffers, context allocations and
  trace storage.
- Defensive runtime failures are defined outcomes: `EM_LOW_DEFECT` with the appropriate
  `DefectKind` (for example `OwnershipViolation` for a freed/unowned array or failed unique
  owner check, `IndexOutOfBounds` for failed bounds), or `EM_LOW_ERROR` with a fixed message for
  an invalid layout/tag/shape. No malformed Low SSA operation reaches an unchecked array access.

### 2.3 Representation conversions

Every `ReprConvert` emits an explicit assignment of the same runtime value and then applies the
result value's region tag if it is an array (the tag check is the evaluator's tag operation:
live, owner count one for scoped regions, no conflicting existing tag). The Low SSA verifier
checks the conversion kind, provenance and surrounding region rules, and requires the result to
preserve the input's ownership, range, size facts, element layout, effects row and defects row
exactly; a conversion cannot strengthen ownership or rewrite those facts. Non-array values do
not allocate distinct `Box`/`Ref`/`Region` heap objects in this path; the explicit conversion
node remains in the emitted C as the assignment and tag boundary, while the canonical C value
model above holds the value. This is a deliberate scope limit recorded in §10.

## 3. Supported subset

The emitter supports every `InstOp` and terminator shape in the current fact-preserving Low SSA
fragment, subject to the type/layout checks:

- scalar constants `Int`/`Bool`/`FloatBits`/`String`, wrapping Int arithmetic and `%`, Bool
  operations, comparisons;
- strict Float arithmetic/comparisons, sign-bit `FloatNeg`, libm `Sqrt`, exact float bit
  constants;
- `RecordNew`/`RecordGet`, `EnumNew`/`EnumTag`/`EnumField`, `StringAppend`, `ArrayLen`;
- `ArrayRepeat`, `ArrayFromList`, `ArrayGet`, `ArrayGetProven`, `ArraySetUnique`,
  `ArraySetCopy`, `OwnershipUnique`, `Share`, `Move`, `CopyValue`;
- `Drop`, `Alias`, `ReprConvert` (`Box`, `Unbox`, `Inline`, `ToRef`, `ToRegion`), `RegionReset`,
  `Observe`, `DirectCall`;
- static pure-data functions (`Function.static_pure_data`, produced by Plan materialisation):
  `CopyValue` uses the generated recursive `emela_low_copy_t<N>` helper (or assignment for
  scalar/inline values), `Move` emits an assignment after the liveness check, and nested
  retains/releases are omitted for construction, extraction, stores, repeat/list allocation and
  `ArraySetCopy`; `ArraySetCopy` deep-copies the source elements except the overwritten index,
  stores the element without owner-count updates through `emela_low_array_set_static_slot`, and
  uses a generated `emela_low_copy_skip_t<N>` helper emitted only for array types with a
  reachable static `ArraySetCopy`; the helper checks liveness and layout, then checks the
  destination index against the array length before allocating the result array or copying any
  surviving element, so an out-of-bounds store raises `IndexOutOfBounds` without constructing a
  discarded copy, matching the reference evaluator's order and allocation count; the skipped
  slot is written by that store and no discarded deep copy of the overwritten source element is
  allocated; `ArrayRepeat`/`ArrayFromList` copy heap-bearing elements recursively per slot;
  `OwnershipUnique` guards are statically resolved so no probe remains on a reachable path, and
  static `ArraySetUnique` stores call the owner-count-free slot helper rather than the non-static
  `OwnershipUnique`/`array_set_unique_slot` owner-count check. The emitter computes blocks
  reachable from entry using structural branches plus constant boolean conditions for
  `CondBr`/`Guard` (the materialiser resolves static COW guards to constant boolean branches),
  emits only reachable blocks and their calls, and skips unreachable resolved COW arms. A static
  function's statistics still count explicit `CopyValue` sites in
  `value_copies`/`loop_value_copies` separately from `array_copies` (ArraySetCopy),
  `ownership_probes`/`loop_ownership_probes`, and the RC/drop counters; the real benchmark hot
  functions report zero for all RC/drop/retain/release/share/probe counters.
- block parameters and branch arguments (simultaneous assignment through temporaries, including
  permutation-safe loop back edges), `Br`, `CondBr`, explicit `Guard`, `Defect` with all
  `DefectMessage` forms, `Fail`, `Return`, `Unreachable`.

Structured refusals apply to unverified input, missing/conflicting element layouts, a
`DirectCall` in the single-function API with no module call records (the module APIs report
missing or mismatched call records as `InvalidModule`), unsupported operand/type shapes that
the verifier would otherwise allow only through a malformed program, and harness argument/entry
mismatches.

## 4. Ownership, COW, regions, aliases and drops

The emitted runtime follows the reference evaluator's observable ownership rules:

- Array tokens start at one owner, or two for a top-level function parameter whose facts claim
  `Shared`/`Borrowed` (the evaluator's external holder representation). Nested arrays in
  imported aggregate values start at one owner.
- `OwnershipUnique` tests `owners == 1` after checking liveness; `Share` increments; `Drop` on
  an array decrements and tombstones at zero; `Drop` on a record/sum/string/error records the
  trace event and otherwise has the evaluator's no-op behaviour (aggregate drop does not release
  nested arrays). Non-static `ArraySetUnique` requires a live array with `owners == 1` and
  bounds, loads the old element, retains nested references of the new element, releases the old
  element and writes in place through `emela_low_array_set_unique_slot`; static
  `ArraySetUnique` uses `emela_low_array_set_static_slot`, which checks liveness, layout and
  bounds but not the owner count. `ArraySetCopy` checks liveness/bounds, copies the element
  buffer, retains nested references for every copied slot, retains the new value, overwrites the
  slot and releases the overwritten old slot; the source array is unchanged and the result is a
  fresh one-owner array.
- `ArrayGet`/`ArrayGetProven`, `RecordGet` and `EnumField` retain nested references only when the
  result facts claim owning ownership (`Owned`/`Unique`/`Shared`), and leave owner counts
  unchanged for a non-owning view. `RecordNew`, `EnumNew`, `ArrayFromList`, `ArrayRepeat`,
  `ArraySetUnique` and `ArraySetCopy` retain nested references per slot/template repetition
  exactly as the evaluator does; `ArrayRepeat` with a non-positive length retains nothing.
- `Alias` checks liveness the way the evaluator's `ensure_live_value` does: recursively through
  record and sum fields, but for an array it checks only the header/tombstone and does not
  descend into the array's elements. It copies the non-owning value with no owner-count change.
  Retain/release helpers for records and sums are generated once per structural type and
  recurse through record/sum fields, retaining or releasing each array field object once;
  retaining an array reference does not traverse that array's elements.
- `RegionReset` walks the context registry and, for every live array tagged with the current
  invocation frame and target module-global region, marks it freed, zeroes its owner count and
  releases its element buffer. It does not cascade to nested arrays and does not touch
  untagged, independently owned or other-invocation objects; a recursive callee's reset therefore
  leaves the caller frame's arrays live, while loop-iteration regions still reset prior
  iterations in the same frame. `ReprConvert` to `Region`, and any instruction result carrying a region fact, tag the
  array with the evaluator's live/owner/conflict checks. An owning extraction result from a
  region container retains the extracted array, so it remains live after the container's reset;
  stale uses after a reset observe `OwnershipViolation`, not use-after-free.

### 4.1 Static pure-data function semantics

For a function produced from a verified `StaticOwnershipPlan` (`static_pure_data = true`), the C
emitter treats array storage as statically owned value storage: no `Share`/`Drop`/retain/release
or nested owner-count update is emitted, `Move` copies the value identity without an owner-count
change and preserves the source type, representation, ownership, region, range, layout, size,
effects and defects facts exactly, `CopyValue` allocates an independent deep copy (arrays
recursively; records/sums copy fields recursively; scalars by value), `ArraySetUnique` writes in place into the statically
proof-unique storage through `emela_low_array_set_static_slot` with no owner-count check, and
`ArraySetCopy` deep-copies the source elements except the overwritten slot, stores the moved
value at that slot, and returns a fresh one-owner array. The generated recursive copy helpers
store into their freshly allocated arrays through `emela_low_array_set_static_slot` as well; the
static `ArraySetCopy` skip-copy helper leaves the overwritten slot for the immediate
`emela_low_array_set_static_slot` store, and the reference evaluator copies the other source
elements directly into the single result array object, so both paths allocate one fresh array
and one recursive copy per surviving nested element without copying or leaking the overwritten
element. Both the evaluator and the emitted helper check the destination bounds before copying
or allocating; an out-of-bounds static `ArraySetCopy` raises `IndexOutOfBounds` with no result
array allocation. `RecordNew`/`EnumNew` and extraction instructions store or load field
values without retaining nested arrays; the plan inserted explicit `CopyValue` operations
wherever a value is observed through another alias or live container. Static `Share` resolution
to `CopyValue` or `Move` names the resolved source operand in the result's derived provenance
while retaining sources already declared by the result. `ArrayRepeat`/
`ArrayFromList` allocate fresh copies of heap-bearing elements. `Return` still performs the
recursive export liveness check (all statically owned arrays have `owners > 0`), and region
reset/trace observation/defect operations remain unchanged. The reference evaluator mirrors
these semantics when `Function.static_pure_data` is set: nested retains/releases are skipped,
`ArraySetUnique` is the planned in-place store without an owner-count check, `ArraySetCopy` and
`ArrayRepeat`/`ArrayFromList` deep-copy values, and `Move`/`CopyValue` execute as defined; no
reachable `OwnershipUnique` or `Share`/`Drop` exists in these functions. Finalizer/`with`
obligated, unsafe, host-boundary, string/error, direct-call and unknown-escape functions never
select this mode and keep sections 4 and 5 semantics unchanged.

## 5. Guards, defects, observations and finalizer/`with` order

- `Br`, `CondBr` and `Guard` become explicit C conditionals/gotos; guard pass/fail branches are
  preserved. Bounds and ownership checks in `ArrayGet`, `ArrayGetProven`, `ArraySetUnique`,
  `ArraySetCopy`, `OwnershipUnique`, `Share`, `Drop`, `ArrayLen`, `Alias` and region tagging are
  always executed at run time even when the IR guard/fact is claimed; a malformed trusted guard
  or fact produces the same defined `IndexOutOfBounds`/`OwnershipViolation` defect as the
  evaluator rather than an unchecked access.
- Instruction-level defensive defects carry no order token or message and do not add a defect
  trace event, matching the evaluator. `Defect` terminators resolve `DefectMessage::None`,
  static messages, `String` values or the exact `"Array.set was given position <index> in an
  array of size <size>"` formatting, push the ordered `Defect` trace event and return the
  outcome. `Fail` records the error value and order; `Unreachable` sets the unreachable outcome.
  Observation, defect and fail order tokens are full `uint32_t` values (`0` included, up to
  `u32::MAX`) printed in unsigned decimal; they are not truncated to `int32_t`, and an absent
  defect order is distinct from `0`.
- `Observe` records the ordered observation event (all ten `EventKind` categories, order token,
  optional detail bytes) in the context trace. `Observe` performs no host call, suspension or
  finalizer callback. `WithRelease` and finalizer ordering are represented by the preserved
  ordered `Observe`/`Drop` events, exactly as in the reference evaluator; real callback
  execution is outside this fragment.
- `Return` performs the evaluator's export liveness check before writing the result: recursively
  through record and sum fields, and through array elements according to the element layout
  (inline record structs, direct array pointers and boxed word aggregates), rejecting a freed or
  unowned nested array with `OwnershipViolation`.

## 6. Direct calls and shared-heap ABI

`DirectCall` instructions are emitted as C calls to the callee symbol after matching the
instruction to exactly one `MaterializedCall` record and checking the callee name, indices,
argument convention count and result rules. The module verifier remains authoritative for the
convention agreement, fast-convention safety preconditions and the shared-heap call contract
described in [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md).

All functions called from one Low C entry execute in one `em_low_ctx` heap/context and share
array identity. The C ABI passes scalar, string, record and sum values by value and array values
as `em_low_array *` references into that shared context. The call boundary applies the chosen
conventions explicitly:

- `Value` passes only heap-free scalars/inline values by value; the verifier/emitter rejects
  heap-bearing `Value` arguments or results. A resultless `Value` call is allowed only when the
  callee return type is scalar or inline; a heap-bearing callee return requires a result slot.
- `Borrowed` and `Region` pass a shared pointer without copying, retaining or releasing. The
  module verifier checks the callee parameter is used only as a read-only non-retaining view: it
  rejects `Drop`, `Share`, `ArraySetUnique`, `ArraySetCopy`, `OwnershipUnique`, container
  construction/repeat/store of the alias (`RecordNew`, `EnumNew`, `ArrayFromList`, `ArrayRepeat`
  value), owning `ArrayGet`/`ArrayGetProven`/`RecordGet`/`EnumField` extraction, `ToRegion`,
  escape through `Return`/`Fail`/defect or a container result, and non-borrowing call, following
  aliases, extraction results, container results and branch parameters. Region ids are
  module-global across functions and paired with a per-invocation frame identity at tag time, so a
  callee region reset cannot reclaim a caller-frame object, including in recursive invocations.
- `Unique` transfers ownership with no copy and no owner-count change; the callee sees the same
  object (and may mutate it in place when its owner count is one), and a `Unique` result transfers
  the returned token back. A resultless `Unique` call is allowed only for scalar/inline callee
  return types; heap-bearing results require a result slot. `Unique` arguments and result slots
  must be non-region `Owned`/`Unique` values (no `facts.region`, not `Repr::Region`). The verifier
  builds an undirected token alias equivalence over `Alias`, `ReprConvert`, `ArraySetUnique`
  results and non-loop-local branch argument/parameter pairs, rejects duplicate or
  mixed-convention same-token uses in one call, and propagates the transferred token
  flow-sensitively over the CFG to reject post-call uses or aliases while accepting loop-carried
  transfers whose back edge carries a fresh value.
- `ReferenceCounted` and `Deopt` copy heap-bearing arguments before the call: generated
  `emela_low_copy_t<N>` helpers recursively copy arrays and records/sums containing arrays
  (fresh arrays, recursively copied elements/fields); strings, errors and records/sums without
  array fields copy by value. The copies isolate callee mutations, drops, owner-count probes and
  region tags from the caller's objects and owner counts. Returned values transfer to the caller
  without a second copy. Every heap-bearing `ReferenceCounted`/`Deopt` argument increments
  `call_boundary_copies` (and `loop_call_boundary_copies` when the call is in a loop block).

Before the call, each argument's reachable arrays undergo the evaluator's recursive export
liveness check (through record/sum fields and array elements in inline and boxed element
layouts); a call attempted at active depth `EM_LOW_MAX_CALL_DEPTH` (64) sets the invalid-program
status with the message `direct call nesting exceeds 64` and does not enter the callee, matching
the evaluator's depth limit without overflowing the C stack. Otherwise the generated code
increments `ctx->call_depth`, calls the callee and decrements the depth after the callee returns.
After the call the status is propagated and a returned value is bound to the call result (with
result region tagging). Defects, failures and trace events from the callee remain in the shared
context and propagate in order. The reference evaluator now implements the same shared-heap
contract in `eval_materialized_module_traced_with_limit` (with the bare `eval_module*` APIs using
the shared heap without convention-boundary copies), so array aliasing, mutation isolation,
owner-count observations, region crossings, returned arrays, failure and defect order are
differentially tested against emitted C.

## 7. Deterministic output and differential harness

Generated C has stable ordering: type definitions follow the deterministic type table, helper
prototypes/definitions follow type index order, module prototypes/functions follow module
order, values follow arena order, and blocks/instructions follow IR order. No hash-map iteration
is used for emission. Emitting the same module twice produces byte-identical source and symbols
(tested in `crates/emela-codegen-c/tests/low.rs`).

The generated harness is a deterministic test/tooling aid. It constructs each `EvalValue`
argument with the same ownership import rules as the evaluator, calls the entry function, prints
trace events and one outcome line:

- `trace obs <token> <order> <detail|->` (`detail` is `hex:<bytes>` or `-`)
- `trace drop <raw_value_index>`
- `trace defect <kind> <order>`
- `trace fail <order>`
- `outcome returned <value>` with value syntax `i:<int>`, `b:<0|1>`, `f:0x<bits>`,
  `s:<hex>`, `e:<hex>`, `r(<values>)`, `v<variant>(<values>)`, `a[<values>]`
- `outcome defect <kind> <order|-> <message|->`
- `outcome failed <order> <error>`
- `outcome unreachable` / `outcome invalid <message|->`

The driver differential helper converts `eval_traced_with_limit` (standalone functions) /
`eval_materialized_module_traced_with_limit` (modules with call records) results to exactly the
same lines, so differences in values, Float bits, trace order, defect messages or orders fail the
comparison directly.

## 8. Differential tests and results

`crates/emela-driver/tests/ir_fact_low_c.rs` compiles and runs emitted C for the real benchmark
hot functions and synthetic materialisation fixtures:

- **Fannkuch-redux `run`**: n=5 and n=7 emit C that matches the reference evaluator's trace and
  returned `(sum, most)` and the existing native compiler/C baseline `(11, 7)` and `(228, 16)`.
  The old native path is built and run with the same source arguments.
- **N-body**: `planets`, `offset_momentum`, `energy$outer`, `attract`, `positions`, `velocities`
  and `simulate` emit C whose outputs match the evaluator. C-chained `planets` →
  `offset_momentum` → energy gives exact initial bits `0xbfc5a441459acfc8`; C `simulate` 1/2 steps
  followed by C energy gives `0xbfc5a43f830e2430` and `0xbfc5a43dbe5b5e1a`; C `velocities` then
  `positions` matches the one-step bits; C `attract` and the evaluator-equivalent wrapper return
  the original bodies unchanged and updated bodies changed. The old native compiler path was run
  for arguments 0, 1 and 2 and its two output lines match the C energies rounded to 1e9.
- **Strict Float**: NaN payloads, `-0.0`, infinities, subnormals, comparisons, `FloatNeg`, `Sqrt`
  and a `(a*b)+c` sequence chosen to expose contraction match the evaluator bit-for-bit under
  the repository's `-ffp-contract=off` flags; no fast-math flags are used.
- **Conversions**: scalar `Box`→`Unbox` and record `ToRef`→`Inline` roundtrips match the
  evaluator.
- **Alias/share/COW/regions**: non-observable `Share` with a fresh loop/function region plans a
  `Borrowed` `Alias`, emits `ToRegion` and a region reset, and matches the evaluator; explicit
  `Share`/`Drop` with `OwnershipUnique` changes `false`→`true`; `ArraySetCopy` leaves the source
  array unchanged and returns the independently written copy; region extraction survives its
  container's reset; a loop-iteration region resets across block-parameter back edges and returns
  the expected sum.
- **Direct call contract**: a materialized module with a borrowed read-only shared array
  parameter and direct call result slot prints the same trace/returned value as
  `eval_materialized_module_traced_with_limit`; a recursive direct-call module matches the
  evaluator up to depth 64 and returns the exact invalid-program outcome at depth 65 and deeper,
  without overflowing the C stack; a call whose argument contains a freed nested array is
  rejected by recursive export liveness before the callee executes, and the callee's observation
  trace is absent. `direct_call_contract_shared_heap_low_ssa_c_matches_evaluator` checks
  `Unique` transfer with in-place mutation, owner-count probe and returned array identity;
  `ReferenceCounted` deep copy with caller mutation isolation, `OwnershipUnique` probe after the
  call and returned copy; nested `Array[Array[Int]]` deep copying with a replaced inner array;
  and asserts `call_boundary_copies`/`loop_call_boundary_copies` (0 for `Unique`, 1 for the
  copied array arguments). `direct_call_region_transfer_resets_do_not_cross_low_ssa_c_matches_evaluator`
  checks a caller-region array surviving a callee's own function-region reset (both sides emit
  resets and the call uses `Region`, with 0 boundary copies).
  `direct_call_deopt_failure_and_trace_order_low_ssa_c_matches_evaluator` checks a `Deopt`
  argument copy with callee mutation, ordered observation events and a defect, asserting one
  boundary copy. `direct_call_reference_counted_drop_and_fail_low_ssa_c_matches_evaluator`
  checks a callee drop of its copied argument leaving the caller token unique, and ordered suspend
  observation, fail and failed outcome (asserting one and two boundary copies respectively for
  the array and array/error heap-bearing arguments). `direct_call_boundary_copy_record_sum_and_string_low_ssa_c`
  covers both `ReferenceCounted` and `Deopt` with record, sum and string arguments: the callee
  retains its extracted record/sum field and appends to its string copy, while the caller's
  original array owner count remains one, the returned record/string values match the evaluator,
  and each heap-bearing argument counts one boundary copy. `direct_call_loop_boundary_copy_stats_low_ssa_c`
  places a `ReferenceCounted` direct call in a natural loop and asserts
  `direct_calls`/`loop_direct_calls` and `call_boundary_copies`/`loop_call_boundary_copies` are
  each one. `direct_call_contract_refuses_unsupported_shapes_low_ssa_c` checks structured
  refusals for heap-bearing `Value`, post-call use of a `Unique` transfer, duplicate unique
  transfer, and a borrowed callee parameter that drops its argument (both
  `verify_materialized_module` and `emit_low_module` refuse it).
  `direct_call_contract_refuses_borrowed_containers_and_owning_extractions_low_ssa_c` covers
  `RecordNew`, `EnumNew`, `ArrayFromList`, `ArrayRepeat`, `ArraySetCopy` array/value and
  `ArraySetUnique` value retention, owning `ArrayGet`/`ArrayGetProven`/`RecordGet`/`EnumField`
  extraction, returned container and failed alias escape, `Region` convention rejection, and a
  valid read-only branch-forwarded non-owning extraction that runs identically in C and the
  evaluator. `direct_call_contract_refuses_unique_transfers_through_branch_and_conversion_aliases_low_ssa_c`
  covers post-transfer use through a branch parameter, duplicate transfer of one token through
  two branch parameters, reverse `ReprConvert` alias use, and a valid branch-forwarded `Unique`
  transfer. `direct_call_contract_checks_resultless_heap_results_low_ssa_c` refuses resultless
  `Value`/`Unique` calls returning a heap array and executes scalar and inline resultless
  `Value`/`Unique` calls. `recursive_region_frame_reset_low_ssa_c_matches_evaluator` allocates a
  function-region array before a recursive call and returns the outer frame's live length after
  the inner invocation's reset (matching the evaluator and returning `6`), and does the same for
  a mutually recursive function pair (returning `4`), proving region tags are call-frame-qualified. `direct_call_contract_refuses_region_stored_unique_low_ssa_c` refuses
  `Unique` arguments with `facts.region` or `Repr::Region`, refuses region-stored `Unique` result
  slots, and still executes a plain `Unique` identity transfer differentially.
  `direct_call_contract_mixed_conventions_same_token_low_ssa_c` refuses the same token passed as
  `Unique` and `Borrowed` directly or through a branch parameter, and runs a valid call with
  distinct tokens differentially. `direct_call_contract_loop_carried_unique_transfers_low_ssa_c`
  runs valid loop-carried `Unique` transfers whose back edge carries a fresh `ArrayRepeat` value
  or a fresh call result (returning `5` in both C and the evaluator), while a back edge carrying
  the consumed token is still refused. `direct_call_contract_borrowed_read_only_gaps_low_ssa_c`
  covers read-only refusals for `Share`, `OwnershipUnique`, `ArraySetUnique` array-side branch
  alias use, `ReprConvert` to `Region`, and defect-message escapes.
- **Nested aggregates**: arrays of records containing nested arrays in both `InlineAggregate` and
  word-boxed layouts run extraction, `OwnershipUnique` probes and `ArraySetCopy`; the probes
  observe owner-count changes from owning extraction and COW retention, and source/copy values
  match the evaluator. Static pure-data shared-input and nested-array fixtures run through C and
  the evaluator with matching outcomes; the nested fixture's reachable in-place store asserts
  that emitted C calls `emela_low_array_set_static_slot` and has no
  `emela_low_array_set_unique_slot` call or runtime owner-count check.
  `static_array_set_copy_skips_overwritten_nested_array_copy_low_ssa_c` checks a reachable
  static `ArraySetCopy` over nested arrays emits and calls `emela_low_copy_skip_t`, skips the
  overwritten slot in that helper, matches the evaluator outcome in C, and keeps the evaluator
  heap allocation count at six array objects (no discarded deep copy of the overwritten nested
  array); `static_array_set_copy_oob_checks_bounds_before_copy_low_ssa_c` checks an
  out-of-bounds static `ArraySetCopy` matches the evaluator's `IndexOutOfBounds` defect and
  allocation count and that the skip-copy helper emits its bounds check before allocating the
  result array.
- **Nested export liveness**: `Return` and `DirectCall` argument checks recurse through nested
  arrays, inline record elements and word-boxed record elements, producing the same
  `OwnershipViolation` defect and trace as the evaluator when a nested element is freed.
- **Guards/defects**: static, dynamic (`String`) and structured array-set defect messages match
  text and order; `DefectMessage::None` and `Terminator::Unreachable` match the evaluator; a
  trusted-true guard still exercises the runtime bounds check and produces the evaluator's
  `IndexOutOfBounds` defect with no order; a duplicated array token produces the evaluator's
  `OwnershipViolation` defect.
- **Release/observation order**: finalizer/`with` metadata produces the ordered
  `Observe(WithRelease)`/`Drop` trace (`open`, drop, `close`, drop) equal to the evaluator trace
  with no callback execution; pure-data drop elision emits no drop event; every observation token
  kind and optional detail is emitted in order; order tokens `0`, `3_000_000_000` and `u32::MAX`
  round-trip as unsigned decimal values for `Observe` (and `3_000_000_000` for `Defect`/`Fail`);
  `StringAppend` and byte-length `ArrayLen` match.

## 9. Residual RC/drop measurements

Static emitted call-site counts are printed by `low_c_residual_stats_report` and asserted for the
real benchmark functions. "Loop" means blocks in at least one natural-loop body (union over loop
headers). Counts are static call sites in the emitted C function body; helper definitions are
emitted once per aggregate type. `retain`/`release` are the nested-array reference operations
lowered by this C path; `share`/`drop` are explicit Low SSA `Share`/`Drop` operations; `probe` is
an emitted `OwnershipUnique` call; `copy` is `ArraySetCopy`; `value_copy` is an explicit
`CopyValue` (entry/live-`Share`/operand/extraction copy); `alloc` is `ArrayRepeat`/
`ArrayFromList`. Recursive export-liveness helper calls to `emela_low_array_check_live`/
`emela_low_array_check_layout` are checks and are not counted as retain/release/drop/copy/alloc
sites. Evaluation of function calls, dynamic execution counts and timing are not measured here.

Before static pure-data ownership the same report showed nonzero loop `Share`/retain/copy
fallback sites for every mutating hot function (for example fannkuch `run` 6/4/6 loop
share/retain/copy and n-body `simulate` 3 loop shares/copies; see the before table in
[`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md) §5). After static
pure-data ownership:

| Function | IR Share total/loop | IR Drop | Emitted Share total/loop | Drop | Retain | Release | Probe total/loop | array Copy total/loop | value Copy total/loop | Alloc |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| fannkuch `run` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 3 / 1 | 0 |
| fannkuch `next` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 2 / 0 | 0 |
| fannkuch `count_flips` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 1 / 0 | 0 |
| fannkuch `flip` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 1 / 0 | 0 |
| fannkuch `shift` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 1 / 0 | 0 |
| fannkuch `refill` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 1 / 0 | 0 |
| n-body `planets` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 0 / 0 | 1 / 0 |
| n-body `offset_momentum` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 1 / 0 | 0 |
| n-body `energy$outer` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 |
| n-body `attract` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 1 / 0 | 0 |
| n-body `positions` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 1 / 0 | 0 |
| n-body `velocities` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 1 / 0 | 0 |
| n-body `simulate` | 0 / 0 | 0 | 0 / 0 | 0 | 0 | 0 | 0 / 0 | 0 / 0 | 1 / 0 | 0 |

Every real benchmark hot function now has zero RC/drop/retain/release/share/ownership-probe
call sites in loop blocks (and total); explicit copies remain as reported in the `value Copy`
column. Fannkuch `run` has one loop `CopyValue` at the live-`Share` snapshot per outer
permutation (the other two are entry copies); `next` has two entry copies; the other fannkuch
functions have one entry copy; the n-body mutating functions have one entry copy outside their
loops, with `planets`/`energy$outer` unchanged. The fannkuch `run` value copy count includes one
`CopyValue` inside a loop, which is an explicit value-semantics copy and not an RC/drop
operation. The `low_c_residual_stats_report` test asserts these exact counts plus the
`ownership_probes` and `value_copies` fields; synthetic differential tests cover shared-input
copying arms, live-`Share` copies, nested arrays, static `ArraySetCopy` skip-copy behavior, and
finalizer/`with` release order. The `Move` verifier requires the result to preserve the
operand's type, representation, ownership, region, range, layout, size, effects and defects facts
exactly, so a static `Share` move cannot strengthen a shared token into `Unique`. No timing or
linked-object size comparison is claimed; static C source bytes are in
[`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md) §5. The earlier
object-file relocation check observed the same emitted share+retain call-site counts; after
static ownership the corresponding emitted calls are zero, with explicit `CopyValue` calls to
the generated copy helpers instead.

## 10. Remaining gaps and recommended next split

- **Static ownership coverage:** the explicit C path now emits no runtime RC/drop/retain/
  release/Share/ownership-probe operations for the pure-data benchmark hot loops, using
  explicit `CopyValue`/`Move` and static resolution of COW probes. The static plan applies only
  to eligible pure-data loop kernels (no direct calls, strings, conversions, observations,
  finalizer/`with`/host/unknown obligations); explicit copies can remain in loops (for example
  the fannkuch snapshot copy and nested-array extraction) and copy hoisting/minimization is
  future work. Static-mode C semantics rely on the verified plan and Low SSA static invariants;
  the runtime still keeps owner counts for fallback/non-static functions.
- **Default pipeline replacement**: the new path is still not wired into `emela-core`,
  `emela-lir` or default `emela-codegen-c` compilation, and no old pass is removed. An explicit
  opt-in driver boundary (`emela_driver::fact_pipeline`) now lowers/plans/materialises/emits
  supported monomorphic Core functions, runs them through Low C, reports per-function stats and
  falls back to the existing native compiler path for unsupported whole-program entries; see
  [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md). The next split
  should keep this boundary explicit until whole-program comparison passes, then migrate the
  default pipeline and remove old passes.
- **Shared-heap call ownership contract**: finalized and implemented in the reference evaluator
  and C path (see [`ir-fact-preserving-plan-pipeline.md`](ir-fact-preserving-plan-pipeline.md)
  §1): shared-heap `Value`/`Borrowed`/`Region`/`Unique` semantics with verifier-enforced
  read-only and last-use rules, and value-copy boundaries for `ReferenceCounted`/`Deopt`
  heap arguments. Real finalizer callbacks, host calls, a target reference-count ABI without
  copies and effects/suspension state machines remain outside this path.
- **Finalizer and host callbacks**: `Observe`/`Drop` ordering is emitted and tested, and
  finalizer/`with`-obligated functions stay on the reference-counted path (never the static
  pure-data plan), but real finalizer/`with` callbacks and host calls are not executed; the C
  path does not claim callback semantics yet.
- **Representation layouts**: boxed/ref/region non-array values currently use the canonical C
  value model and explicit conversion nodes; if later target work needs heap boxes or distinct
  layouts for them, the layout/ABI and conversion emission must be extended with matching tests.
- **Other targets and wider language coverage**: WASM/JS lowerings, effects/handlers/fibers,
  closures, host boundaries, error construction, and the rest of the language outside the
  monomorphic fact-preserving fragment remain for later splits.
- **Wider measurement**: add reproducible compiled-code/dynamic instrumentation and performance
  comparisons once the backend path is integrated; the current report records static call-site
  counts and a separate object-file relocation check only.

## 11. Reproduce

```console
cargo test -p emela-ir
cargo test -p emela-codegen-c
cargo test -p emela-codegen-c --test low
cargo test -p emela-driver --test tests ir_fact_low_c -- --nocapture
cargo test -p emela-driver --test tests ir_fact_plan_pipeline -- --nocapture
cargo test -p emela-driver --test tests ir_fact_plan -- --nocapture
cargo test -p emela-driver --test tests ir_fact_core_lowering -- --nocapture
cargo test -p emela-core -p emela-lir --lib
cargo check --workspace
cargo clippy -p emela-ir -p emela-codegen-c -p emela-driver --all-targets -- -D warnings
cargo fmt --all -- --check
PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover -s benchmark/ir-measurement/tests -v
```

The integration tests require the native C toolchain (`cc`; `EMELA_CC` may override it) and use
only temporary directories outside the repository, removing them after each build/run.
