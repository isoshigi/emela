# Explicit Plan/Low SSA C pipeline boundary: call contract, fallback and benchmark evidence

Status: implemented as an explicit opt-in driver module in
`crates/emela-driver/src/fact_pipeline.rs` (re-exported from `emela_driver`), with the shared-heap
direct-call contract in `emela-ir::eval`, `emela_ir::plan::materialize`,
`emela_codegen_c::low`, `emela_low_runtime.{h,c}` and their tests. It is covered by
`crates/emela-driver/tests/ir_fact_low_c.rs` (30 differential tests),
`crates/emela-driver/tests/ir_fact_plan_pipeline.rs` (7 explicit-path tests) and the existing
`emela-ir`/`emela-codegen-c` tests. It is not connected to the default `emela run`, Core, LIR or
default C codegen pipeline, does not replace or remove any old pass, changes no compiler or
runtime behavior, and adds nothing to `spec/`.

This record states the finalized shared-heap `DirectCall` ownership and calling-convention
contract, the explicit driver API and its fallback to the existing native compiler path, the
real benchmark results and residual counts measured through that path, the finalizer/`with`
release-order evidence, and the limitations that remain for later work.

## 1. Shared-heap DirectCall ownership contract

All functions in a module evaluation share one heap/context: array objects keep their identity
across a call, and caller and callee observe the same owner count and region tag for shared
objects. The contract is enforced by the materialised-call records, `verify_materialized_module`,
the convention-aware reference evaluator (`eval_materialized_module`,
`eval_materialized_module_traced_with_limit`, `eval_materialized_module_with_limit`) and the
explicit C emitter/runtime. The bare `eval_module*` API evaluates raw `Function` modules on the
same shared heap with no implicit boundary ownership operation; module records carry the
conventions and are required for the full contract.

| Convention | Argument boundary | Result boundary | Observable effects |
|---|---|---|---|
| `Value` | Pure scalar/inline value with no heap reference, passed by value. Heap-bearing types are refused by the module verifier and C emitter. | Same by-value rule; heap-bearing results are refused, including resultless calls whose callee returns a heap-bearing type. Scalar/inline resultless calls are allowed. | No ownership, identity or region change. |
| `Borrowed` | Non-owning view of the caller's heap value for the call duration. No copy, retain or release. | Not valid as a result. | Same object identity. The callee parameter is checked to be read-only without retaining or transferring ownership: `Drop`, `Share`, `ArraySetUnique`, `ArraySetCopy`, `OwnershipUnique`, `RecordNew`, `EnumNew`, `ArrayFromList`, `ArrayRepeat` value, owning `ArrayGet`/`ArrayGetProven`/`RecordGet`/`EnumField` extractions, `ReprConvert` to `Region`, escaping return/fail/defect, and non-borrowing call use are refused, following `Alias`/`ReprConvert`, extraction results, container results and branch parameters. |
| `Region(_)` | Read-only view with the same no-copy/no-retain boundary as `Borrowed`, for a total non-escaping call on region-stored caller storage. | Not valid as a result. | The object keeps the caller's region tag. Region tags pair a module-global region id with a per-invocation call-frame identity in both the evaluator and emitted C; each invocation receives a fresh frame identity, so a callee's `RegionReset` only reclaims arrays tagged with the current invocation's frame and region and cannot free another active frame's region storage, including recursive or mutually recursive invocations of the same function. Loop-iteration resets still reclaim prior iterations within the same frame. Read-only verification is the same as for `Borrowed`. |
| `Unique` | Ownership transfer: no copy and no owner-count change; the caller relinquishes its owning token. The module verifier requires a non-region `Owned`/`Unique` argument fact (no `facts.region` and not `Repr::Region`), builds an undirected token alias equivalence over `Alias`, `ReprConvert`, `ArraySetUnique` results and branch argument/parameter pairs (excluding fresh loop-local back-edge arguments) for same-call checks, refuses the same token transferred twice or passed under another convention in the same call, and propagates the transferred token flow-sensitively over the CFG so any post-call use of the consumed token or its aliases on that path/iteration is refused. | Ownership transfer back to the caller; the caller result slot must be non-region `Owned`/`Unique` heap-bearing (no `facts.region` and not `Repr::Region`). A resultless `Unique` call is allowed only for scalar/inline callee return types; heap-bearing results require a result slot. | Identity preserved; a sole-owner callee may mutate in place; returned arrays are the same object. |
| `ReferenceCounted` | Value-copy boundary: each heap-bearing argument is deep-copied into fresh callee objects (arrays one-owner fresh objects with recursively copied elements; records and sums copy fields; strings/scalars copy by value). No caller object is aliased. | The callee's returned value is transferred to the caller without a copy back; an argument copy returned by the callee is a fresh object independent of the caller's original. | Callee mutation, owner-count probes, drops and region tags affect only the callee copies; the caller's values and owner counts are unchanged. |
| `Deopt` | Same value-copy boundary as `ReferenceCounted` for heap-bearing values (by value for heap-free values). | Same result transfer as `ReferenceCounted`. | Structured fallback for boundary/unknown/finalizer/with/non-safe calls while preserving value semantics without real callback execution. |

The deep-copy boundary for `ReferenceCounted`/`Deopt` is the explicit rule for this shared-heap
port: it avoids hidden reference-count operations and token-identity ambiguity across arbitrary
callee drops/shares while keeping caller values immutable across a value-semantics call. Arrays,
records containing arrays and sums containing arrays are copied recursively with the generated
copy helpers; strings, errors and records/sums without array fields are copied by value. The cost
is a fresh copy per heap-bearing argument (counted separately as `call_boundary_copies` in
`LowCFunctionStats`, one per heap-bearing `ReferenceCounted`/`Deopt` argument, with a loop
variant). `Unique` is the zero-copy linear transfer; `Borrowed` and `Region` are zero-copy
read-only views.

Boundary checks run in this order in both the evaluator and emitted C: direct-call depth limit
(64) invalid-program check; argument liveness export check (`OwnershipViolation` with no order
token if an argument or nested array is freed or unowned); convention copies; then callee entry.
A rejected liveness check does not enter the callee and emits no callee trace events. Defects,
failures and observation/release trace events from the callee accumulate in the shared ordered
trace and propagate in order; the caller's `ReferenceCounted`/`Deopt` originals remain intact on a
defect or failure, and `Unique` transfer tokens are owned by the callee on every exit (the caller
gave the token up). No boundary code introduces undefined behavior or a double release.

The reference evaluator implements the same rules:
`crates/emela-ir/src/eval.rs` shares `SharedState { heap, trace, steps, trace_enabled,
call_depth, next_region_frame }` across frames; `call_direct` matches the call record by
caller/block/instruction/args/result, checks liveness, deep-copies `ReferenceCounted`/`Deopt`
arguments with `copy_value`, binds callee parameters directly and transfers the returned `RVal`
without an export/import clone. Region tags use `(frame_id, RegionId)` with a fresh frame
identity per invocation; C pairs its module-global region ids with a fresh per-invocation frame
id from the runtime counter. The driver differential helper compares emitted C output against
`eval_materialized_module_traced_with_limit` for all call tests.

Structured refusals in `verify_materialized_module`/`materialize_module` and the C emitter cover
missing/mismatched/duplicate call records, `Value` on heap-bearing types, `Value`/`Borrowed`/
`Region` result misuse, `Unique` on non-heap, non-owning or region-stored tokens
(`facts.region` or `Repr::Region`, arguments and results), duplicate, mixed-convention same-token
or post-call uses of a `Unique` transfer through aliases (including branch parameters, reverse
conversions and loop-carried paths, while fresh loop-local back-edge values remain valid),
resultless `Value`/`Unique` calls whose callee returns a heap-bearing type (scalar/inline
resultless calls remain valid), missing callee region names, and read-only violations of
`Borrowed`/`Region` parameters (including retaining container stores, owning extractions,
`Share`/`OwnershipUnique`/`ArraySetUnique` array use, `ReprConvert` to `Region`, defect-message
escapes and container-result escapes). `emit_low_module`/`emit_low_function` continue to return
`LowCErrorKind::InvalidModule` or `UnsupportedCall` for these cases rather than emitting
mismatched C.

## 2. Explicit driver API and fallback

`crates/emela-driver/src/fact_pipeline.rs` is the non-default boundary from Driver/Core to the
Plan/Low SSA C path:

- `prepare_core_function(core, name, model)` / `prepare_core_functions(core, names, model)` lower
  one or more monomorphic Core functions with `emela_ir::lower_function`, derive metadata with
  `derive_core_function_metadata`, plan with `plan_function`, verify the plan, materialize with
  `materialize_function`, verify the materialised function and emit the standalone C module with
  `emela_codegen_c::low::emit_low_module`. The result is a `FunctionPreparation` carrying the
  optional plan/materialised function/C module and a `FunctionPipelineReport` with per-function
  `PlanStats`, `PlanOpCounts`, loop RC/drop plan count, `MaterializationStats`, emitted C static
  bytes (module and function body), and `LowCFunctionStats` (alloc/copy/share/drop/retain/
  release/region reset/direct call and boundary copy counts, total and loop-block). Unsupported
  lowering/planning/materialisation/emission returns a structured `FunctionFallback` with a
  `FactPipelineStage` and message; it never panics or fabricates zero stats. The explicit path's
  fallback stages after `CoreLowering` are covered by fixtures: `Verification` (invalid Low SSA),
  `Planning` (verified function whose plan fails plan verification), `Materialization` (planned
  representation change without a conversion kind; the in-progress plan is retained) and
  `CEmission` (materialised `DirectCall` without a `MaterializedCall` record). `FactPipelineOptions`
  carries a custom `CostModel` and an optional `cc` compiler/flag override used by the build and
  run functions; a compiler-wrapper test verifies the configured compiler is invoked.
- `prepare_fact_function(function, metadata, model)` and
  `run_planned_function_low_c(function, metadata, args, options)` apply the same path directly to
  an already lowered fact-preserving function with explicit metadata (used for finalizer/`with`
  release-order fixtures).
- `run_core_function_low_c(core, name, args, options)` prepares and runs one supported function by
  compiling its emitted C plus the Low C runtime with `cc_command()`/`build_executable`, running
  via `run_native`, and removing the temporary directory under the system temp directory.
  `LowCFunctionOutcome::Fallback(report)` is returned unchanged when the function is unsupported.
- `compile_native_program(core, out_dir, options)` builds the existing native C compiler output
  (`emela_codegen_c::compile` with `Entry::Main`, the existing `RUNTIME_FILES`, bundled/host
  files and `build_executable`). It is the fallback compiler path and is not changed by this
  module.
- `run_core_program_with_fallback(core, args, options)` prepares every Core function for the
  report, records whether the program entry (benchmark `main`) prepared or fell back, then
  compiles and runs the program through `compile_native_program` in a cleaned temporary
  directory. It returns `ProgramRunOutcome { report, output, exit_code, executable_bytes }`.
  `used_low_c_entry` is currently false: the benchmark entry functions use effects, `with`,
  console/host calls and output, which the fact-preserving fragment does not lower, so the
  existing compiler path preserves the baseline executable/output. The report still lists each
  supported hot function's plan/materialisation/C stats and each unsupported function's
  structured fallback.
- `inspect_core_module(core, model)` returns per-function preparation reports without building an
  executable.

The default `emela run`, `emela check`, `CoreC` and the existing compiler pipeline are untouched;
only callers that explicitly use `emela_driver::fact_pipeline` enter this path.

## 3. Real benchmark evidence

`crates/emela-driver/tests/ir_fact_plan_pipeline.rs` executes real benchmark Core modules through
the explicit path, compiles emitted Low C to executables with the repository's build helpers, and
compares each result with the reference evaluator and with the existing native program output:

- **Fannkuch-redux:** `run` through the Low C path returns `r(i:11,i:7)` for `n=5` and
  `r(i:228,i:16)` for `n=7`, matching the evaluator and the native fallback program's two lines
  (`11`, `7` and `228`, `16`). `main` falls back at core lowering because of effects, `with`,
  `Args` and `Console`; the whole-program report marks `main` as a core-lowering fallback and
  still reports `run` as emitted C.
- **N-body:** `planets`, `offset_momentum`, `energy$outer`, `velocities`, `positions`, `attract`
  and `simulate` all execute through the Low C path and match the evaluator. Chaining the
  evaluator/materialised values gives exact energy bits `0xbfc5a441459acfc8` initially,
  `0xbfc5a43f830e2430` after `simulate(...1)`, and `0xbfc5a43dbe5b5e1a` after
  `simulate(...2)`; `velocities` then `positions` then energy also equals the one-step bits.
  `attract` returns a changed array and preserves the input. The native fallback program run with
  arguments `0`, `1` and `2` prints the baseline rounded lines (`-169075164` initial; second line
  `-169075164`, `-169074954`, `-169074743`) and reports the same per-function spans/fallbacks.
- **Structured fallback:** `main` and `size_arg` report `FactPipelineStage::CoreLowering`
  fallbacks with non-empty messages, `run_core_function_low_c` returns
  `LowCFunctionOutcome::Fallback` without a build error, and a missing function reports a
  core-lowering fallback naming the absent function. `inspect_core_module` returns the same
  per-function reports for every Core function without building an executable, with
  `used_low_c_entry = false` and no fallback reason. Synthetic tests also cover
  `Verification`/`Planning`/`Materialization`/`CEmission` fallbacks and a custom
  `FactPipelineOptions.cc` compiler wrapper.
- **Loop/plan statistic:** the plan-loop RC/drop count is the number of planned `RcShare`/`Release`
  operations in blocks belonging to at least one natural loop, counting each block once even when
  it lies in nested loops; a nested-loop regression test checks the fannkuch `run` union count is
  six (the per-loop sum would be eight) and never exceeds the total plan count.

## 4. Finalizer and `with` release-order evidence

`explicit_path_preserves_finalizer_and_with_release_order` builds a fact-preserving function with
two `Observe(WithRelease)` events and two `Drop`s under finalizer and `with` type obligations,
plans/materialises/emits it through `run_planned_function_low_c`, and verifies the exact ordered
C trace:

```text
trace obs with_release 0 hex:6f70656e
trace drop <array value>
trace obs with_release 1 hex:636c6f7365
trace drop <string value>
outcome returned i:0
```

The plan preserves 4 release points (2 `Drop` points and 2 `WithRelease` observation points), the
materialised function keeps 2 releases and 2 observations, the C stats report 1 array `Drop` call
(the string drop is a trace-only no-op), the evaluator trace of the materialised function equals
the source trace, and `interpret_plan` keeps the same release/observation sequence. A second
fixture emits `Observe(WithRelease)` order 0, the `Drop`, then `Defect(kind=Panic, order=1)`,
and the C trace is `trace obs with_release 0`, `trace drop ...`, `trace defect panic 1`,
`outcome defect panic 1 ...` in that order.

Real finalizer callbacks and host calls are still not executed by this path; the evidence is the
preserved ordered observation/release events and defect order, not callback execution. The
existing compiler finalizer/`with` tests remain green and unchanged.

## 5. Residual plan/materialisation/C counts and static sizes

Measured through `prepare_core_function` on the real lowered benchmark functions (static call
sites in emitted C; loop means blocks in at least one natural loop, with each block counted once
across nested loops). `plan_rc_fallback` and `plan_rc_dup` are plan statistics; the plan loop
column is the planned `RcShare`/`Release` operation count in the union of loop body blocks;
`mat_share`/`mat_drop`/`mat_reset` are materialised Low SSA operation counts; `C bytes` is the
standalone emitted C module source size (type helpers included) and `fn bytes` the emitted
function body size; `share/drop/retain/release/copy/alloc` are emitted C call sites;
`boundary_copy` is the number of heap-bearing `ReferenceCounted`/`Deopt` call-boundary argument
copies; `loop_*` are the loop-block subset of share/retain/copy. Static sizes are source bytes,
not linked-object sizes.

| Function | plan_rc_fallback | plan_rc_dup / loop | mat_share / drop / reset | C bytes | fn bytes | alloc | copy | share | drop | retain | release | boundary_copy | loop_share / retain / copy |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| fannkuch `run` | 39 | 6 / 6 | 6 / 0 / 0 | 33631 | 30008 | 0 | 6 | 6 | 0 | 4 | 0 | 0 | 6 / 4 / 6 |
| fannkuch `next` | 18 | 3 / 1 | 3 / 0 / 0 | 16480 | 12932 | 0 | 3 | 3 | 0 | 2 | 0 | 0 | 1 / 0 / 3 |
| fannkuch `count_flips` | 11 | 1 / 1 | 1 / 0 / 0 | 10469 | 9414 | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 1 / 0 / 2 |
| fannkuch `flip` | 10 | 1 / 0 | 1 / 0 / 0 | 8738 | 7683 | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 0 / 0 / 2 |
| fannkuch `shift` | 7 | 1 / 0 | 1 / 0 / 0 | 5609 | 4554 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 0 / 0 / 1 |
| fannkuch `refill` | 7 | 1 / 0 | 1 / 0 / 0 | 4755 | 3700 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 0 / 0 / 1 |
| n-body `planets` | 0 | 0 / 0 | 0 / 0 / 0 | 9602 | 8371 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 / 0 / 0 |
| n-body `offset_momentum` | 1 | 0 / 0 | 0 / 0 / 0 | 9352 | 8035 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 / 0 / 0 |
| n-body `energy$outer` | 0 | 0 / 0 | 0 / 0 / 0 | 7120 | 5889 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 / 0 / 0 |
| n-body `attract` | 6 | 1 / 0 | 1 / 0 / 0 | 11011 | 9780 | 0 | 2 | 1 | 0 | 0 | 0 | 0 | 0 / 0 / 1 |
| n-body `positions` | 7 | 1 / 0 | 1 / 0 / 0 | 6841 | 5610 | 0 | 1 | 1 | 0 | 0 | 0 | 0 | 0 / 0 / 1 |
| n-body `velocities` | 13 | 2 / 1 | 2 / 0 / 0 | 13023 | 11792 | 0 | 2 | 2 | 0 | 0 | 0 | 0 | 1 / 0 / 2 |
| n-body `simulate` | 22 | 4 / 3 | 4 / 0 / 0 | 19646 | 18415 | 0 | 3 | 4 | 0 | 0 | 0 | 0 | 3 / 0 / 3 |

Honest interpretation: fannkuch functions still have loop-block `Share`/retain/copy fallback
operations and RC fallbacks (the real arrays are not proven shared-free/guard-eliminated);
n-body `velocities`/`simulate` still have loop `Share`/copy fallback and `attract`/`positions`/
`velocities`/`simulate` keep COW copy fallbacks inside loops. `energy$outer` has zero emitted
RC/drop/alloc/copy sites, and `planets` has one allocation and zero RC/drop sites; no real
benchmark hot function has a direct call, so `boundary_copy` is 0 there and the call-contract
copies are exercised only by the synthetic differential tests. Remaining bounds/ownership guards
and COW branches in the lowered IR are not removed by this split, so the counts are not claimed
to be zero or equivalent to handwritten C.

## 6. Limitations and remaining work

- **Default migration:** the explicit driver boundary and the Low C path are opt-in only. The
  default Core/LIR/codegen pipeline, `CoreC`, `emela run`, old passes and `emela_runtime.c` are
  unchanged; whole-program benchmark entries still use the native fallback because the fragment
  lacks effects, `with`, console/host/output, error construction and the entry ABI. Replacing the
  default pipeline requires whole-program differential coverage and removal of old passes later.
- **Call boundary scope:** `ReferenceCounted`/`Deopt` uses value-copy semantics for this target
  (fresh arrays and recursively copied array-bearing records/sums on entry, by-value copies of
  strings/errors/scalars, no copy back); it is not a target reference-count ABI with implicit
  retain/release or callback finalizers. `Unique` is a linear transfer with verifier-enforced
  path-sensitive last-use and result-slot checking for heap-bearing results; `Borrowed`/`Region`
  are read-only views with structural read-only checks over aliases, owning extractions and
  retaining container operations. Real finalizer callbacks, host calls, suspension state machines
  and failure catch/handler edges are outside this path.
- **Call-contract regressions:** `ir_fact_low_c.rs` includes recursive region-frame resets,
  region-stored `Unique` rejection, mixed-convention same-token rejection, loop-carried `Unique`
  transfers with fresh back-edge values, and the borrowed read-only refusal gaps. Region tags
  pair module-global region ids with per-invocation frame identities, so recursive and mutually
  recursive same-function invocations cannot reset each other's regions; loop-iteration resets
  stay within one invocation frame.
- **Proof and guard elimination:** range/size/ownership proofs are structural and conservative;
  `ArrayGetProven` conversion, bounds/COW guard removal, aggregate destruction / `Drop` balancing
  and shared-free proofs that would remove the fannkuch/n-body residual loop operations remain
  future work.
- **Representations and other targets:** non-array `Box`/`Ref`/`Region` values use the canonical
  C value model and explicit conversion/tag nodes; WASM/JS lowerings, effects/handlers/fibers,
  closures, richer records/sums/strings/show, host boundaries and wider language coverage remain
  outside this split.
- **Measurement:** counts are static emitted call sites and C source sizes reported per function;
  dynamic execution counts, compiled object/binary sizes beyond the executable size checked by
  the driver tests, timing comparisons and per-shape cost calibration remain separate measurement
  work. The existing `benchmark/ir-measurement` tooling is unchanged.

## 7. Reproduce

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
cargo fmt --all -- --check
cargo clippy -p emela-ir -p emela-codegen-c -p emela-driver --all-targets -- -D warnings
PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover -s benchmark/ir-measurement/tests -v
```
