# Explicit Plan/Low SSA C pipeline boundary: call contract, fallback and benchmark evidence

Status: implemented as an explicit opt-in driver module in
`crates/emela-driver/src/fact_pipeline.rs` (re-exported from `emela_driver`), with the shared-heap
direct-call contract in `emela-ir::eval`, `emela_ir::plan::materialize`,
`emela_codegen_c::low`, `emela_low_runtime.{h,c}` and their tests. It is covered by
`crates/emela-driver/tests/ir_fact_low_c.rs` (33 differential tests),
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
  `PlanStats`, `PlanOpCounts` (including static entry copies, `Share` moves/copies, elided
  ownership probes and static sets), `static_ownership`, loop RC/drop plan count,
  `MaterializationStats`, emitted C static bytes (module and function body), and
  `LowCFunctionStats` (alloc/array copy/value copy/share/drop/retain/release/ownership probe/
  region reset/direct call and boundary copy counts, total and loop-block). Unsupported
  lowering/planning/materialisation/emission returns a structured `FunctionFallback` with a
  `FactPipelineStage` and message; it never panics or fabricates zero stats. The explicit path's
  fallback stages after `CoreLowering` are covered by fixtures for `Verification` (invalid Low
  SSA), `Planning` (verified function whose plan fails plan verification) and `CEmission`
  (materialised `DirectCall` without a `MaterializedCall` record); `Materialization` remains a
  structured refusal for materialisation or materialised-verification failure, while a verified
  scalar parameter with a `Region` representation now plans a source-preserving `Deopt` with
  `FallbackCode::PreserveOriginal` and materialises and emits C instead of failing conversion.
  `FactPipelineOptions`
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
  `Verification`/`Planning`/`CEmission` fallbacks, a source-preserving `Repr::Region` scalar
  parameter fixture that plans `Deopt` with `PreserveOriginal` and materialises and emits C, and a
  custom `FactPipelineOptions.cc` compiler wrapper.
- **Static pure-data ownership:** every real fannkuch/n-body function with an array mutation
  loop (`run`, `next`, `count_flips`, `flip`, `shift`, `refill`, `offset_momentum`, `attract`,
  `positions`, `velocities`, `simulate`) selects `StaticOwned` strategies and records a
  `StaticOwnershipPlan`; all generated COW probes resolve `AlwaysPass`, with explicit entry
  copies outside loops (2 for `run`, 1 for the other mutating functions) and no runtime
  `OwnershipUnique`/`Share`/`Drop` in emitted C. `planets` keeps its fresh allocation and
  `energy$outer` keeps its read-only `Borrowed` plan; neither has RC/drop operations. The
  differential tests allow explicit `CopyValue` copies (reported separately) and assert zero
  loop RC/drop/retain/release/share/probe sites.
- **Loop/plan statistic:** the plan-loop RC/drop count is the number of planned `RcShare`/`Release`
  operations in blocks belonging to at least one natural loop, counting each block once even when
  it lies in nested loops. The real fannkuch `run` plan now reports zero loop RC/drop ops; the
  nested-loop regression test uses a synthetic `RcShare` injected into a block that belongs to
  two natural loops of the real plan and checks that the per-loop sum exceeds the union count
  (1) while the real report remains zero.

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

The test also asserts that `static_ownership` is false for this release-obligated function, so
finalizer and `with` values never enter the static pure-data plan. Real finalizer callbacks and
host calls are still not executed by this path; the evidence is the preserved ordered
observation/release events and defect order, not callback execution. The existing compiler
finalizer/`with` tests remain green and unchanged.

## 5. Residual plan/materialisation/C counts and static sizes

Measured through `prepare_core_function` on the real lowered benchmark functions (static call
sites in emitted C; loop means blocks in at least one natural loop, with each block counted once
across nested loops; unreachable resolved COW arms are not emitted). `plan_rc_fallback` and
`plan_rc_dup` are plan statistics; the plan loop column is the planned `RcShare`/`Release`
operation count in the union of loop body blocks; `mat_share`/`mat_drop`/`mat_reset` are
materialised Low SSA operation counts; `C bytes` is the standalone emitted C module source size
(type helpers included) and `fn bytes` the emitted function body size; `share/drop/retain/
release/probe` are emitted C call sites; `copy` is emitted `ArraySetCopy` call sites;
`value_copy` is emitted explicit `CopyValue` call sites (entry copies, live-`Share` copies and
explicit aggregate/operand copies); `loop_value_copy` is its loop-block subset;
`boundary_copy` is the number of heap-bearing `ReferenceCounted`/`Deopt` call-boundary argument
copies. Static sizes are source bytes, not linked-object sizes.

### Before static pure-data ownership (previous reference-counted path, for comparison)

| Function | plan_rc_fallback | plan_rc_dup / loop | mat_share / drop / reset | C bytes | fn bytes | alloc | copy | share | drop | retain | release | loop_share / retain / copy |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| fannkuch `run` | 39 | 6 / 6 | 6 / 0 / 0 | 33631 | 30008 | 0 | 6 | 6 | 0 | 4 | 0 | 6 / 4 / 6 |
| fannkuch `next` | 18 | 3 / 1 | 3 / 0 / 0 | 16480 | 12932 | 0 | 3 | 3 | 0 | 2 | 0 | 1 / 0 / 3 |
| fannkuch `count_flips` | 11 | 1 / 1 | 1 / 0 / 0 | 10469 | 9414 | 0 | 2 | 1 | 0 | 0 | 0 | 1 / 0 / 2 |
| fannkuch `flip` | 10 | 1 / 0 | 1 / 0 / 0 | 8738 | 7683 | 0 | 2 | 1 | 0 | 0 | 0 | 0 / 0 / 2 |
| fannkuch `shift` | 7 | 1 / 0 | 1 / 0 / 0 | 5609 | 4554 | 0 | 1 | 1 | 0 | 0 | 0 | 0 / 0 / 1 |
| fannkuch `refill` | 7 | 1 / 0 | 1 / 0 / 0 | 4755 | 3700 | 0 | 1 | 1 | 0 | 0 | 0 | 0 / 0 / 1 |
| n-body `planets` | 0 | 0 / 0 | 0 / 0 / 0 | 9602 | 8371 | 1 | 0 | 0 | 0 | 0 | 0 | 0 / 0 / 0 |
| n-body `offset_momentum` | 1 | 0 / 0 | 0 / 0 / 0 | 9352 | 8035 | 0 | 1 | 0 | 0 | 0 | 0 | 0 / 0 / 0 |
| n-body `energy$outer` | 0 | 0 / 0 | 0 / 0 / 0 | 7120 | 5889 | 0 | 0 | 0 | 0 | 0 | 0 | 0 / 0 / 0 |
| n-body `attract` | 6 | 1 / 0 | 1 / 0 / 0 | 11011 | 9780 | 0 | 2 | 1 | 0 | 0 | 0 | 0 / 0 / 1 |
| n-body `positions` | 7 | 1 / 0 | 1 / 0 / 0 | 6841 | 5610 | 0 | 1 | 1 | 0 | 0 | 0 | 0 / 0 / 1 |
| n-body `velocities` | 13 | 2 / 1 | 2 / 0 / 0 | 13023 | 11792 | 0 | 2 | 2 | 0 | 0 | 0 | 1 / 0 / 2 |
| n-body `simulate` | 22 | 4 / 3 | 4 / 0 / 0 | 19646 | 18415 | 0 | 3 | 4 | 0 | 0 | 0 | 3 / 0 / 3 |

### After static pure-data ownership

`plan_static` is whether a `StaticOwnershipPlan` was selected; `entry_c`, `move`, `copy_s`,
`probe`, `set` are plan entry copies, `StaticShareMove`, `StaticShareCopy`, elided ownership
probes and `StaticSetUnique` operations. The loop RC/drop plan count and the C loop share/drop/
retain/release/probe counts are 0 for every function in the table. `value_copy` is explicit
`CopyValue` call sites total/loop; `array_copy` is `ArraySetCopy` sites.

| Function | plan_static | plan entry_c / move / copy_s / probe / set | loop plan RC | C bytes | fn bytes | alloc | array_copy | value_copy total / loop | share / drop / retain / release / probe | loop share / drop / retain / release / probe |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| fannkuch `run` | yes | 2 / 5 / 1 / 6 / 6 | 0 | 28315 | 24692 | 0 | 0 | 3 / 1 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| fannkuch `next` | yes | 2 / 3 / 0 / 3 / 3 | 0 | 13982 | 10434 | 0 | 0 | 2 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| fannkuch `count_flips` | yes | 1 / 1 / 0 / 2 / 2 | 0 | 8859 | 7804 | 0 | 0 | 1 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| fannkuch `flip` | yes | 1 / 1 / 0 / 2 / 2 | 0 | 7135 | 6080 | 0 | 0 | 1 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| fannkuch `shift` | yes | 1 / 1 / 0 / 1 / 1 | 0 | 4883 | 3828 | 0 | 0 | 1 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| fannkuch `refill` | yes | 1 / 1 / 0 / 1 / 1 | 0 | 4033 | 2978 | 0 | 0 | 1 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| n-body `planets` | no | 0 / 0 / 0 / 0 / 0 | 0 | 9602 | 8371 | 1 | 0 | 0 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| n-body `offset_momentum` | yes | 1 / 0 / 0 / 1 / 1 | 0 | 8569 | 7252 | 0 | 0 | 1 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| n-body `energy$outer` | no | 0 / 0 / 0 / 0 / 0 | 0 | 7120 | 5889 | 0 | 0 | 0 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| n-body `attract` | yes | 1 / 1 / 0 / 2 / 2 | 0 | 9329 | 8098 | 0 | 0 | 1 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| n-body `positions` | yes | 1 / 1 / 0 / 1 / 1 | 0 | 6073 | 4842 | 0 | 0 | 1 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| n-body `velocities` | yes | 1 / 2 / 0 / 2 / 2 | 0 | 11346 | 10115 | 0 | 0 | 1 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |
| n-body `simulate` | yes | 1 / 4 / 0 / 3 / 3 | 0 | 17066 | 15835 | 0 | 0 | 1 / 0 | 0 / 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 / 0 |

Honest interpretation: every real pure-data hot function now has **zero** loop plan RC/drop
operations, **zero** emitted C `Share`/`Drop`/retain/release/ownership-probe call sites, zero
`RcFallback`/`RcShare`/`Deopt` plan values, and zero `ArraySetCopy` COW fallbacks; emitted C
bytes and function bodies are smaller than the previous fallback (for example `run` 28315/24692
vs 33631/30008). Explicit copies remain and are reported separately: the fannkuch `run` module
has 3 `CopyValue` sites (2 entry copies and 1 live-`Share` snapshot copy inside the outer loop,
matching the algorithm's one-permutation copy); `next` has 2 entry copies; the other mutating
hot functions have 1 entry copy outside loops (n-body) or 1–2 total (fannkuch). At execution
time fannkuch `run` at `n=5` executes 122 dynamic `CopyValue`s (2 entry copies plus 120 outer
iterations of the live-`Share` copy; both the driver plan test
(`ir_fact_plan.rs`) and this explicit pipeline test (`ir_fact_plan_pipeline.rs`) assert that
dynamic total), while no dynamic `Share`, `Drop` or ownership probe runs in its loop; n-body
`simulate` executes one dynamic entry copy per invocation. These copies are
value-semantics copies, not reference-count operations; eliminating or hoisting them further
(when the semantics does not require per-iteration snapshots) is future work. `planets` still
retains one allocation and `energy$outer` remains allocation/RC/copy-free. No real benchmark
hot function has a direct call, so `boundary_copy` is 0 there; the call-contract copies remain
covered by synthetic differential tests. Remaining bounds guards are unchanged; bounds/COW
guard removal for bounds and the default pipeline migration remain future work.

## 6. Limitations and remaining work

- **Default migration:** the explicit driver boundary and the Low C path are opt-in only, and
  the static pure-data ownership plan is selected only inside this explicit path when its proof
  holds. The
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
- **Static-plan and copy regressions:** the `emela-ir` tests cover exact `Move` ownership
  preservation, rejection of source-level `Move`/`CopyValue` from static planning,
  `StaticSetUnique` rejection in non-static plans or without a pass-resolved probe, and the
  static `ArraySetCopy` skip-copy heap-allocation count; `ir_fact_low_c.rs` covers the same
  static `ArraySetCopy` skip path through emitted C and the evaluator, including an
  out-of-bounds static `ArraySetCopy` whose bounds defect is raised before the emitted
  skip-copy helper allocates or copies surviving elements. Static `Share` copy/move
  materialisation adds the resolved source to derived result provenance while retaining declared
  sources, read-only `Repr::Region` array parameters and the representation/ownership
  combination matrix plan, materialise, verify and match the evaluator, a read-only `Word`
  `Array[Record[Int]]` parameter preserves its source layout through plan, materialisation and
  evaluation, and a layout-less array loop keeps a verified, materialised and evaluable
  source-preserving `Deopt` plan with absent layouts. Direct `emela-ir` tests
  also cover a fresh `Repr::Region` allocation without a region fact avoiding an unchanged-
  `Region` strategy and a source-preserving `Deopt` with `FallbackCode::PreserveOriginal` for
  a scalar parameter whose `Repr::Region` input has no conversion to the natural scalar
  representation.
- **Static ownership and guard elimination:** static pure-data ownership planning removes all
  loop RC/drop/retain/release/share/ownership-probe operations for the real benchmark hot
  functions and resolves generated COW probes statically. The proof is structural and limited
  to pure-data loop kernels without direct calls, representation conversions, aliases,
  observations, source `Move`/`CopyValue` operations or finalizer/`with` obligations, and any
  value or type containing `String` or `Error` keeps the non-static path; array values must
  carry an element layout fact, and an array without one stays non-static. It uses a conservative
  entry-copy observation check and a field-path linearity fixed point with strict all-incoming
  ownership, checked convergence and fail-closed iteration bounds, so live-`Share` and nested
  extraction copies can remain in loops. The plan verifier requires a `StaticSetUnique` to have
  a recorded static ownership plan with a pass-resolved probe decision, the Low SSA `Move`
  verifier requires exact facts preservation from the operand (including ownership and
  representation), and `ReprConvert` requires exact preservation of ownership, range, size
  facts, element layout, effects and defects with only the contracted representation/region
  change. The planner admits a representation-changing strategy only when the conversion can
  preserve those facts and satisfy the scoped-region introduction rules; a same-representation
  strategy keeps the source array element layout fact and may not change it, and a layout-less
  array value falls back to source-preserving `Deopt` so planned and materialised layouts match.
  The plan verifier enforces the same rule on forged plans: a non-deopt same-representation plan
  may change only its ownership proof and must preserve the element layout and all other input
  facts, while a representation-changing plan must have a feasible conversion kind and preserve
  the conversion facts and region rules before materialisation.
  A `Region` candidate requires a fresh uniquely owned value with no existing region, a real
  representation change and a valid conversion kind so the conversion result carries the new
  region fact, so a fresh allocation already carrying `Repr::Region` without a region fact
  selects another feasible strategy or fallback instead. Otherwise the candidate is skipped and
  a non-deopt plan falls back to `Deopt` with `PreserveOriginal` and the source representation,
  so planner success plans with verified sources materialise and verify. Static C stores use the
  owner-count-free slot helper while the evaluator and C agree on copying and ownership
  semantics; static `ArraySetCopy` skips deep-copying the overwritten slot in both the evaluator
  and the generated skip-copy helper, avoiding an unreachable nested copy; the skip-copy helper
  checks the destination bounds before allocating the result array or copying surviving
  elements, matching the evaluator's defect order and allocation count. `interpret_plan`
  returns a structured materialisation error when a static plan cannot translate. Explicit copy
  hoisting/minimization, general path-sensitive alias proofs, bounds-guard elimination
  (`ArrayGetProven` conversion), aggregate
  destruction / `Drop` balancing and translation validation of each transformation remain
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
