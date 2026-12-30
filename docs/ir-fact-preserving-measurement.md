# IR fact-preserving measurement: residual classification and Emela-vs-C hot loops

Date: 2026-12-29. Base: `perf/ir-fact-preserving` at `ce26a659`
(`emela 0.30.0-dev+ce26a65`, GCC 16.2.1, GNU objdump 2.47, wasmtime 49.0.3,
Node v24.22.3; `perf` is not installed on this machine).

This document describes the measurement tooling for the IR fact-preserving
redesign. It changes no optimisation behaviour. The pieces are:

- `benchmark/ir-measurement/classify_residual.py` — residual classification
  against hand-written C baselines, with real Core IR dumps and Core/LIR stats;
- `benchmark/ir-measurement/emela_vs_c.py` — native hot-loop comparison
  (interleaved whole-program and startup-subtracted timing, static
  instructions/loads/stores/code size, a deterministic basic-block proxy, and
  optional `perf`);
- `benchmark/ir-measurement/run_corpus.py` + `benchmark/corpus/cases.json` —
  repeatable check/build/run/timing path for the input-dependent corpus;
- `benchmark/ir-measurement/baselines/` — hand-written C baselines whose
  observable-semantics contract is written in each file;
- `benchmark/ir-measurement/manifest.json` — benchmark/probe projects, sizes,
  baselines and hotspot symbol mappings;
- `benchmark/corpus/` — the input-dependent corpus for List/Map, strings,
  numeric arrays, closures, effects/tasks and WASM/JS;
- `benchmark/ir-measurement/tests/test_ir_fact_scripts.py` — unit and
  end-to-end tests for the parsers, baselines and CLIs.

## Compiler measurement instrumentation

The earlier temporary instrumentation was re-applied in a scoped, deterministic
form and is part of this change (no normal build output changes when the
environment variables are unset):

- `crates/emela-core/src/opt/measure.rs` holds the env-gated emitters; it is
  called from `crates/emela-core/src/opt/mod.rs`,
  `opt/fusion/mod.rs`, `opt/elementwise.rs` and `src/lower.rs`.
- `crates/emela-lir/src/pipeline.rs` emits each LIR stage's `Stats`.
- `IRMEASURE_STATS=1` or `IRMEASURE_STATS=true` (case-insensitive; other values such as `0` disable it) makes a build print to stderr:
  - `IRMEASURE core <rule> applied=<n> deopt=<n>` for Core rules and fusion
    laws (`zeta`, `beta`, `eta`, `iota`, `rebuild`, `delta`, `mono-delta`,
    `fold`, `algebra`, `cse`, `bounds`, `unswitch`, `invariant-vars`,
    `split-vars`, `handlers`, `ceval`, fusion law ids, ...);
  - `IRMEASURE core elementwise applied=<n> deopt=<n> flatten=<n> project=<n>
    copy=<n> dead=<n> in_range=<n> array_compose=<n>`;
  - `IRMEASURE core fusion-stats [<19 integers>]` once per build, in registry
    order for the implemented fusion laws;
  - `IRMEASURE lir-flow Stats { field: value, ... }`,
    `IRMEASURE lir-mid Stats { ... }` and
    `IRMEASURE lir-heap Stats { ... }` in the exact Rust `Debug` format
    `aggregate_stats.py` reads.
- `IRMEASURE_DUMP_CORE=<path>` writes the final monomorphic Core IR dump
  (`emela_core::dump`) to that path; parent directories are created.

Both variables are silent and side-effect-free when unset. The classifier
builds the selected benchmarks and probes with `--target native` and these
environment variables by default, writing dumps to `OUT/dumps/<label>.core.txt`
and the collected lines to `OUT/evidence/stats-collected.json`; the build
artifacts stay under `OUT/evidence/build/`. `--no-collect-evidence` or explicit
`--core-dir`/`--stats-dir` disables that collection. The new
`crates/emela-ir` is not connected to the compiler pipeline yet; the residual
evidence here is real Core/LIR/compiler output, not a fabricated or synthetic
statistic. A separate monomorphic Core lowering slice with reference-evaluator
counts and differential results is recorded in
[`ir-fact-preserving-core-lowering.md`](ir-fact-preserving-core-lowering.md);
feeding those new-IR facts and guard counts into this measurement tooling remains
open.

## Configuration and prerequisites

Environment variables (defaults match the earlier scripts):

- `IR_MEASURE_WT` — repository root (default: current directory)
- `IR_MEASURE_OUT` — results directory (default for these new tools:
  `/tmp/emela-ir-measurement-results`; the older scripts in this directory
  keep `ir-measurement-results`; commands below pass an explicit `/tmp/...`
  path so generated builds, dumps and JSON never appear in the worktree)
- `IR_MEASURE_EMELA` — `emela` binary (default: `target/debug/emela`)
- `IR_MEASURE_MANIFEST` — manifest path (default:
  `benchmark/ir-measurement/manifest.json` under `IR_MEASURE_WT`)
- `IR_MEASURE_CC` — C compiler (default: `EMELA_CC` if set, otherwise `cc`)
- `IR_MEASURE_OBJDUMP` — `objdump` (default: `objdump`)
- `IR_MEASURE_PERF` — `perf` (default: `perf`)
- `IR_MEASURE_WASMTIME` — wasmtime (default: `EMELA_WASMTIME` if set,
  otherwise `wasmtime`)
- `IR_MEASURE_NODE` — node for corpus JS runs (default: `node`)

Prerequisites: a built `emela` (`cargo build --bin emela`), a C11 compiler,
GNU binutils `objdump`, Python 3.9+. `perf` is needed only for
`emela_vs_c.py --perf`; the script checks before running and fails clearly if it
is missing. `wasmtime`/`node` are needed only for those corpus targets;
`run_corpus.py` checks requested target tools and exits non-zero with the
missing prerequisite before building.

The documented default C flags (`-std=c11 -O2 -ffp-contract=off
-fno-strict-aliasing -pthread`) are also read from the compiler's emitted
`cc.flags` in `emela compiler emit`; `emela_vs_c.py` and the classifier's static
object build use the emitted flags and record any drift from the default
(`flags.matches_documented_c_flags`, and a `c_flags` missing entry) rather than
silently duplicating a second list. On this tree the emitted flags match the
documented default.

## Residual classification (`classify_residual.py`)

### Evidence sources and missing data

1. **Generated C** from `emela compiler emit --target native` (or `--c-dir
   DIR/<label>/main.c`), parsed into function bodies and classified by the
   rules below. For benchmarks it is also compiled with a separate
   `-fno-inline` analysis object (same optimization and Float flags) and
   compared per hotspot with the hand-written C baseline using `objdump`.
2. **Core IR dumps** from the automatic evidence collection, `--core-dir`, or
   `OUT/dumps`. With the instrumentation above, the classifier writes real
   dumps for all selected benchmarks/probes by default.
3. **Stats JSON** from the automatic collection, `--stats-dir`, or
   `OUT/stats-*.json` (for compatibility with `collect_stats.py`).

No count is synthesised for an unavailable source. Unavailable metrics appear
in `missing` with the concrete reason. With the instrumentation and automatic
collection enabled on this tree, the classifier reported `missing: []` for the
default benchmarks+probes run.

### Stats line parsing and category mapping

`ir_fact_common.parse_stats_json` parses the exact real line formats above:
Core rule lines, `elementwise` lines, `fusion-stats` arrays, and LIR
`Stats { field: value, ... }` lines. Mapping is by exact name:
`CORE_RULE_CATEGORY` and `LIR_DEOPT_FIELD_CATEGORY`. Unknown rule/field names
are kept in `*_unmapped` entries rather than guessed. In particular:

| Stats source / deopt field | Category | Why |
|---|---|---|
| Core `bounds`, `sizes`, `in_range`, `cse`; LIR `array_loop_deopts`, `rc_borrow_deopts`, `dce_deopts` | `missing_proof` | A bounds/range/purity/liveness/ownership proof was missing. `array_loop_deopts` is therefore `missing_proof`, matching the doc. |
| Core `delta`, `mono-delta`, `beta`, `eta`, `iota`, `zeta`, `rebuild`, `fold`, `algebra`, `ceval`, `handlers`, `elementwise`, `forward`, `unswitch`, `invariant-vars`, `split-vars`, all fusion law ids, `devirt_deopts` | `optimization_stop_point` | Current pass/specialisation/fusion pipeline stopped at a shape or budget. |
| LIR `sra_deopts`, `sra_closure_deopts`, `drop_deopts` | `representation_abi` | Tuple/record/closure/drop representation stayed generic. |

`elementwise` sub-counters (`flatten`, `project`, `copy`, `dead`, `in_range`,
`array_compose`, `applied`, `deopt`) and the 19-element `fusion-stats` arrays
are retained structurally in `ir_stats.core_elementwise` and
`ir_stats.core_fusion_stats`; their deopts/units are not mixed with source
pattern counts. `array_compose` is reported once, in the `elementwise` line (and
as the last fusion summary field in `fusion-stats`), not as a separate Core rule
line; if an older stats stream contains a standalone `core array_compose` line
the parser records it under `ignored_array_compose_duplicate` instead of
double-counting it. `fusion-stats` is a per-build summary and is not added to
`core_applied`. The registry order distinguishes `range_map_array` (position 15,
`Stats::map_range`) from `range_map` (position 16, `Stats::range_map`).
`ir_stats.lir_stages` keeps all LIR fields per stage.

### Hotspots, baselines and pattern categories

`manifest.json` maps `fannkuch-redux` (`flip`, `shift`, `count_flips`, `next`),
`n-body` (`energy`, `positions`, `velocities`) and `binary-trees` (`build`,
`check`, `sum_checks`), plus the probes. Symbol matching strips the `e<N>_`
prefix and compiler clone suffixes and also matches the state-machine
`_sm`/`_resume` variants of a suspending function, so the real body of
`probe_any` (`e190_main_closure0_sm`) is counted instead of only its trivial
wrapper. `probe_mono.emel` now reads arguments from `Std.Process.Args` and is
not constant-folded.

The baselines preserve the observable Emela contract:

- `baselines/fannkuch-redux.c` — uniquely owned arrays, proved loop invariants
  for `flip`/`shift`, a static `next_state` helper mirroring Emela's `next`
  hot loop and called by `main` (so the manifest `next` baseline symbol now
  exists); invalid arguments follow `Int.parse` and print
  `defect: the size is not a number` / exit 101, and valid `n < 1` reproduces
  the `Array.set` defect at position `n - 1`.
- `baselines/n-body.c` — compiled with the same emitted Float flags
  (`-ffp-contract=off`) and the same arithmetic order as the Emela source;
  uniquely owned fixed-size bodies and proved bounds. The harness checks equal
  printed rounded output, not raw Float bit patterns; no bit-exactness claim is
  made beyond shared flags and order. Invalid arguments follow the same defect
  path.
- `baselines/binary-trees.c` — same tree build/check/drop order; `malloc`/
  `free` is the baseline's memory strategy (Emela uses the runtime pool and RC
  drops), an allowed representation difference for pure data without `with` or
  finalizers. Invalid arguments follow the same defect path.
- `baselines/empty.c` — empty control for startup-time subtraction.

C-source rules and Core-dump rules are mapped to the six plan categories:

| Category | Generated-C rules | Core-dump rules |
|---|---|---|
| `mandatory_semantic` | `defect_check`, `defect_raise`, `with_release_call`, file-level `float_contract_guard` | `with_release`, `defect_raise` |
| `missing_proof` | `bounds_size`, `bounds_guarded_load`, `bounds_guarded_write`, `ownership_test`, `cow_set_fallback`, `range_size` | `array_size`, `array_get`, `array_set`, `bounds_if`, `ownership_unique` |
| `representation_abi` | `refcount_drop`, `refcount_dup`, `box_alloc`, `descriptor_use`, `closure_env_slot`, `any_boundary_call` (narrowed to `e<N>_..._any[_]*` calls), `generic_array_descriptor` | `any_type`, `cell_runtime`, `closure_env` |
| `backend_info_loss` | `opaque_string_runtime`, `opaque_array_runtime`, `opaque_float_runtime` | `external_host_call` |
| `optimization_stop_point` | `closure_indirect_call` | `indirect_call`, `let_lambda` |
| `measurement_policy` | no code patterns; policy inventory | no code patterns |

`plan_buckets` in the JSON maps the plan's residual buckets to rule ids with
explicit overlap (documented in `PLAN_BUCKET_RULES`):

| Plan bucket | Rule ids |
|---|---|
| `mandatory_checks` | `defect_check`, `defect_raise`, `with_release`, `with_release_call`, `float_contract_guard` |
| `rc_drop` | `refcount_drop`, `refcount_dup` |
| `box` | `box_alloc`, `descriptor_use`, `generic_array_descriptor`, `any_boundary_call`, `closure_env_slot` |
| `bounds_cow_checks` | `bounds_size`, `bounds_guarded_load`, `bounds_guarded_write`, `ownership_test`, `cow_set_fallback`, `range_size`, `array_size`, `array_get`, `array_set`, `bounds_if`, `ownership_unique` |
| `indirect_call` | `closure_indirect_call`, `indirect_call`, `let_lambda`, `closure_env` |
| `runtime_call` | `opaque_string_runtime`, `opaque_array_runtime`, `opaque_float_runtime`, `external_host_call` |
| `extra_memory_operations` | `box_alloc`, `descriptor_use`, `generic_array_descriptor`, `any_boundary_call`, `closure_env_slot`, `refcount_dup`, `refcount_drop`, `opaque_array_runtime`, `cell_runtime` (extra alloc/copy/descriptor/RC/array-runtime work) |

Pattern occurrences are evidence counts, not unique sites or instructions;
rules and buckets can overlap.

### Observed smoke output on this tree

Running the classifier with the compiler instrumentation and automatic
collection enabled (`IR_MEASURE_OUT=/tmp/...`) completed with exit code 0 and
`missing: []` for all three benchmarks and six probes, producing 9 Core dumps:

| Category | C patterns | Core patterns | Stats deopts |
|---|---:|---:|---:|
| `mandatory_semantic` | 62 | 20 | 0 |
| `missing_proof` | 70 | 74 | 438 |
| `representation_abi` | 135 | 38 | 121 |
| `backend_info_loss` | 19 | 0 | 0 |
| `optimization_stop_point` | 3 | 27 | 8330 |
| `measurement_policy` | 0 | 0 | 0 |

The parsed stats included `elementwise` lines (9 records; `deopt` sum 16),
`fusion-stats` (19 values, 9 records), and LIR deopts
(`array_loop_deopts` 10, `rc_borrow_deopts` 428, `sra_closure_deopts` 121).
Plan-bucket rule occurrences were: mandatory checks 82, RC/drop 91, box 44,
bounds/COW checks 144, indirect call 30, runtime call 19, extra memory
operations 192. For the deterministic `-fno-inline` analysis objects, the
hotspot static comparison (Emela vs baseline instructions / loads / stores /
code bytes) was: fannkuch `flip` 105/15/12/415 vs 17/2/5/57; `shift`
83/2/8/276 vs 10/0/3/33; `next` 145/24/21/617 vs 54/3/6/140; n-body
`energy` 161/32/20/668 vs 127/25/2/591; `positions` 113/17/18/439 vs
37/13/7/179; `velocities` 209/42/41/939 vs 60/11/5/264; binary-trees `check`
31/4/6/117 vs 19/4/2/62. These are static compiled-code observations on this
tree, not a runtime verdict.

## Emela-vs-C hot-loop instrument (`emela_vs_c.py`)

The script builds Emela native and the hand-written C baseline with the same
compiler and flags (read from the emitted `cc.flags`; default
`-std=c11 -O2 -ffp-contract=off -fno-strict-aliasing -pthread`, `-lm`).
Before timing it checks valid sizes and a set of invalid arguments
(`not-a-number`, `12.5`, leading whitespace, overflow, empty string) for equal
return code, stdout and stderr. If any invalid argument disagrees, the mismatch
is recorded in `missing`, `timing_skipped` is set, and valid-size checks, timing
and static metrics for that benchmark are skipped (and `--strict` fails).

Measured quantities:

- **Timing**: interleaved rounds with fixed shuffle seed and warmups. Each
  problem reports `full_program` wall/CPU medians (plus min/q1/q3 and ratio)
  and, when the empty-program control builds and runs (built with the same
  flags, measured interleaved in the same rounds), `startup_subtracted`
  medians and ratios. All timing is whole-program, not a hot-loop-only or
  cycle measurement; small sizes can even produce noisy/non-positive
  startup-subtracted values. No hot-loop claim in this document rests on
  timing; load-contaminated timings are not a verdict.
- **Static metrics**: production object totals for generated `main.c` and the
  baseline, linked executable `.text` size, and per-hotspot instruction/load/
  store/call/code-byte counts from a separate `-fno-inline` analysis object
  (production `-O2` inlines the named static hot functions). Load/store
  counts are a documented operand heuristic, not a hardware trace.
- **Deterministic basic-block proxy**: separate binaries built with
  `-fsanitize-coverage=trace-pc` plus a small counter object; counts dynamic
  basic-block executions and checks stdout against the production build. This
  is a deterministic proxy, not cycles; the Emela binary includes runtime
  startup.
- **Optional `perf`**: with `--perf`, `perf stat -x , -e instructions,cycles`
  runs for both sides. `perf` is absent locally, so `--perf` exits 2 with
  `missing required tool(s): perf` and the reason; no hardware counters are
  claimed. `--strict` is an `emela_vs_c.py` option only and exits 3 if its
  `missing` list is non-empty.

Observed smoke on this machine: `emela_vs_c.py fannkuch-redux --sizes 8
--rounds 1 --warmups 0 --strict` completed with exit code 0 and no missing
entries; invalid arguments agreed (5 cases, rc 101, exact defect stderr),
static metrics were as above, and the basic-block proxy was 7,618,814 (Emela)
vs 1,811,683 (baseline). The small-size whole-program medians were 5.25 ms
vs 2.83 ms under current load (startup-subtracted 4.31 ms vs 1.83 ms); these
are smoke observations only, not quiescent benchmark conclusions.

## Input-dependent corpus (`benchmark/corpus/`)

`benchmark/corpus/` contains ten single-file programs with runtime arguments:
List/Map (`map_update_sweep`, `list_pipeline`), strings (`string_scan`),
numeric arrays (`array_axpy`, `array_reduce`), closures (`closure_pipeline`),
effects/tasks (`handler_chain`, `task_workers`) and WASM/JS boundary
(`boundary_tasks_strings`, `bytes_roundtrip`). `benchmark/corpus/README.md`
lists arguments, defaults, purpose and why each is not closed.

The repeatable integration path is `benchmark/ir-measurement/run_corpus.py`
with `benchmark/corpus/cases.json` (`args`, `smoke_args`, descriptions):

```console
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-corpus \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/run_corpus.py --list
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-corpus \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/run_corpus.py --smoke \
  --targets native,js,wasm --rounds 1 --warmups 0 \
  --out /tmp/emela-corpus/results.json
```

`run_corpus.py` runs `emela check`, builds each target, checks stdout equality
across targets, reports interleaved wall/CPU medians per target, fails clearly
if a requested target tool is missing, and records per-case failures in JSON.
Observed on this tree: all 10 corpus programs and 6 probes passed `emela check`;
the all-target smoke run above completed with exit code 0, all 10 cases
`check=ok`, all target builds succeeded and `output_agree=True` for every case
(the documented smoke outputs in `benchmark/corpus/README.md` agree across
native, JS and WASM). No claim is made that ten programs cover every shape.

## Known limitations and unmeasured items

- **Hardware cycles/instructions are unavailable locally.** `perf` is not
  installed; `--perf` fails clearly. The deterministic basic-block proxy and
  static disassembly counts are available instead; wall/CPU timing is
  whole-program (plus empty-control subtraction) and load-sensitive.
- **Float bit exactness is not separately verified.** n-body's observable
  stdout is a rounded value; the harness verifies equal stdout/stderr/rc and
  uses the same `-ffp-contract=off` flags and arithmetic order, but it does not
  compare raw Float bits. No stronger bit-exactness claim is made.
- **Core/stats evidence comes from instrumentation in the current compiler.**
  The `crates/emela-ir` crate is not yet wired into lowering/backends; its
  fact/keep-kill/derive verification metrics are not part of the compiler stats. Rebuilding `emela` after instrumentation changes is required; env
  variables are off by default. `collect_stats.py` also still exists for the
  broad WASM/JS corpora.
- **Static metrics are compiler- and flag-dependent.** Per-hotspot counts use
  a separate `-fno-inline` analysis object; production inlining removes named
  symbols. Loads/stores are a heuristic over operands, not an executed memory
  trace; code sizes are for the stated GCC/flags.
- **WASM/JS fuel/pages are not implemented in `emela_vs_c.py`.** The corpus
  runner runs WASM/JS programs and reports wall/CPU medians; wasmtime fuel and
  peak pages remain the separate method in
  `docs/ir-optimization-wasmagg-ab.md`.
- **Baseline contract is a proof sketch.** Each baseline documents why
  bounds/ownership checks are redundant or where memory strategy differs
  (`binary-trees` uses `malloc`/`free`); invalid argument behavior is matched
  for the benchmark input parser, not proven for arbitrary Emela programs.
- **Pattern rules are classification evidence.** Source regex rules and the plan
  buckets can overlap; `mandatory_semantic` conservatively counts defect and
  release operations; `measurement_policy` is a deterministic policy inventory
  (benchmark count, corpus count, default flags, instrumentation presence),
  not an instruction residual. Stats deopts and applied counts have different
  units and are kept separate.
- **Reproduction artifacts.** The new scripts default `IR_MEASURE_OUT` to
  `/tmp/emela-ir-measurement-results` (the older scripts in this directory keep
  `ir-measurement-results`); the commands in this document pass explicit
  `/tmp/emela-measure`/`/tmp/emela-corpus` paths. Scripts set
  `sys.dont_write_bytecode = True` before importing local modules and the
  documented `py_compile`/unittest commands redirect or disable bytecode caches
  (`PYTHONPYCACHEPREFIX`/`python3 -B`), so a run leaves no pycache in the tree.
  `benchmark/run.py` writes only its ignored `benchmark/build` and
  `benchmark/results`.

## Reproduction

```console
cargo build --bin emela

# Real residual classification (auto-collects Core dumps + stats for
# benchmarks/probes under the explicit /tmp output directory)
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-measure \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/classify_residual.py \
  --out /tmp/emela-measure/classification.json

# Optional: parse externally produced dumps/stats and skip auto collection
#   ... classify_residual.py --core-dir <dumps> --stats-dir <stats> \
#       --no-collect-evidence --out /tmp/emela-measure/classification.json

# Emela-vs-C native instrument
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-measure \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/emela_vs_c.py --check-tools
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-measure \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/emela_vs_c.py fannkuch-redux \
  --sizes 8 --rounds 1 --warmups 0 --strict \
  --out /tmp/emela-measure/emela-vs-c.json
# Optional hardware counters (requires perf; fails clearly if absent):
#   ... emela_vs_c.py n-body --perf --strict

# Input-dependent corpus check/build/run path
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-corpus \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/run_corpus.py --smoke \
  --targets native,js,wasm --rounds 1 --warmups 0 \
  --out /tmp/emela-corpus/results.json

# Script tests and syntax checks
PYTHONPYCACHEPREFIX=/tmp/emela-pycache python3 -m py_compile \
  benchmark/ir-measurement/ir_fact_common.py \
  benchmark/ir-measurement/classify_residual.py \
  benchmark/ir-measurement/emela_vs_c.py \
  benchmark/ir-measurement/run_corpus.py \
  benchmark/ir-measurement/tests/test_ir_fact_scripts.py
python3 -B -m unittest discover -s benchmark/ir-measurement/tests -v
for f in $(find benchmark/corpus benchmark/ir-measurement/probes -name '*.emel'); do
  target/debug/emela check "$f" || exit 1
done
```

The supported full benchmark workflow (`python3 benchmark/run.py ...`) is
unchanged; see `benchmark/README.md`.
