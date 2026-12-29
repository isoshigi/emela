# Input-dependent performance corpus

The three reference benchmarks (`n-body`, `fannkuch-redux`, `binary-trees`) are
useful for comparing compilers, but they are closed enough that compile-time
evaluation or shape specialization can remove the work being measured. This
corpus is the input-dependent complement called for by the IR fact-preserving
plan: every program reads its size, repetition count or string input from
command-line arguments, so loop bounds, collection shapes and values are not
known at compile time.

The programs are single-file Emela sources. They use only portable library
modules (`Std.Array`, `Std.Map`, `Std.Task`, `Std.State`, `Std.Bytes`,
`Std.Console`, `Std.Process`), avoid target-specific host externals and avoid
constructs the native target does not support (`String.length`)
so they build for native, JS and WASM.

## Layout and workloads

| Program | Category | Arguments (defaults) | Purpose / why it is not closed |
|---|---|---|---|
| `list_map/map_update_sweep.emel` | List / Map | `keys` (512), `passes` (4) | Builds a `Map[Int, Int]`, runs `Map.insert`, `Map.update` and `Map.remove` sweeps, and folds a lookup checksum. Key count and sweep count come from `Args`; tree shape and update/removal count are runtime-dependent. |
| `list_map/list_pipeline.emel` | List | `length` (2000), `rounds` (10) | Traverses `List.range`, filters and maps it with closures, then builds and folds slices per round. List length and number of traversals are runtime inputs. |
| `strings/string_scan.emel` | Strings | `tokens` (2000), `rounds` (20), `separator` (`":"`) | Builds a text from numeric tokens, joins/splits it with a runtime separator, counts `String.byte_size`/`String.contains`, and appends to it each round. Both the string content and separator are runtime-dependent. |
| `numeric/array_axpy.emel` | Numeric arrays | `length` (4096), `rounds` (50), `scale` (7) | Builds `Array[Float]` values from a runtime length and repeatedly updates the array with `Array.set` in a loop (`y += (scale/8) * x`), exercising bounds and ownership/COW paths. Sizes, repetitions and factor come from arguments. |
| `numeric/array_reduce.emel` | Numeric arrays | `length` (8192), `rounds` (50), `weight` (3) | Maps an array through a capturing closure and folds the squares per round. Length, repetitions and factor are runtime inputs, so the map/fold loops and captured values cannot be folded away. |
| `closures/closure_pipeline.emel` | Closures | `count` (256), `rounds` (50), `seed` (11) | Creates `count` closures capturing runtime values, then applies each through a higher-order `apply` function for `rounds` waves. Closure count, captures and repetitions come from arguments. |
| `effects_tasks/handler_chain.emel` | Effects / tasks | `count` (500), `rounds` (20) | Opens a custom `Affine` handler around a loop calling its effect operation; the handler `release` increments an outer `State[Int]`, and the result prints both the checksum and observable release count. Work count and number of scopes are runtime-dependent. |
| `effects_tasks/task_workers.emel` | Effects / tasks | `workers` (4), `inner` (2000), `rounds` (10) | Starts `workers` tasks in a `with tasks = Tasks()` group per round, joins them in order, and adds their loop results. Worker count, inner loop length and number of task groups are runtime inputs. |
| `wasm_js/boundary_tasks_strings.emel` | WASM / JS boundary | `workers` (4), `tokens` (200), `rounds` (5) | Tasks return `String` values through the generic task boundary; joined strings are UTF-8 encoded with `Bytes` and split/measured per round. Exercises the `Task[String]` boundary, string concatenation and `Bytes` lowering on all targets, with runtime shapes. |
| `wasm_js/bytes_roundtrip.emel` | WASM / JS boundary | `tokens` (512), `rounds` (20), `modulus` (251) | Builds a UTF-8 string with multi-byte content, encodes/hex-encodes/decodes it through `Bytes` in a loop. Token count, modulus and repetitions are runtime inputs. |

All programs write a deterministic checksum line (or two values) to standard
output. They have no side effects other than printing, no clock/random input,
and no target-specific external definitions. With the same arguments they
should print the same output on native, JS and WASM.

## Build and run

Build the compiler once from the repository root:

```console
cargo build --bin emela
```

Check any program without compiling:

```console
target/debug/emela check benchmark/corpus/numeric/array_axpy.emel
```

Build and run on a target, with arguments after the executable or module:

```console
# Native (requires a C11 compiler as `cc`; see `emela doctor`)
target/debug/emela build --target native --out-dir /tmp/emela-axpy benchmark/corpus/numeric/array_axpy.emel
/tmp/emela-axpy/main 64 3 5

# JS (requires node)
target/debug/emela build --target js --out-dir /tmp/emela-axpy-js benchmark/corpus/numeric/array_axpy.emel
node /tmp/emela-axpy-js/main.mjs 64 3 5

# WASM (requires wasmtime 49 or later with component-model preview 3)
target/debug/emela build --target wasm --out-dir /tmp/emela-axpy-wasm benchmark/corpus/numeric/array_axpy.emel
wasmtime run -S p3=y /tmp/emela-axpy-wasm/main.wasm 64 3 5
```

Examples for the other inputs (all arguments are optional; defaults are in the
table above):

```console
target/debug/emela build --target js --out-dir /tmp/corpus-string benchmark/corpus/strings/string_scan.emel
node /tmp/corpus-string/main.mjs 20 3 ,
target/debug/emela build --target js --out-dir /tmp/corpus-handler benchmark/corpus/effects_tasks/handler_chain.emel
node /tmp/corpus-handler/main.mjs 10 3
target/debug/emela build --target js --out-dir /tmp/corpus-tasks benchmark/corpus/effects_tasks/task_workers.emel
node /tmp/corpus-tasks/main.mjs 2 20 2
```

## Running the corpus as a measurement

`cases.json` in this directory lists the measurement arguments (`args`) and
small validation arguments (`smoke_args`) for every program. The repeatable
runner is `benchmark/ir-measurement/run_corpus.py`:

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

`--check-only` runs only `emela check` and requires only the `emela` binary
(target tools are not needed in that mode); without `--smoke` the cases use
`args`. When building/running, the runner checks requested target tools (cc,
node, wasmtime) before building, fails clearly with the missing prerequisite,
writes JSON under
`IR_MEASURE_OUT`, and reports per-case builds, outputs, cross-target output
agreement and interleaved wall/CPU medians. It does not measure cycles or
WASM fuel/pages.

## Validation performed

On the change that added the corpus (2026-12-29, `emela 0.30.0-dev+ce26a65`
from `cargo build --bin emela` in this tree):

- `target/debug/emela check <file>` succeeded with exit code 0 for all ten
  programs listed above.
- All ten programs built with
  `target/debug/emela build --target native|js|wasm --out-dir <dir> <file>`
  and ran successfully with the following smoke inputs. Outputs were identical
  across native, JS and WASM. The same smoke set was subsequently run through
  `benchmark/ir-measurement/run_corpus.py --smoke --targets native,js,wasm
  --rounds 1 --warmups 0 --out /tmp/emela-corpus/results.json`: exit code 0,
  all `check=ok`, all targets built, `output_agree=True` for every case:

| Program | Smoke arguments | Observed output |
|---|---|---|
| `list_map/map_update_sweep.emel` | `20 2` | `16 514` |
| `list_map/list_pipeline.emel` | `100 3` | `19038` |
| `strings/string_scan.emel` | `20 3 ,` | `49 246` |
| `numeric/array_axpy.emel` | `64 3 5` | `58938` |
| `numeric/array_reduce.emel` | `64 3 5` | `82604` |
| `closures/closure_pipeline.emel` | `8 3 5` | `657` |
| `effects_tasks/handler_chain.emel` | `10 3` | `710 3` |
| `effects_tasks/task_workers.emel` | `2 20 2` | `3192` |
| `wasm_js/boundary_tasks_strings.emel` | `2 10 2` | `279` |
| `wasm_js/bytes_roundtrip.emel` | `20 2 17` | `528` |

The commands can be reproduced with the build/run commands above.
`run_corpus.py` additionally reports whole-program wall/CPU medians (loaded or
unloaded machine, not cycle counts); those timings are measurements of the
whole program on each target, not hot-loop or benchmark verdicts. Run larger
inputs with each target for local comparisons, for example
`array_axpy.emel 4096 50 7` or `map_update_sweep.emel 512 4`.
