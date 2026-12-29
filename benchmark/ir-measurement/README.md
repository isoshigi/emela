# IR measurement scripts

The scripts that produced the measurements in
`docs/ir-optimization-measurement.md`. They are kept for reproducibility;
the benchmark harness in `benchmark/run.py` remains the supported
measurement path.

Environment variables:

- `IR_MEASURE_WT` — repository root (default: current directory)
- `IR_MEASURE_EMELA` — path to the `emela` binary (default: `target/debug/emela`)
- `IR_MEASURE_OUT` — results directory (default: `ir-measurement-results`)
- `IR_MEASURE_PROBES` — probes directory (default: `benchmark/ir-measurement/probes` under `IR_MEASURE_WT`)

- `measure.py` — builds benchmarks and corpus programs, records
  sizes, build times and interleaved runtime medians.
- `collect_stats.py` — collects `IRMEASURE_STATS` / dump lines per program build.
- `aggregate_stats.py` — aggregates a `collect_stats.py` output file.
- `count_any.py` — counts `Type::Any` occurrences in Core dumps.
- `count_residual.py` — counts residual patterns in final Core dumps.
- `probes/` — the probe programs used by `collect_stats.py`.

## IR fact-preserving measurement tools

These tools implement the measurement half of the IR fact-preserving
redesign; the full method, categories and limitations are in
`docs/ir-fact-preserving-measurement.md`.

- `classify_residual.py` — compares benchmark hot loops and probes with the
  hand-written C baselines in `baselines/` and classifies residual work into the
  plan categories plus explicit `plan_buckets`. It reads generated C from
  `emela compiler emit --target native`; with a built `emela` it also builds the
  selected benchmarks/probes with `IRMEASURE_STATS=1` and
  `IRMEASURE_DUMP_CORE=<file>` and parses the real Core dumps and Core/LIR
  stats. It writes deterministic JSON (sorted keys, no timestamp) to
  `IR_MEASURE_OUT/ir-residual-classification.json` unless `--out` is given.
  Unavailable sources are listed in `missing` with reasons.
- `emela_vs_c.py` — builds each benchmark for Emela native and for the
  hand-written C baseline with the same compiler and emitted `cc.flags`, checks
  valid-size and invalid-argument stdout/stderr/exit-code agreement, reports
  interleaved whole-program timing plus empty-control startup-subtracted
  timing, static instructions/loads/stores/code size (production object and a
  separate `-fno-inline` analysis object for per-hotspot symbols), a
  deterministic basic-block proxy (`-fsanitize-coverage=trace-pc`), and
  optional `perf stat` instructions/cycles. `--strict` belongs to this script
  and exits 3 if any metric is in `missing`.
- `run_corpus.py` — repeatable check/build/run/timing path for
  `benchmark/corpus/` using `benchmark/corpus/cases.json`; checks target tools
  before building and supports `--targets native,js,wasm`, `--smoke`,
  `--check-only` (only `emela` is required in check-only mode), `--list`.
- `manifest.json` — benchmark/probe projects, baseline files, sizes and
  hotspot symbol mappings used by the scripts.
- `baselines/*.c` — hand-written C baselines preserving the observable Emela
  contract (documented in each file); `empty.c` is the startup control. The
  fannkuch baseline includes the `next_state` hot helper.
- `tests/test_ir_fact_scripts.py` — unit and end-to-end tests for parsers,
  baselines, CLIs and the real compiler instrumentation.

### Measurement instrumentation and environment

The compiler has env-gated, silent-by-default instrumentation used by the
classifier's automatic evidence collection:

- `IRMEASURE_STATS=1` (or `true`; `0` disables) prints `IRMEASURE core <rule> applied=... deopt=...`,
  `IRMEASURE core elementwise ...`, `IRMEASURE core fusion-stats [...]` and
  `IRMEASURE lir-(flow|mid|heap) Stats { ... }` lines to stderr.
- `IRMEASURE_DUMP_CORE=<path>` writes the final monomorphic Core IR dump.

Additional environment variables (in addition to the existing ones above):

- `IR_MEASURE_CC` — C compiler (default `EMELA_CC` if set, otherwise `cc`)
- `IR_MEASURE_OBJDUMP` — objdump (default `objdump`)
- `IR_MEASURE_PERF` — perf (default `perf`; required only with `--perf`)
- `IR_MEASURE_WASMTIME` — wasmtime (default `EMELA_WASMTIME` if set, otherwise `wasmtime`)
- `IR_MEASURE_NODE` — node for corpus JS runs (default `node`)
- `IR_MEASURE_MANIFEST` — manifest path (default
  `benchmark/ir-measurement/manifest.json` under `IR_MEASURE_WT`)

Prerequisites: a built `emela` binary (`cargo build --bin emela`, including
the measurement instrumentation), a C11 compiler, GNU binutils `objdump`,
Python 3.9+. `perf` is optional and only required when `--perf` is passed;
`run_corpus.py` checks requested native/js/wasm tools and exits non-zero with
the missing prerequisite before building. `emela_vs_c.py --check-tools` prints
the tool table and exits non-zero if a required tool is missing. The new
scripts default `IR_MEASURE_OUT` to `/tmp/emela-ir-measurement-results` (the
older scripts keep `ir-measurement-results`); commands below still pass an
explicit `/tmp` path so reproduction creates no worktree artifacts.

```console
cargo build --bin emela
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-measure \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/emela_vs_c.py --check-tools
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-measure \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/emela_vs_c.py fannkuch-redux \
  --sizes 8 --rounds 1 --warmups 0 --strict \
  --out /tmp/emela-measure/emela-vs-c.json
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-measure \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/classify_residual.py \
  --out /tmp/emela-measure/classification.json
IR_MEASURE_WT=$PWD IR_MEASURE_OUT=/tmp/emela-corpus \
  IR_MEASURE_EMELA=$PWD/target/debug/emela \
  python3 benchmark/ir-measurement/run_corpus.py --smoke \
  --targets native,js,wasm --rounds 1 --warmups 0 \
  --out /tmp/emela-corpus/results.json
PYTHONPYCACHEPREFIX=/tmp/emela-pycache python3 -m py_compile \
  benchmark/ir-measurement/ir_fact_common.py \
  benchmark/ir-measurement/classify_residual.py \
  benchmark/ir-measurement/emela_vs_c.py \
  benchmark/ir-measurement/run_corpus.py \
  benchmark/ir-measurement/tests/test_ir_fact_scripts.py
python3 -B -m unittest discover -s benchmark/ir-measurement/tests -v
```
