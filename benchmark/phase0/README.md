# Phase 0 measurement scripts

The scripts that produced the measurements in
`docs/ir-optimization-phase0.md`. They are kept for reproducibility;
the benchmark harness in `benchmark/run.py` remains the supported
measurement path.

Environment variables:

- `PHASE0_WT` — repository root (default: current directory)
- `PHASE0_EMELA` — path to the `emela` binary (default: `target/debug/emela`)
- `PHASE0_OUT` — results directory (default: `phase0-results`)
- `PHASE0_PROBES` — probes directory (default: `benchmark/phase0/probes` under `PHASE0_WT`)

- `phase0_measure.py` — builds benchmarks and corpus programs, records
  sizes, build times and interleaved runtime medians.
- `phase0_stats.py` — collects `PHASE0_STATS` / dump lines per program build.
- `phase0_aggregate.py` — aggregates a `phase0_stats.py` output file.
- `phase0_any.py` — counts `Type::Any` occurrences in Core dumps.
- `phase0_residual.py` — counts residual patterns in final Core dumps.
- `probes/` — the probe programs used by `phase0_stats.py`.
