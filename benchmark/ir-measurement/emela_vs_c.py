#!/usr/bin/env python3
"""Compare Emela benchmark hot loops with hand-written C baselines.

For each benchmark in `benchmark/ir-measurement/manifest.json` this script:

  * builds the Emela native executable and the hand-written C baseline with the
    same C compiler and the same flags as `emela build --target native`
    (`-std=c11 -O2 -ffp-contract=off -fno-strict-aliasing -pthread`);
  * checks stdout, stderr and return code agreement at every measured size and
    at a set of invalid arguments (which must follow Emela's defect path);
    if invalid-argument behaviour disagrees, valid-size checks, timing and
    static metrics for that benchmark are skipped and a `missing` entry is
    recorded;
  * runs interleaved rounds and reports whole-program wall and child-CPU
    medians, min/q1/q3, plus medians with an empty-program startup control
    subtracted per side;
  * takes the C flags from the compiler's emitted `cc.flags` (and records any
    drift from the documented default `C_FLAGS`);
  * reports static instruction, load/store, call and code-size metrics from
    `objdump -d`/`objdump -t`:
      - whole-translation-unit and `.text` sizes from the production build;
      - per-hotspot metrics from a separate `-fno-inline` analysis object, since
        production optimization may inline the named hot functions;
  * reports a deterministic dynamic proxy: basic-block executions counted by a
    `-fsanitize-coverage=trace-pc` build of both programs (separate binaries,
    not used for timing);
  * if `--perf` is given, also collects `instructions` and `cycles` via
    `perf stat` (fails clearly if perf is missing or cannot measure).

Missing optional metrics are written to the `missing` list with the concrete
reason. Required tools are checked before doing any work; use `--check-tools`
to inspect availability, and `--require-tools perf` (for example) to make an
optional tool mandatory.

Environment variables: IR_MEASURE_WT, IR_MEASURE_OUT, IR_MEASURE_EMELA,
IR_MEASURE_CC, IR_MEASURE_OBJDUMP, IR_MEASURE_PERF, IR_MEASURE_MANIFEST.
"""
from __future__ import annotations

import argparse
import json
import os
import platform
import random
import re
import shutil
import statistics
import sys
sys.dont_write_bytecode = True  # keep documented runs free of __pycache__
import tempfile
from pathlib import Path
from typing import Any, Sequence

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ir_fact_common as common  # noqa: E402


def parse_sizes(text: str | None) -> list[int] | None:
    if text is None:
        return None
    out = []
    for part in text.split(","):
        part = part.strip()
        if not part:
            continue
        out.append(int(part))
    if not out:
        raise argparse.ArgumentTypeError("--sizes must list integers")
    return out


def check_invalid_arguments(emela_exe: Path, base_exe: Path,
                            invalid_args: list[str]) -> list[dict[str, Any]]:
    """Compare observable behaviour for each invalid argument."""
    records = []
    for arg in invalid_args:
        inv_em = common.run_timed([str(emela_exe), arg])
        inv_ba = common.run_timed([str(base_exe), arg])
        agree = (
            inv_em["rc"] == inv_ba["rc"]
            and inv_em["stdout"] == inv_ba["stdout"]
            and inv_em["stderr"] == inv_ba["stderr"]
        )
        records.append({
            "arg": arg,
            "emela": {"rc": inv_em["rc"], "stdout": inv_em["stdout"], "stderr": inv_em["stderr"]},
            "baseline": {"rc": inv_ba["rc"], "stdout": inv_ba["stdout"], "stderr": inv_ba["stderr"]},
            "agree": agree,
        })
    return records


def summarize_samples(samples: list[dict[str, Any]]) -> dict[str, Any]:
    walls = [s["wall"] for s in samples]
    cpus = [s["cpu"] for s in samples if s["cpu"] is not None]
    peaks = [s["peak"] for s in samples if s["peak"] is not None]
    if len(walls) > 1:
        q = statistics.quantiles(walls, n=4)
        q1, q3 = q[0], q[2]
    else:
        q1 = q3 = walls[0]
    return {
        "n": len(walls),
        "wall_median": statistics.median(walls),
        "wall_min": min(walls),
        "wall_q1": q1,
        "wall_q3": q3,
        "cpu_median": statistics.median(cpus) if cpus else None,
        "peak_bytes_median": statistics.median(peaks) if peaks else None,
        "samples_wall": [round(w, 6) for w in walls],
    }


def text_section_size(objdump: str, obj: Path) -> int | None:
    res = common.build_timed([objdump, "-h", str(obj)])
    if res["rc"] != 0:
        return None
    for line in res["stdout"].splitlines():
        m = re.match(r"^\s*\d+\s+\.text\s+([0-9a-fA-F]+)\s+", line)
        if m:
            return int(m.group(1), 16)
    return None


def whole_object_metrics(objdump: str, obj: Path) -> dict[str, Any]:
    funcs = common.disassemble_object(objdump, obj)
    return {
        "symbols": len(funcs),
        "instructions": sum(f.instructions for f in funcs.values()),
        "loads": sum(f.loads for f in funcs.values()),
        "stores": sum(f.stores for f in funcs.values()),
        "calls": sum(f.calls for f in funcs.values()),
        "indirect_calls": sum(f.indirect_calls for f in funcs.values()),
        "text_bytes": text_section_size(objdump, obj),
        "code_bytes_sum": sum(f.code_bytes or 0 for f in funcs.values()),
    }


def round_summary(s: dict[str, Any]) -> dict[str, Any]:
    return {
        "median_ms": s["wall_median"] * 1e3 if s["wall_median"] is not None else None,
        "min_ms": s["wall_min"] * 1e3 if s["wall_min"] is not None else None,
        "cpu_median_ms": s["cpu_median"] * 1e3 if s["cpu_median"] is not None else None,
        "peak_bytes": s["peak_bytes_median"],
    }


def check_tool_table(required_names: Sequence[str], specs: dict[str, str], root: Path) -> tuple[dict[str, Any], list[str]]:
    statuses = {}
    missing = []
    # Report every known tool; mark only names in required_names as required-missing.
    for name, spec in specs.items():
        statuses[name] = common.tool_status(name, spec, root)
    for name in required_names:
        if not statuses[name]["found"] and name not in missing:
            missing.append(name)
    return statuses, missing


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problems", nargs="*", help="benchmark names (default: all in manifest)")
    ap.add_argument("--manifest", type=Path, default=None)
    ap.add_argument("--sizes", type=str, default=None,
                    help="comma-separated sizes overriding the manifest sizes")
    ap.add_argument("--rounds", type=int, default=5)
    ap.add_argument("--warmups", type=int, default=1)
    ap.add_argument("--out", type=Path, default=None, help="JSON output path (default OUT/emela-vs-c.json)")
    ap.add_argument("--no-basic-blocks", action="store_true",
                    help="skip the deterministic basic-block proxy build")
    ap.add_argument("--perf", action="store_true",
                    help="also measure instructions/cycles with perf stat")
    ap.add_argument("--check-tools", action="store_true",
                    help="print tool availability and exit non-zero if required tools are missing")
    ap.add_argument("--require-tools", default="emela,cc,objdump",
                    help="comma-separated required tools (default: emela,cc,objdump)")
    ap.add_argument("--strict", action="store_true",
                    help="emela_vs_c.py only: exit 3 if any metric is recorded as missing")
    ap.add_argument("--emela", default=None)
    ap.add_argument("--cc", default=None)
    ap.add_argument("--objdump", default=None)
    ap.add_argument("--perf-bin", default=None)
    args = ap.parse_args(argv)

    root = common.root_dir()
    out_base = common.out_dir()
    out_base.mkdir(parents=True, exist_ok=True)
    out_path = args.out or (out_base / "emela-vs-c.json")
    if not out_path.is_absolute():
        out_path = Path.cwd() / out_path

    specs = {
        "emela": args.emela or common.emela_spec(),
        "cc": args.cc or common.cc_spec(),
        "objdump": args.objdump or common.objdump_spec(),
        "perf": args.perf_bin or common.perf_spec(),
    }
    required = [n.strip() for n in args.require_tools.split(",") if n.strip()]
    if args.perf and "perf" not in required:
        required.append("perf")
    for n in required:
        if n not in specs:
            ap.error(f"--require-tools names unknown tool {n!r} (known: {', '.join(specs)})")
    statuses, missing_tools = check_tool_table(required, specs, root)
    if args.check_tools:
        print(json.dumps({"tools": statuses, "required": required, "missing_required": missing_tools}, indent=1, sort_keys=True))
        if missing_tools:
            print("missing required tool(s): " + ", ".join(missing_tools), file=sys.stderr)
            return 2
        return 0
    if missing_tools:
        print("error: missing required tool(s): " + ", ".join(missing_tools), file=sys.stderr)
        for n in missing_tools:
            print("  " + str(statuses[n]["reason"]), file=sys.stderr)
        return 2

    emela_path = statuses["emela"]["path"]
    cc_path = statuses["cc"]["path"]
    objdump_path = statuses["objdump"]["path"]
    perf_path = statuses.get("perf", {}).get("path")
    assert emela_path and cc_path and objdump_path

    manifest = common.load_manifest(args.manifest)
    benchmarks = manifest.get("benchmarks", {})
    names = args.problems if args.problems else list(benchmarks)
    unknown = [p for p in names if p not in benchmarks]
    if unknown:
        ap.error(f"unknown benchmark(s): {', '.join(unknown)}")
    sizes_override = parse_sizes(args.sizes)

    result: dict[str, Any] = {
        "schema": 1,
        "env": {
            "emela": statuses["emela"].get("version"),
            "cc": statuses["cc"].get("version"),
            "objdump": statuses["objdump"].get("version"),
            "perf": statuses.get("perf", {}).get("version"),
            "cpu": platform.machine(),
            "platform": platform.platform(),
            "c_flags": list(common.C_FLAGS),
            "analysis_flags": list(common.ANALYSIS_FLAGS),
            "rounds": args.rounds,
            "warmups": args.warmups,
        },
        "tools": statuses,
        "benchmarks": {},
        "missing": [],
    }
    missing = result["missing"]

    # Empty-program startup control, built once and measured interleaved with each
    # benchmark's timing rounds so whole-program medians can be reported both raw
    # and with startup subtracted.
    startup_cmds: dict[str, list[str]] = {}
    startup_builds: dict[str, Any] = {}
    empty_out = out_base / "build" / "_empty"
    if empty_out.exists():
        shutil.rmtree(empty_out)
    empty_out.mkdir(parents=True)
    empty_project = root / "benchmark" / "problems" / "empty" / "emela"
    empty_emit = common.emit_native_c(emela_path, empty_project, empty_out / "csrc")
    empty_flags = common.compiler_c_flags(empty_emit) if empty_emit["ok"] else list(common.C_FLAGS)
    empty_emela = common.build_native_emela(emela_path, empty_project, empty_out / "emela")
    empty_baseline_src = root / "benchmark" / "ir-measurement" / "baselines" / "empty.c"
    empty_base_exe = empty_out / "baseline" / "main"
    empty_baseline_src.parent.mkdir(parents=True, exist_ok=True)
    empty_base_dir = empty_out / "baseline"
    empty_base_dir.mkdir(parents=True, exist_ok=True)
    empty_base_res = common.build_timed(
        [cc_path, *empty_flags, str(empty_baseline_src), "-o", str(empty_base_exe), "-lm"])
    startup_builds = {
        "emela": {k: empty_emela[k] for k in ("ok", "rc", "seconds", "bytes", "error")},
        "baseline-c": {
            "ok": empty_base_res["rc"] == 0 and empty_base_exe.exists(),
            "rc": empty_base_res["rc"],
            "seconds": empty_base_res["seconds"],
            "bytes": empty_base_exe.stat().st_size if empty_base_exe.exists() else None,
            "error": None if empty_base_res["rc"] == 0 else
            (empty_base_res["stderr"] or empty_base_res["stdout"]).strip()[-400:],
        },
        "build_flags": empty_flags,
    }
    result["startup_control"] = {"builds": startup_builds}
    if empty_emela["ok"] and empty_base_res["rc"] == 0 and empty_base_exe.exists():
        startup_cmds = {"emela": [str(empty_emela["executable"])], "baseline": [str(empty_base_exe)]}
    else:
        missing.append({"metric": "startup_control",
                        "reason": "empty-program control build failed; timing subtraction unavailable"})
    result["env"]["c_flags"] = empty_flags
    if empty_emit["ok"] and not common.compiler_flags_match_default(empty_emit):
        missing.append({
            "metric": "c_flags",
            "reason": f"emitted compiler flags {empty_flags} differ from documented "
                      f"default C_FLAGS {common.C_FLAGS}; using emitted flags",
        })

    for name in names:
        spec = benchmarks[name]
        project = root / spec["project"]
        baseline_src = root / spec["baseline"]
        sizes = sizes_override or spec.get("sizes", [])
        if not sizes:
            ap.error(f"no sizes for {name}: manifest has none and --sizes was not given")
        bdir = out_base / "build" / name
        if bdir.exists():
            shutil.rmtree(bdir)
        bdir.mkdir(parents=True)

        rec: dict[str, Any] = {
            "sizes": sizes,
            "builds": {},
            "outputs_agree": None,
            "runtime": {},
            "static": {},
            "basic_blocks": {},
            "perf": {},
        }
        result["benchmarks"][name] = rec

        # Build Emela native (also leaves main.c) and emit the source list for proxy builds.
        emela_build = common.build_native_emela(emela_path, project, bdir / "emela")
        rec["builds"]["emela-native"] = {
            k: emela_build[k] for k in ("ok", "rc", "seconds", "bytes", "main_c_bytes", "error")
        }
        if not emela_build["ok"]:
            missing.append({"metric": f"build:{name}:emela-native", "reason": emela_build["error"]})
            continue
        emela_exe = Path(emela_build["executable"])
        emela_main_c = Path(emela_build["main_c"])
        emit = common.emit_native_c(emela_path, project, bdir / "csrc")
        if not emit["ok"]:
            missing.append({"metric": f"emit:{name}", "reason": emit["error"]})
        problem_flags = common.compiler_c_flags(emit) if emit["ok"] else list(common.C_FLAGS)
        rec["flags"] = {
            "emitted": emit.get("flags") if emit["ok"] else None,
            "normalized": problem_flags,
            "matches_documented_c_flags": problem_flags == common.C_FLAGS,
        }
        if emit["ok"] and problem_flags != common.C_FLAGS:
            missing.append({
                "metric": f"c_flags:{name}",
                "reason": f"emitted compiler flags {problem_flags} differ from documented "
                          f"default C_FLAGS {common.C_FLAGS}; using emitted flags",
            })

        # Build hand-written C baseline with the same flags.
        base_dir = bdir / "baseline"
        base_dir.mkdir(parents=True, exist_ok=True)
        base_exe = base_dir / "main"
        base_cmd = [cc_path, *problem_flags, str(baseline_src), "-o", str(base_exe), "-lm"]
        base_res = common.build_timed(base_cmd)
        rec["builds"]["baseline-c"] = {
            "ok": base_res["rc"] == 0 and base_exe.exists(),
            "rc": base_res["rc"],
            "seconds": base_res["seconds"],
            "bytes": base_exe.stat().st_size if base_exe.exists() else None,
            "error": None if base_res["rc"] == 0 else (base_res["stderr"] or base_res["stdout"]).strip()[-500:],
        }
        if not rec["builds"]["baseline-c"]["ok"]:
            missing.append({"metric": f"build:{name}:baseline-c",
                            "reason": rec["builds"]["baseline-c"]["error"]})
            continue

        # Invalid-argument observable behaviour: both must take Emela's defect path.
        # If this disagrees, skip valid-size checks, timing and static metrics for this
        # benchmark rather than measuring a baseline with a different contract.
        invalid_args = ["not-a-number", "12.5", " 7", "999999999999999999999", ""]
        invalid_records = check_invalid_arguments(emela_exe, base_exe, invalid_args)
        for record in invalid_records:
            if not record["agree"]:
                inv_em = record["emela"]
                inv_ba = record["baseline"]
                missing.append({
                    "metric": f"invalid_argument:{name}:{record['arg']!r}",
                    "reason": f"invalid argument observable behaviour differs: emela rc={inv_em['rc']} "
                              f"stdout={inv_em['stdout'][:80]!r} stderr={inv_em['stderr'][:160]!r}; "
                              f"baseline rc={inv_ba['rc']} stdout={inv_ba['stdout'][:80]!r} "
                              f"stderr={inv_ba['stderr'][:160]!r}",
                })
        rec["invalid_arguments"] = invalid_records
        rec["invalid_arguments_agree"] = all(r["agree"] for r in invalid_records)
        if not rec["invalid_arguments_agree"]:
            rec["timing_skipped"] = "invalid-argument behaviour disagreed"
            print(f"error: invalid-argument check failed for {name}; skipping sizing/timing",
                  file=sys.stderr)
            continue

        # Output equality check for valid sizes: return code, stdout and stderr.
        agree = True
        expected: dict[int, str] = {}
        for size in sizes:
            r_em = common.run_timed([str(emela_exe), str(size)])
            r_ba = common.run_timed([str(base_exe), str(size)])
            if r_em["rc"] != 0 or r_ba["rc"] != 0:
                agree = False
                missing.append({
                    "metric": f"run:{name}:{size}",
                    "reason": f"emela rc={r_em['rc']} baseline rc={r_ba['rc']} "
                              f"emela_err={r_em['stderr'][-150:]!r} baseline_err={r_ba['stderr'][-150:]!r}",
                })
                break
            if r_em["stdout"] != r_ba["stdout"]:
                agree = False
                missing.append({
                    "metric": f"output:{name}:{size}",
                    "reason": "stdout differs between Emela and hand-written C baseline",
                })
                break
            if r_em["stderr"] != r_ba["stderr"]:
                agree = False
                missing.append({
                    "metric": f"stderr:{name}:{size}",
                    "reason": "stderr differs between Emela and hand-written C baseline",
                })
                break
            expected[size] = r_em["stdout"]
        rec["outputs_agree"] = agree
        if not agree:
            print(f"error: output check failed for {name}", file=sys.stderr)
            continue

        # Interleaved timing: whole program, with empty-program startup jobs shuffled in
        # so the control is subject to the same load conditions.
        jobs: list[tuple[int | None, str]] = [
            (size, side) for size in sizes for side in ("emela", "baseline")
        ]
        if startup_cmds:
            jobs += [(None, "emela"), (None, "baseline")]

        def run_command_for(size: int | None, side: str) -> list[str]:
            if size is None:
                return startup_cmds[side]
            return [str(emela_exe if side == "emela" else base_exe), str(size)]

        for size, side in jobs:
            cmd = run_command_for(size, side)
            for _ in range(max(0, args.warmups)):
                w = common.run_timed(cmd)
                if w["rc"] != 0:
                    missing.append({"metric": f"warmup:{name}:{size}:{side}",
                                    "reason": w["stderr"][-200:]})
                    break
        samples: dict[tuple[int | None, str], list[dict[str, Any]]] = {}
        rng = random.Random(20261229)
        for round_idx in range(args.rounds):
            order = list(jobs)
            rng.shuffle(order)
            for size, side in order:
                cmd = run_command_for(size, side)
                r = common.run_timed(cmd)
                if r["rc"] != 0:
                    missing.append({"metric": f"run:{name}:{size}:{side}",
                                    "reason": f"rc={r['rc']} {r['stderr'][-200:]}"})
                    continue
                if size is None:
                    if r["stdout"] != "":
                        missing.append({"metric": f"startup_output:{name}:{side}",
                                        "reason": "empty-program control wrote to stdout"})
                        continue
                elif r["stdout"] != expected[size]:
                    missing.append({"metric": f"run_output:{name}:{size}:{side}",
                                    "reason": "stdout changed during timing rounds"})
                    continue
                samples.setdefault((size, side), []).append({
                    "wall": r["wall"], "cpu": r["cpu"], "peak": r["peak"],
                })
        startup_summary: dict[str, Any] = {}
        for side in ("emela", "baseline"):
            if (None, side) in samples:
                startup_summary[side] = summarize_samples(samples[(None, side)])
        if startup_summary:
            rec["startup_control"] = startup_summary
            result["startup_control"][name] = startup_summary
        for size in sizes:
            if (size, "emela") not in samples or (size, "baseline") not in samples:
                continue
            em_s = summarize_samples(samples[(size, "emela")])
            ba_s = summarize_samples(samples[(size, "baseline")])
            rt_rec: dict[str, Any] = {
                "time_scope": "whole program (process start to exit), not only the hot loop; "
                              "startup_subtracted also reported when the empty control ran",
                "emela-native": em_s,
                "baseline-c": ba_s,
                "full_program": {
                    "emela": em_s,
                    "baseline": ba_s,
                    "ratios": {
                        "wall_median": em_s["wall_median"] / ba_s["wall_median"]
                        if ba_s["wall_median"] else None,
                        "cpu_median": (em_s["cpu_median"] / ba_s["cpu_median"])
                        if em_s["cpu_median"] and ba_s["cpu_median"] else None,
                    },
                },
            }
            if "emela" in startup_summary and "baseline" in startup_summary:
                st_e = startup_summary["emela"]
                st_b = startup_summary["baseline"]
                e_wall = em_s["wall_median"] - st_e["wall_median"]
                b_wall = ba_s["wall_median"] - st_b["wall_median"]
                e_cpu = (em_s["cpu_median"] - st_e["cpu_median"]
                         if em_s["cpu_median"] is not None and st_e["cpu_median"] is not None else None)
                b_cpu = (ba_s["cpu_median"] - st_b["cpu_median"]
                         if ba_s["cpu_median"] is not None and st_b["cpu_median"] is not None else None)
                rt_rec["startup_subtracted"] = {
                    "emela_wall_median": e_wall,
                    "baseline_wall_median": b_wall,
                    "emela_cpu_median": e_cpu,
                    "baseline_cpu_median": b_cpu,
                    "ratios": {
                        "wall_median": (e_wall / b_wall) if b_wall > 0 else None,
                        "cpu_median": (e_cpu / b_cpu) if e_cpu is not None and b_cpu is not None
                        and b_cpu > 0 else None,
                    },
                }
            rec["runtime"][str(size)] = rt_rec

        # Static metrics: production objects + -fno-inline analysis objects.
        analysis_flags = problem_flags + ["-fno-inline"]
        static_rec: dict[str, Any] = {
            "notes": "totals are from the production object; per-hotspot counts use a separate "
                     "-fno-inline analysis object because production optimization may inline hot functions",
            "flags": list(problem_flags),
            "analysis_flags": list(analysis_flags),
            "production": {},
            "hotspots": {},
        }
        obj_dir = bdir / "objects"
        obj_dir.mkdir(parents=True, exist_ok=True)
        prod_em_obj = obj_dir / "emela-production.o"
        prod_ba_obj = obj_dir / "baseline-production.o"
        em_prod = common.compile_source_to_object(cc_path, emela_main_c, prod_em_obj,
                                                  flags=problem_flags, include_dirs=[emela_main_c.parent])
        ba_prod = common.compile_source_to_object(cc_path, baseline_src, prod_ba_obj,
                                                  flags=problem_flags)
        if em_prod["ok"] and em_prod is not None:
            static_rec["production"]["emela"] = whole_object_metrics(objdump_path, prod_em_obj)
        else:
            missing.append({"metric": f"static_production:{name}:emela",
                            "reason": em_prod.get("error", "compile failed")})
        if ba_prod["ok"]:
            static_rec["production"]["baseline"] = whole_object_metrics(objdump_path, prod_ba_obj)
        else:
            missing.append({"metric": f"static_production:{name}:baseline",
                            "reason": ba_prod.get("error", "compile failed")})
        for side, exe in (("emela", emela_exe), ("baseline", base_exe)):
            txt = text_section_size(objdump_path, exe)
            static_rec["production"].setdefault("executable_text_bytes", {})[side] = txt

        an_em_obj = obj_dir / "emela-analysis.o"
        an_ba_obj = obj_dir / "baseline-analysis.o"
        an_em = common.compile_source_to_object(cc_path, emela_main_c, an_em_obj,
                                                flags=analysis_flags,
                                                include_dirs=[emela_main_c.parent])
        an_ba = common.compile_source_to_object(cc_path, baseline_src, an_ba_obj,
                                                flags=analysis_flags)
        em_metrics = common.disassemble_object(objdump_path, an_em_obj) if an_em["ok"] else {}
        ba_metrics = common.disassemble_object(objdump_path, an_ba_obj) if an_ba["ok"] else {}
        if not an_em["ok"]:
            missing.append({"metric": f"static_analysis:{name}:emela", "reason": an_em.get("error")})
        if not an_ba["ok"]:
            missing.append({"metric": f"static_analysis:{name}:baseline", "reason": an_ba.get("error")})
        for hs in spec.get("hotspots", []):
            hs_name = hs["name"]
            em_pats = hs.get("emela", [])
            ba_pats = hs.get("baseline", [])
            em_sel = common.select_symbols(em_metrics, em_pats, emela=True)
            ba_sel = common.select_symbols(ba_metrics, ba_pats, emela=False)
            em_agg = common.aggregate_metrics(em_sel)
            ba_agg = common.aggregate_metrics(ba_sel)
            hs_rec: dict[str, Any] = {
                "emela_patterns": em_pats,
                "baseline_patterns": ba_pats,
            }
            if em_agg is None:
                missing.append({"metric": f"hotspot_static:{name}:{hs_name}:emela",
                                "reason": f"no symbol matching {em_pats}"})
            else:
                hs_rec["emela"] = em_agg
            if ba_agg is None:
                missing.append({"metric": f"hotspot_static:{name}:{hs_name}:baseline",
                                "reason": f"no symbol matching {ba_pats}"})
            else:
                hs_rec["baseline"] = ba_agg
            if em_agg and ba_agg:
                hs_rec["ratios"] = {
                    "instructions": em_agg["instructions"] / ba_agg["instructions"]
                    if ba_agg["instructions"] else None,
                    "loads": (em_agg["loads"] / ba_agg["loads"]) if ba_agg["loads"] else None,
                    "stores": (em_agg["stores"] / ba_agg["stores"]) if ba_agg["stores"] else None,
                    "code_bytes": (em_agg["code_bytes"] / ba_agg["code_bytes"])
                    if ba_agg["code_bytes"] else None,
                }
                hs_rec["residual"] = {
                    "instructions": em_agg["instructions"] - ba_agg["instructions"],
                    "loads": em_agg["loads"] - ba_agg["loads"],
                    "stores": em_agg["stores"] - ba_agg["stores"],
                    "code_bytes": em_agg["code_bytes"] - ba_agg["code_bytes"],
                }
            static_rec["hotspots"][hs_name] = hs_rec
        rec["static"] = static_rec

        # Deterministic basic-block execution proxy.
        if not args.no_basic_blocks:
            cov_dir = out_base / "build" / "_coverage"
            cov = common.compile_coverage_object(cc_path, cov_dir)
            if not cov["ok"]:
                missing.append({"metric": f"basic_blocks:{name}",
                                "reason": f"coverage helper compile failed: {cov.get('error')}"})
            else:
                bb_rec: dict[str, Any] = {}
                em_bb_exe = bdir / "emela-bb" / "main"
                ba_bb_exe = bdir / "baseline-bb" / "main"
                if emit["ok"]:
                    em_bb_res = common.compile_instrumented_binary(
                        cc_path, emit["sources"], Path(cov["object"]), em_bb_exe,
                        cwd=Path(emit["outdir"]), flags=emit["flags"], libs=emit["libs"])
                else:
                    em_bb_res = {"ok": False, "error": emit.get("error")}
                ba_bb_res = common.compile_instrumented_binary(
                    cc_path, [str(baseline_src)], Path(cov["object"]), ba_bb_exe,
                    cwd=base_dir, flags=problem_flags)
                if not em_bb_res["ok"]:
                    missing.append({"metric": f"basic_blocks:{name}:emela",
                                    "reason": f"instrumented build failed: {em_bb_res.get('error')}"})
                if not ba_bb_res["ok"]:
                    missing.append({"metric": f"basic_blocks:{name}:baseline",
                                    "reason": f"instrumented build failed: {ba_bb_res.get('error')}"})
                if em_bb_res["ok"] and ba_bb_res["ok"]:
                    for size in sizes:
                        em_run = common.run_basic_blocks(em_bb_exe, [str(size)])
                        ba_run = common.run_basic_blocks(ba_bb_exe, [str(size)])
                        if em_run["rc"] != 0 or ba_run["rc"] != 0:
                            missing.append({"metric": f"basic_blocks:{name}:{size}",
                                            "reason": f"instrumented run failed rc={em_run['rc']}/{ba_run['rc']}"})
                            continue
                        if em_run["stdout"] != expected[size] or ba_run["stdout"] != expected[size]:
                            missing.append({"metric": f"basic_blocks:{name}:{size}",
                                            "reason": "instrumented stdout differs from production build"})
                            continue
                        ec = em_run.get("basic_blocks")
                        bc = ba_run.get("basic_blocks")
                        if ec is None or bc is None:
                            missing.append({"metric": f"basic_blocks:{name}:{size}",
                                            "reason": "coverage counter file was not written"})
                            continue
                        bb_rec[str(size)] = {
                            "emela": ec,
                            "baseline": bc,
                            "ratio": (ec / bc) if bc else None,
                            "note": "dynamic basic-block executions (deterministic proxy, separate instrumented binaries)",
                        }
                rec["basic_blocks"] = bb_rec

        # Optional perf stat.
        if args.perf:
            if not perf_path:
                missing.append({"metric": f"perf:{name}",
                                "reason": "perf executable not found; required by --perf"})
            else:
                perf_rec: dict[str, Any] = {}
                for size in sizes:
                    for side, exe in (("emela", emela_exe), ("baseline", base_exe)):
                        p = common.perf_stat(perf_path, [str(exe), str(size)])
                        if not p["ok"]:
                            missing.append({"metric": f"perf:{name}:{size}:{side}",
                                            "reason": p["error"] or "perf stat returned no counters"})
                            continue
                        perf_rec.setdefault(str(size), {})[side] = p["values"]
                rec["perf"] = perf_rec

        print(f"measured {name}", file=sys.stderr)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(result, indent=1, sort_keys=True) + "\n")
    print(f"wrote {out_path}")
    print_summary(result)
    if args.strict and result["missing"]:
        print(f"strict mode: {len(result['missing'])} metric(s) missing", file=sys.stderr)
        return 3
    return 0


def print_summary(result: dict[str, Any]) -> None:
    for name, rec in result["benchmarks"].items():
        print(f"== {name}")
        if rec.get("invalid_arguments"):
            ia = rec["invalid_arguments"][0]
            print(f"  invalid arguments ({len(rec['invalid_arguments'])} cases): "
                  f"agree={rec.get('invalid_arguments_agree')} "
                  f"(e.g. {ia['arg']!r}: rc={ia['emela']['rc']} "
                  f"stderr={ia['emela']['stderr'].strip()!r})")
        for size, rt in rec.get("runtime", {}).items():
            em = rt["emela-native"]
            ba = rt["baseline-c"]
            ratio = rt["full_program"]["ratios"]
            em_cpu = em['cpu_median'] * 1e3 if em['cpu_median'] is not None else float('nan')
            ba_cpu = ba['cpu_median'] * 1e3 if ba['cpu_median'] is not None else float('nan')
            wall_text = (f"wall x{ratio['wall_median']:.3f}"
                         if ratio.get("wall_median") is not None else "wall ratio n/a")
            print(f"  size {size} full-program: emela median {em['wall_median']*1e3:.2f} ms "
                  f"cpu {em_cpu:.2f} ms | baseline median {ba['wall_median']*1e3:.2f} ms "
                  f"cpu {ba_cpu:.2f} ms | {wall_text}")
            sub = rt.get("startup_subtracted")
            if sub:
                sub_wall = (f"x{sub['ratios']['wall_median']:.3f}"
                            if sub["ratios"].get("wall_median") is not None else "n/a")
                print(f"  size {size} startup-subtracted: emela {sub['emela_wall_median']*1e3:.2f} ms "
                      f"vs baseline {sub['baseline_wall_median']*1e3:.2f} ms | wall {sub_wall}")
        for hs_name, hs in rec.get("static", {}).get("hotspots", {}).items():
            if "emela" in hs and "baseline" in hs:
                e, b = hs["emela"], hs["baseline"]
                print(f"  hotspot {hs_name}: instructions {e['instructions']} vs {b['instructions']} "
                      f"(+{hs['residual']['instructions']}), loads {e['loads']} vs {b['loads']}, "
                      f"stores {e['stores']} vs {b['stores']}, code bytes {e['code_bytes']} vs {b['code_bytes']}")
        for size, bb in rec.get("basic_blocks", {}).items():
            ratio_text = f"x{bb['ratio']:.3f}" if bb.get("ratio") is not None else "ratio n/a"
            print(f"  basic blocks size {size}: emela {bb['emela']} vs baseline {bb['baseline']} {ratio_text}")
        for size, vals in rec.get("perf", {}).items():
            if "emela" in vals and "baseline" in vals:
                print(f"  perf size {size}: emela {vals['emela']} vs baseline {vals['baseline']}")
    if result["missing"]:
        print("missing:")
        for m in result["missing"]:
            print(f"  - {m['metric']}: {m['reason']}")
    else:
        print("missing: none")


if __name__ == "__main__":
    raise SystemExit(main())
