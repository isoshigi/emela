#!/usr/bin/env python3
"""Classify the residual work left in benchmark hot loops relative to hand-written C.

The classifier has three independent inputs, each optional and reported as
missing when unavailable:

  1. generated C from `emela compiler emit --target native` (or --c-dir) for the
     reference benchmarks and probes, classified by the rules in
     `ir_fact_common.py` and compared with the hand-written C baselines in
     `benchmark/ir-measurement/baselines/`;
  2. Core IR dumps (`*.core.txt`) written by the compiler's env-gated
     `IRMEASURE_DUMP_CORE` instrumentation; with emela available they are
     collected automatically for the selected benchmarks/probes, and
     `--core-dir` can supply external dumps;
  3. `IRMEASURE` stats JSON (`IRMEASURE_STATS=1`/`true`), collected automatically
     into OUT/evidence/stats-collected.json by building the selected
     benchmarks/probes, or supplied with `--stats-dir` (including
     `collect_stats.py` output).

Use `--no-collect-evidence` to rely only on existing `--core-dir`/`--stats-dir`
or output files. The JSON output is deterministic (sorted keys, no timestamps).
Missing metrics are listed with the concrete reason; no counts are invented.

Environment variables: IR_MEASURE_WT, IR_MEASURE_OUT, IR_MEASURE_EMELA,
IR_MEASURE_MANIFEST (see benchmark/ir-measurement/README.md).
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import sys
sys.dont_write_bytecode = True  # keep documented runs free of __pycache__
from collections import Counter
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ir_fact_common as common  # noqa: E402


def tree_contains(root: Path, needle: str) -> bool:
    for sub in ("crates/emela-core/src", "crates/emela-lir/src", "crates/emela-driver/src",
                "crates/emela-cli/src"):
        d = root / sub
        if not d.exists():
            continue
        for p in d.rglob("*.rs"):
            try:
                if needle in p.read_text(errors="ignore"):
                    return True
            except OSError:
                continue
    return False


def maybe_emit_c(emela_path: str | None, project: Path, outdir: Path, missing: list[dict[str, str]],
                 label: str, c_dir: Path | None = None) -> tuple[Path | None, list[str] | None]:
    if c_dir is not None:
        candidate = c_dir / label / "main.c"
        if candidate.is_file():
            return candidate, None
        missing.append({"metric": f"c_source:{label}",
                        "reason": f"--c-dir has no {candidate}"})
        return None, None
    if emela_path is not None:
        rec = common.emit_native_c(emela_path, project, outdir)
        if rec["ok"]:
            flags = common.compiler_c_flags(rec)
            if flags != common.C_FLAGS:
                missing.append({
                    "metric": f"c_flags:{label}",
                    "reason": f"emitted compiler flags {flags} differ from the documented "
                              f"C_FLAGS {common.C_FLAGS}",
                })
            return Path(rec["main_c"]), flags
        missing.append({"metric": f"c_source:{label}",
                        "reason": f"emela compiler emit failed: {rec.get('error')}"})
        return None, None
    if (outdir / "main.c").is_file():
        return outdir / "main.c", None
    missing.append({"metric": f"c_source:{label}",
                    "reason": f"emela executable not found and no emitted C at {outdir / 'main.c'}"})
    return None, None


def collect_evidence(emela_path: str, root: Path, out_base: Path,
                     programs: list[tuple[str, Path]],
                     missing: list[dict[str, str]]) -> tuple[Path, Path | None]:
    """Build each selected program with IRMEASURE_STATS/IRMEASURE_DUMP_CORE and record the lines.

    The build is a normal `emela build --target native`; the environment variables only make
    the compiler print deterministic stats lines to stderr and write the final Core IR dump
    to `out_base/dumps/<label>.core.txt`. Returns `(dumps_dir, stats_json_path)`.
    """
    dumps_dir = out_base / "dumps"
    dumps_dir.mkdir(parents=True, exist_ok=True)
    ev_root = out_base / "evidence"
    ev_root.mkdir(parents=True, exist_ok=True)
    stats_records: dict[str, Any] = {}
    for label, project in programs:
        outdir = ev_root / "build" / label
        outdir.mkdir(parents=True, exist_ok=True)
        dump = dumps_dir / f"{label}.core.txt"
        env = dict(os.environ, IRMEASURE_STATS="1", IRMEASURE_DUMP_CORE=str(dump))
        res = common.build_timed(
            [emela_path, "build", "--target", "native", "--out-dir", str(outdir), str(project)],
            cwd=root, env=env,
        )
        lines = [line for line in (res.get("stderr") or "").splitlines()
                 if line.startswith("IRMEASURE")]
        rec = {
            "rc": res["rc"],
            "stats_lines": lines,
            "dump": str(dump) if dump.is_file() else None,
            "target": "native",
        }
        if res["rc"] != 0:
            rec["err_tail"] = (res.get("stderr") or res.get("stdout") or "").strip().splitlines()[-1:] or [""]
            missing.append({"metric": f"collect_evidence:{label}",
                            "reason": f"emela build failed rc={res['rc']}: {rec['err_tail'][0][:200]}"})
        elif not dump.is_file():
            missing.append({"metric": f"collect_evidence:{label}:dump",
                            "reason": "build succeeded but IRMEASURE_DUMP_CORE did not write a dump"})
        if not lines and res["rc"] == 0:
            missing.append({"metric": f"collect_evidence:{label}:stats",
                            "reason": "build succeeded but emitted no IRMEASURE stats lines"})
        stats_records[label] = rec
    stats_path = ev_root / "stats-collected.json"
    stats_path.write_text(json.dumps(stats_records, indent=1, sort_keys=True) + "\n")
    return dumps_dir, stats_path if stats_records else None


def classify_program_c(label: str, c_path: Path, project: Path, baseline_path: Path | None,
                       hotspots: list[dict[str, Any]], root: Path, outdir: Path,
                       tools: dict[str, str | None], missing: list[dict[str, str]],
                       compare_objects: bool, compiler_flags: list[str] | None = None) -> dict[str, Any]:
    text = c_path.read_text()
    prog_rec: dict[str, Any] = {
        "label": label,
        "source": str(c_path.relative_to(root)) if c_path.is_relative_to(root) else str(c_path),
        "source_sha256": None,
        "hotspots": {},
        "file_counts": {},
    }
    import hashlib
    prog_rec["source_sha256"] = hashlib.sha256(text.encode()).hexdigest()

    # Compile objects for the baseline comparison when the tools are present.
    cc = tools.get("cc")
    objdump = tools.get("objdump")
    emela_obj = baseline_obj = None
    compile_errors: list[str] = []
    base_flags = compiler_flags or common.C_FLAGS
    analysis_flags = base_flags + ["-fno-inline"]
    if (baseline_path is not None) and compare_objects and cc and objdump:
        obj_root = outdir / "objects" / label
        obj_root.mkdir(parents=True, exist_ok=True)
        src_obj = obj_root / "source.o"
        src_res = common.compile_source_to_object(cc, c_path, src_obj, flags=analysis_flags,
                                                  include_dirs=[c_path.parent])
        if src_res["ok"]:
            emela_obj = src_obj
        else:
            compile_errors.append(f"generated C compile failed: {src_res['error']}")
        if baseline_path.is_file():
            base_obj = obj_root / "baseline.o"
            base_res = common.compile_source_to_object(cc, baseline_path, base_obj, flags=analysis_flags)
            if base_res["ok"]:
                baseline_obj = base_obj
            else:
                compile_errors.append(f"baseline compile failed: {base_res['error']}")
        else:
            missing.append({"metric": f"baseline_c:{label}",
                            "reason": f"manifest baseline file not found: {baseline_path}"})
    elif baseline_path is not None and compare_objects:
        missing.append({"metric": f"static_comparison:{label}",
                        "reason": "cc or objdump not available; baseline static comparison skipped"})
    static_cache: dict[str, Any] = {}
    if emela_obj is not None:
        static_cache["emela"] = common.disassemble_object(objdump or "objdump", emela_obj)
    if baseline_obj is not None:
        static_cache["baseline"] = common.disassemble_object(objdump or "objdump", baseline_obj)

    all_rule_counts: Counter[str] = Counter()
    all_file_counts = common.classify_c_text(text, patterns=None, all_functions=True)["file_counts"]
    prog_rec["file_counts"] = all_file_counts
    file_guard = all_file_counts.get("float_contract_guard", 0)

    for hs in hotspots:
        hs_name = hs["name"]
        pats = hs.get("emela", [])
        rec = common.classify_c_text(text, patterns=pats, emela=True)
        if not rec["selected_functions"]:
            missing.append({"metric": f"c_hotspot:{label}:{hs_name}",
                            "reason": f"no function matching {pats} in emitted C (inlined, renamed or folded)"})
        hs_rec: dict[str, Any] = {
            "patterns": pats,
            "selected_functions": rec["selected_functions"],
            "rule_counts": rec["rule_counts"],
            "categories": common.categories_from_rule_counts(rec["rule_counts"]),
        }
        for k, v in rec["rule_counts"].items():
            all_rule_counts[k] += v
        # Baseline/hot-loop static comparison.
        if compare_objects and emela_obj and baseline_obj:
            em_sel = common.select_symbols(static_cache["emela"], pats, emela=True)
            base_pats = hs.get("baseline", [])
            base_sel = common.select_symbols(static_cache["baseline"], base_pats, emela=False)
            em_agg = common.aggregate_metrics(em_sel)
            base_agg = common.aggregate_metrics(base_sel)
            comp: dict[str, Any] = {
                "emela_patterns": pats,
                "baseline_patterns": base_pats,
                "analysis_flags": list(analysis_flags),
                "notes": "static counts use a separate -fno-inline analysis object; not the timing build",
            }
            if em_agg is None:
                missing.append({"metric": f"static_emela:{label}:{hs_name}",
                                "reason": f"no object symbol matching {pats} (inlined or optimized away)"})
            else:
                comp["emela"] = em_agg
            if base_agg is None:
                missing.append({"metric": f"static_baseline:{label}:{hs_name}",
                                "reason": f"no object symbol matching {base_pats}"})
            else:
                comp["baseline"] = base_agg
            if em_agg and base_agg:
                comp["residual"] = {
                    "instructions": em_agg["instructions"] - base_agg["instructions"],
                    "loads": em_agg["loads"] - base_agg["loads"],
                    "stores": em_agg["stores"] - base_agg["stores"],
                    "code_bytes": em_agg["code_bytes"] - base_agg["code_bytes"],
                }
            hs_rec["static_comparison"] = comp
        elif compare_objects and compile_errors:
            missing.append({"metric": f"static_comparison:{label}:{hs_name}",
                            "reason": "; ".join(compile_errors)})
        prog_rec["hotspots"][hs_name] = hs_rec

    # Program-level mandatory guard (Float contract) and any unmatched line-level counts.
    if file_guard:
        all_rule_counts["float_contract_guard"] = file_guard
    prog_rec["rule_counts"] = dict(sorted(all_rule_counts.items()))
    prog_rec["categories"] = common.categories_from_rule_counts(dict(all_rule_counts))
    return prog_rec


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--manifest", type=Path, default=None)
    ap.add_argument("--problems", nargs="*", help="reference benchmark names (default: all in manifest)")
    ap.add_argument("--probes", nargs="*", help="probe names (default: all probes in manifest)")
    ap.add_argument("--no-probes", action="store_true", help="skip probe analysis")
    ap.add_argument("--no-collect-evidence", action="store_true",
                    help="do not build selected programs with IRMEASURE_STATS/IRMEASURE_DUMP_CORE; "
                         "use existing --core-dir/--stats-dir or OUT files only")
    ap.add_argument("--c-dir", type=Path, default=None,
                    help="use DIR/<label>/main.c instead of running emela compiler emit")
    ap.add_argument("--core-dir", type=Path, default=None,
                    help="directory of *.core.txt dumps (default: OUT/dumps)")
    ap.add_argument("--stats-dir", type=Path, default=None,
                    help="directory of stats-*.json files (default: OUT)")
    ap.add_argument("--out", type=Path, default=None,
                    help="deterministic JSON output path (default: OUT/ir-residual-classification.json)")
    ap.add_argument("--no-compare-objects", action="store_true",
                    help="skip compiling generated/baseline C for static object comparison")
    ap.add_argument("--emela", default=None, help="override IR_MEASURE_EMELA")
    ap.add_argument("--cc", default=None, help="override C compiler")
    ap.add_argument("--objdump", default=None, help="override objdump")
    ap.add_argument("--quiet", action="store_true", help="do not print the text summary")
    args = ap.parse_args(argv)

    root = common.root_dir()
    out_base = common.out_dir()
    out_base.mkdir(parents=True, exist_ok=True)
    out_path = args.out or (out_base / "ir-residual-classification.json")
    if not out_path.is_absolute():
        out_path = Path.cwd() / out_path

    manifest = common.load_manifest(args.manifest)
    emela_spec = args.emela or common.emela_spec()
    cc_spec = args.cc or common.cc_spec()
    objdump_spec = args.objdump or common.objdump_spec()
    emela_path = common.resolve_executable(emela_spec, root)
    cc_path = common.resolve_executable(cc_spec, root)
    objdump_path = common.resolve_executable(objdump_spec, root)
    tools = {
        "emela": emela_path,
        "cc": cc_path,
        "objdump": objdump_path,
    }

    missing: list[dict[str, str]] = []
    if emela_path is None:
        missing.append({"metric": "emela",
                        "reason": f"emela executable not found ({emela_spec!r}); cannot emit C automatically"})
    if cc_path is None:
        missing.append({"metric": "cc", "reason": f"C compiler not found ({cc_spec!r})"})
    if objdump_path is None:
        missing.append({"metric": "objdump", "reason": f"objdump not found ({objdump_spec!r})"})

    benchmarks = manifest.get("benchmarks", {})
    problem_names = args.problems if args.problems is not None else list(benchmarks)
    unknown = [p for p in problem_names if p not in benchmarks]
    if unknown:
        ap.error(f"unknown benchmark(s): {', '.join(unknown)}")

    result: dict[str, Any] = {
        "schema": 1,
        "inputs": {
            "manifest": str(Path(args.manifest) if args.manifest else common.manifest_path(root)),
            "emela": emela_path,
            "cc": cc_path,
            "objdump": objdump_path,
            "compare_objects": not args.no_compare_objects,
            "core_dir": str(args.core_dir or (out_base / "dumps")),
            "stats_dir": str(args.stats_dir or out_base),
        },
        "benchmarks": {},
        "probes": {},
        "core_dumps": {},
        "ir_stats": {},
        "categories": {},
        "baseline_comparison": {},
        "missing": missing,
        "policy": {},
    }

    # Collect real Core/stats evidence for the selected programs unless the caller supplied
    # explicit dump/stats directories or asked not to.
    explicit_core = args.core_dir is not None
    explicit_stats = args.stats_dir is not None
    if emela_path and not args.no_collect_evidence and not explicit_core and not explicit_stats:
        selected_programs: list[tuple[str, Path]] = []
        for name in problem_names:
            selected_programs.append((name, root / benchmarks[name]["project"]))
        if not args.no_probes:
            probes_spec = manifest.get("probes", {})
            probe_names_collect = args.probes if args.probes is not None else list(probes_spec)
            for name in probe_names_collect:
                if name in probes_spec:
                    selected_programs.append((name, root / probes_spec[name]["path"]))
        # Only collect projects that have a real source path (tests may use --c-dir fixtures).
        selected_programs = [(label, project) for label, project in selected_programs
                             if project.exists()]
        if selected_programs:
            collect_evidence(emela_path, root, out_base, selected_programs, missing)
            result["inputs"]["evidence_collection"] = {
                "target": "native",
                "programs": [label for label, _ in selected_programs],
                "stats_file": str(out_base / "evidence" / "stats-collected.json"),
                "dumps_dir": str(out_base / "dumps"),
            }
            result["inputs"]["core_dir"] = str(out_base / "dumps")
            result["inputs"]["stats_dir"] = str(out_base / "evidence")

    c_src_root = out_base / "classify-csrc"
    all_rule_counts: Counter[str] = Counter()
    cat_acc: dict[str, dict[str, Any]] = {
        cat: {"c_source_patterns": 0, "core_patterns": 0, "ir_stats_deopts": 0,
              "rules": Counter()} for cat in common.CATEGORIES
    }

    # Reference benchmarks.
    for name in problem_names:
        spec = benchmarks[name]
        project = root / spec["project"]
        baseline = root / spec["baseline"] if spec.get("baseline") else None
        c_path, c_flags = maybe_emit_c(emela_path, project, c_src_root / name, missing, name, args.c_dir)
        if c_path is None:
            continue
        rec = classify_program_c(name, c_path, project, baseline, spec.get("hotspots", []),
                                 root, out_base, tools, missing,
                                 compare_objects=not args.no_compare_objects,
                                 compiler_flags=c_flags)
        result["benchmarks"][name] = rec
        for cat, n in rec["categories"].items():
            cat_acc[cat]["c_source_patterns"] += n
        for rule_id, n in rec["rule_counts"].items():
            all_rule_counts[rule_id] += n
            cat = common.category_of_rule(rule_id)
            if cat:
                cat_acc[cat]["rules"][rule_id] += n
        # Baseline comparison summary (static metrics, if computed).
        comparisons = {}
        for hs_name, hs in rec["hotspots"].items():
            if "static_comparison" in hs:
                comparisons[hs_name] = hs["static_comparison"]
        result["baseline_comparison"][name] = comparisons

    # Probes.
    if not args.no_probes:
        probes = manifest.get("probes", {})
        probe_names = args.probes if args.probes is not None else list(probes)
        for name in probe_names:
            if name not in probes:
                ap.error(f"unknown probe: {name}")
            spec = probes[name]
            project = root / spec["path"]
            c_path, c_flags = maybe_emit_c(emela_path, project, c_src_root / name, missing, name, args.c_dir)
            if c_path is None:
                continue
            with_patterns = [{"name": h["name"], "emela": h.get("emela", []), "baseline": []}
                             for h in spec.get("hotspots", [])]
            rec = classify_program_c(name, c_path, project, None, with_patterns, root,
                                     out_base, tools, missing,
                                     compare_objects=False, compiler_flags=c_flags)
            # Do not attempt baseline object comparison for probes.
            for hs in rec["hotspots"].values():
                hs.pop("static_comparison", None)
            result["probes"][name] = rec
            for cat, n in rec["categories"].items():
                cat_acc[cat]["c_source_patterns"] += n
            for rule_id, n in rec["rule_counts"].items():
                all_rule_counts[rule_id] += n
                cat = common.category_of_rule(rule_id)
                if cat:
                    cat_acc[cat]["rules"][rule_id] += n

    # Core dumps.
    core_dir = args.core_dir or (out_base / "dumps")
    dump_files = sorted(core_dir.glob("*.core.txt")) if core_dir.is_dir() else []
    has_dump_instr = tree_contains(root, "IRMEASURE_DUMP_CORE")
    if not dump_files:
        reason = f"no *.core.txt under {core_dir}; "
        reason += ("IRMEASURE_DUMP_CORE instrumentation is present in the tree; run with evidence "
                   "collection enabled (default when emela is available) or pass --core-dir"
                   if has_dump_instr else
                   "IRMEASURE_DUMP_CORE instrumentation is not present in this tree")
        missing.append({"metric": "core_dumps", "reason": reason})
    else:
        for path in dump_files:
            text = path.read_text(errors="ignore")
            parsed = common.classify_core_text(text)
            stem = path.name[:-len(".core.txt")]
            result["core_dumps"][stem] = {
                "file": str(path),
                "hot_functions": parsed["hot_functions"],
                "rule_counts": parsed["rule_counts"],
                "categories": common.categories_from_rule_counts(parsed["rule_counts"]),
                "by_function": parsed["by_function"],
            }
            for cat, n in common.categories_from_rule_counts(parsed["rule_counts"]).items():
                cat_acc[cat]["core_patterns"] += n
            for rule_id, n in parsed["rule_counts"].items():
                all_rule_counts[rule_id] += n
                cat = common.category_of_rule(rule_id)
                if cat:
                    cat_acc[cat]["rules"][rule_id] += n

    # Stats JSON files from collect_stats.py or the classifier's evidence collection.
    stats_dir = args.stats_dir or (out_base / "evidence" if (out_base / "evidence" / "stats-collected.json").is_file() else out_base)
    stats_files = sorted(stats_dir.glob("stats-*.json")) if stats_dir.is_dir() else []
    has_stats_instr = tree_contains(root, "IRMEASURE_STATS")
    if not stats_files:
        reason = f"no stats-*.json under {stats_dir}; "
        reason += ("IRMEASURE_STATS instrumentation is present in the tree; run with evidence "
                   "collection enabled (default when emela is available), collect_stats.py, or --stats-dir"
                   if has_stats_instr else
                   "IRMEASURE_STATS instrumentation is not present in this tree")
        missing.append({"metric": "ir_stats", "reason": reason})
    else:
        stats = common.parse_stats_json(stats_files)
        result["ir_stats"] = stats
        for cat, n in stats["core_deopt_by_category"].items():
            if cat in cat_acc:
                cat_acc[cat]["ir_stats_deopts"] += n
        for cat, n in stats["lir_deopt_by_category"].items():
            if cat in cat_acc:
                cat_acc[cat]["ir_stats_deopts"] += n
        if stats["core_deopt_unmapped"]:
            result["ir_stats"]["unmapped_note"] = "unmapped rules are listed without a category"

    # Policy inventory: methodology-level facts, not added to instruction counts.
    corpus_files = sorted((root / "benchmark" / "corpus").rglob("*.emel")) if (root / "benchmark" / "corpus").exists() else []
    policy_items = [
        f"reference_benchmark_count={len(benchmarks)}",
        f"corpus_program_count={len(corpus_files)}",
        "default_native_cc_flags=" + " ".join(common.C_FLAGS),
        "float_contract=off (-ffp-contract=off in emela native flags and generated C pragma)",
        "aggregate_arrays=off (opt-in; docs/optimization.md)",
        "bounds_cse=off (Rules::default; docs/ir-optimization-bounds-cse.md)",
        f"core_dump_instrumentation_present={str(has_dump_instr).lower()}",
        f"stats_instrumentation_present={str(has_stats_instr).lower()}",
        f"missing_metric_count={len(missing)}",
    ]
    result["policy"] = {
        "items": policy_items,
        "reference_benchmarks": list(benchmarks.keys()),
        "corpus_program_count": len(corpus_files),
        "core_dump_instrumentation_present": has_dump_instr,
        "stats_instrumentation_present": has_stats_instr,
    }

    # Final category table with deterministic ordering.
    categories_out: dict[str, Any] = {}
    for cat in common.CATEGORIES:
        acc = cat_acc[cat]
        if cat == "measurement_policy":
            categories_out[cat] = {
                "c_source_patterns": 0,
                "core_patterns": 0,
                "ir_stats_deopts": 0,
                "rules": {},
                "policy_item_count": len(policy_items),
            }
        else:
            categories_out[cat] = {
                "c_source_patterns": acc["c_source_patterns"],
                "core_patterns": acc["core_patterns"],
                "ir_stats_deopts": acc["ir_stats_deopts"],
                "rules": dict(sorted(acc["rules"].items())),
            }
    result["categories"] = categories_out
    result["plan_buckets"] = {
        bucket: {
            "count": sum(all_rule_counts.get(r, 0) for r in rules),
            "rules": {r: all_rule_counts[r] for r in rules if all_rule_counts.get(r, 0)},
        }
        for bucket, rules in sorted(common.PLAN_BUCKET_RULES.items())
    }
    result["missing"] = sorted(missing, key=lambda x: (x["metric"], x["reason"]))

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(result, indent=1, sort_keys=True) + "\n")

    if not args.quiet:
        print_summary(result, out_path)
    return 0


def print_summary(result: dict[str, Any], out_path: Path) -> None:
    print(f"wrote {out_path}")
    print("categories (pattern counts / stats deopts):")
    for cat, rec in result["categories"].items():
        print(f"  {cat:22s} c={rec['c_source_patterns']:5d} core={rec['core_patterns']:5d} "
              f"stats_deopt={rec['ir_stats_deopts']:5d}")
    if result.get("plan_buckets"):
        print("plan buckets (rule occurrences, buckets may overlap):")
        for bucket, rec in result["plan_buckets"].items():
            print(f"  {bucket:24s} {rec['count']}")
    for name, rec in result["benchmarks"].items():
        print(f"benchmark {name}:")
        for hs_name, hs in rec["hotspots"].items():
            cats = ", ".join(f"{k}={v}" for k, v in hs["categories"].items()) or "none"
            print(f"  {hs_name:14s} {cats}")
    if result["probes"]:
        for name, rec in result["probes"].items():
            print(f"probe {name}: rules={rec['rule_counts'] or '{}'}")
    if result["core_dumps"]:
        print(f"core dumps: {len(result['core_dumps'])} file(s)")
    if result["missing"]:
        print("missing:")
        for item in result["missing"]:
            print(f"  - {item['metric']}: {item['reason']}")
    else:
        print("missing: none")


if __name__ == "__main__":
    raise SystemExit(main())
