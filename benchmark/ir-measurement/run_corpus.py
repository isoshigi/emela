#!/usr/bin/env python3
"""Build, check and run the input-dependent corpus in `benchmark/corpus/`.

The cases and their arguments are in `benchmark/corpus/cases.json`. Each case
is checked with `emela check`, built for the requested targets with
`emela build`, and run on every target with its runtime arguments. The script
checks that all targets produce identical stdout, and reports interleaved
wall/CPU medians when timing is enabled. It is the repeatable measurement/run
path for the corpus; it does not claim that these programs are the whole
performance space.

Targets and prerequisites:
  native  requires emela and a C11 compiler (`cc` / `IR_MEASURE_CC`)
  js      requires emela and node (`IR_MEASURE_NODE`)
  wasm    requires emela and wasmtime 49+ (`IR_MEASURE_WASMTIME`)

Missing tools for a requested target fail before any build with a clear
message. `--check-only` runs only `emela check` and therefore requires only the
`emela` binary (target tools such as `cc`/`node`/`wasmtime` are not required in
that mode). Use `--list` to inspect the inventory without running anything, and
`--smoke` for the small inputs from `benchmark/corpus/README.md`.

Environment: IR_MEASURE_WT, IR_MEASURE_OUT, IR_MEASURE_EMELA, IR_MEASURE_CC,
IR_MEASURE_WASMTIME, IR_MEASURE_NODE (all optional; results default to
IR_MEASURE_OUT/corpus-results.json; pass an explicit IR_MEASURE_OUT or --out
to keep generated artifacts out of the worktree).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import shutil
import statistics
import sys
sys.dont_write_bytecode = True  # keep documented runs free of __pycache__
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ir_fact_common as common  # noqa: E402


def load_cases(root: Path) -> dict[str, Any]:
    return json.loads((root / "benchmark" / "corpus" / "cases.json").read_text())["cases"]


def summarize(samples: list[dict[str, Any]]) -> dict[str, Any]:
    walls = [s["wall"] for s in samples]
    cpus = [s["cpu"] for s in samples if s["cpu"] is not None]
    return {
        "n": len(walls),
        "wall_median": statistics.median(walls) if walls else None,
        "wall_min": min(walls) if walls else None,
        "cpu_median": statistics.median(cpus) if cpus else None,
    }


def target_specs() -> dict[str, list[tuple[str, str]]]:
    return {
        "native": [("cc", os.environ.get("IR_MEASURE_CC", "").strip()
                    or os.environ.get("EMELA_CC", "").strip() or "cc")],
        "js": [("node", os.environ.get("IR_MEASURE_NODE", "node"))],
        "wasm": [("wasmtime", os.environ.get("IR_MEASURE_WASMTIME", "").strip()
                  or os.environ.get("EMELA_WASMTIME", "").strip() or "wasmtime")],
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cases", nargs="*", help="case paths relative to benchmark/corpus (default: all)")
    ap.add_argument("--targets", default="native", help="comma-separated targets: native,js,wasm")
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--warmups", type=int, default=1)
    ap.add_argument("--smoke", action="store_true", help="use smoke_args instead of args")
    ap.add_argument("--check-only", action="store_true", help="run emela check only; do not build/run")
    ap.add_argument("--list", action="store_true", help="print the case inventory and exit")
    ap.add_argument("--out", type=Path, default=None,
                    help="JSON output path (default: IR_MEASURE_OUT/corpus-results.json)")
    ap.add_argument("--emela", default=None)
    ap.add_argument("--no-timing", action="store_true", help="run once for output agreement only")
    args = ap.parse_args(argv)

    root = common.root_dir()
    out_base = common.out_dir()
    cases = load_cases(root)
    selected = args.cases or list(cases)
    unknown = [c for c in selected if c not in cases]
    if unknown:
        ap.error(f"unknown corpus case(s): {', '.join(unknown)}")
    if args.list:
        print(json.dumps({k: cases[k] for k in selected}, indent=1, sort_keys=True))
        return 0

    targets = [t.strip() for t in args.targets.split(",") if t.strip()]
    specs = target_specs()
    if any(t not in specs for t in targets):
        ap.error(f"unknown target(s): {', '.join(t for t in targets if t not in specs)}")

    emela_spec = args.emela or common.emela_spec()
    required: list[tuple[str, str]] = [("emela", emela_spec)]
    if not args.check_only:
        for t in targets:
            required.extend(specs[t])
    statuses, missing_tools = common.check_tools(required, root)
    if missing_tools:
        print("error: missing required tool(s): " + ", ".join(missing_tools), file=sys.stderr)
        for n in missing_tools:
            print("  " + str(statuses[n]["reason"]), file=sys.stderr)
        return 2
    emela_path = statuses["emela"]["path"]
    assert emela_path
    out_path = args.out or (out_base / "corpus-results.json")
    if not out_path.is_absolute():
        out_path = Path.cwd() / out_path
    out_base.mkdir(parents=True, exist_ok=True)

    result: dict[str, Any] = {
        "schema": 1,
        "targets": targets,
        "modes": {"args": "smoke_args" if args.smoke else "args", "check_only": args.check_only},
        "tools": statuses,
        "cases": {},
        "missing": [],
    }
    missing = result["missing"]
    missing_tool_by_name = {name: st["reason"] for name, st in statuses.items() if not st["found"]}

    for rel in selected:
        case = cases[rel]
        src = root / "benchmark" / "corpus" / rel
        run_args = list(case["smoke_args"] if args.smoke else case["args"])
        rec: dict[str, Any] = {
            "source": str(src.relative_to(root)),
            "args": run_args,
            "check": None,
            "builds": {},
            "outputs": {},
            "output_agree": None,
            "runtime": {},
        }
        result["cases"][rel] = rec
        check = common.build_timed([emela_path, "check", str(src)], cwd=root)
        rec["check"] = {"ok": check["rc"] == 0, "rc": check["rc"],
                        "error": None if check["rc"] == 0 else
                        (check["stderr"] or check["stdout"]).strip()[-400:]}
        if check["rc"] != 0:
            missing.append({"metric": f"check:{rel}", "reason": rec["check"]["error"]})
            if args.check_only:
                continue
            continue
        if args.check_only:
            continue

        slug = rel[:-len(".emel")].replace("/", "__")
        cmds: dict[str, list[str]] = {}
        for target in targets:
            bdir = out_base / "corpus-build" / target / slug
            if bdir.exists():
                shutil.rmtree(bdir)
            bdir.mkdir(parents=True)
            b = common.build_timed(
                [emela_path, "build", "--target", target, "--out-dir", str(bdir), str(src)], cwd=root)
            art = {"native": bdir / "main", "js": bdir / "main.mjs", "wasm": bdir / "main.wasm"}[target]
            rec["builds"][target] = {
                "ok": b["rc"] == 0 and art.exists(),
                "rc": b["rc"],
                "seconds": b["seconds"],
                "bytes": art.stat().st_size if art.exists() else None,
                "error": None if b["rc"] == 0 else (b["stderr"] or b["stdout"]).strip()[-400:],
            }
            if rec["builds"][target]["ok"]:
                if target == "native":
                    cmds[target] = [str(art), *run_args]
                elif target == "js":
                    cmds[target] = [statuses["node"]["path"], str(art), *run_args]
                else:
                    cmds[target] = [statuses["wasmtime"]["path"], "run", "-S", "p3=y", str(art), *run_args]
            else:
                missing.append({"metric": f"build:{rel}:{target}",
                                "reason": rec["builds"][target]["error"]})

        if not cmds:
            continue
        # Output agreement: one run per target.
        outputs: dict[str, str] = {}
        for target, cmd in cmds.items():
            r = common.run_timed(cmd, cwd=root)
            outputs[target] = r["stdout"]
            rec["outputs"][target] = {
                "rc": r["rc"],
                "stdout": r["stdout"],
                "stderr": r["stderr"],
                "stdout_sha256": hashlib.sha256(r["stdout"].encode()).hexdigest(),
            }
            if r["rc"] != 0:
                missing.append({"metric": f"run:{rel}:{target}",
                                "reason": f"rc={r['rc']} stderr={r['stderr'][-200:]!r}"})
        expected = next(iter(outputs.values())) if outputs else None
        agree = bool(outputs) and all(
            v == expected for v in outputs.values()) and all(
                rec["outputs"][t]["rc"] == 0 for t in outputs)
        rec["output_agree"] = agree
        if not agree:
            missing.append({"metric": f"output:{rel}",
                            "reason": "targets produced different stdout or a target failed"})

        if args.no_timing or args.rounds <= 0:
            continue
        jobs = [(target, cmd) for target, cmd in cmds.items()]
        samples: dict[str, list[dict[str, Any]]] = {}
        for target, cmd in jobs:
            for _ in range(max(0, args.warmups)):
                w = common.run_timed(cmd, cwd=root)
                if w["rc"] != 0:
                    missing.append({"metric": f"warmup:{rel}:{target}", "reason": w["stderr"][-200:]})
        rng = random.Random(20261229)
        for _ in range(args.rounds):
            order = list(jobs)
            rng.shuffle(order)
            for target, cmd in order:
                r = common.run_timed(cmd, cwd=root)
                if r["rc"] != 0:
                    missing.append({"metric": f"timing_run:{rel}:{target}",
                                    "reason": f"rc={r['rc']} {r['stderr'][-200:]}"})
                    continue
                if r["stdout"] != expected:
                    missing.append({"metric": f"timing_output:{rel}:{target}",
                                    "reason": "stdout changed during timing rounds"})
                    continue
                samples.setdefault(target, []).append(
                    {"wall": r["wall"], "cpu": r["cpu"], "peak": r["peak"]})
        rec["runtime"] = {target: summarize(samples.get(target, [])) for target in cmds}
        print(f"ran {rel} on {', '.join(cmds)}", file=sys.stderr)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(result, indent=1, sort_keys=True) + "\n")
    print(f"wrote {out_path}")
    print_summary(result)
    if result["missing"]:
        # Return nonzero if a check/build/run failed; a requested tool failure returned 2 above.
        return 1
    return 0


def print_summary(result: dict[str, Any]) -> None:
    print(f"targets: {', '.join(result['targets'])}")
    for rel, rec in result["cases"].items():
        chk = "ok" if rec["check"] and rec["check"]["ok"] else "FAIL"
        targets = ",".join(rec["builds"]) if rec["builds"] else "-"
        agree = rec["output_agree"]
        timing = ""
        if rec.get("runtime"):
            parts = []
            for target, s in rec["runtime"].items():
                if s.get("wall_median") is not None:
                    parts.append(f"{target}={s['wall_median']*1e3:.1f}ms")
            if parts:
                timing = " " + " ".join(parts)
        print(f"  {rel}: check={chk} targets={targets} output_agree={agree}{timing}")
    if result["missing"]:
        print("missing/failed:")
        for m in result["missing"]:
            print(f"  - {m['metric']}: {m['reason']}")


if __name__ == "__main__":
    raise SystemExit(main())
