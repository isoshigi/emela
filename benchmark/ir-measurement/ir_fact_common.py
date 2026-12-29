#!/usr/bin/env python3
"""Shared helpers for the IR fact-preserving measurement scripts.

The module centralises the environment-variable configuration used by the
older scripts in this directory (`IR_MEASURE_WT`, `IR_MEASURE_OUT`,
`IR_MEASURE_EMELA`, ...), C-source/Core-dump parsing, object-file inspection,
and timing helpers so that `classify_residual.py` and `emela_vs_c.py` produce
comparable, reproducible records.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Sequence

# The native flags `emela build --target native` passes to the C compiler
# (`CC_FLAGS` in crates/emela-driver/src/backend/c.rs).
C_FLAGS = ["-std=c11", "-O2", "-ffp-contract=off", "-fno-strict-aliasing", "-pthread"]
# Static hot-function comparison keeps named symbols; production builds may inline
# them into their callers. This is a separate analysis build, not used for timing.
ANALYSIS_FLAGS = C_FLAGS + ["-fno-inline"]

def compiler_c_flags(emit: dict[str, Any]) -> list[str]:
    """The C flags reported by `emela compiler emit`, without the output-dir `-I.`."""
    return [f for f in (emit.get("flags") or []) if f != "-I."]


def compiler_flags_match_default(emit: dict[str, Any]) -> bool:
    return compiler_c_flags(emit) == C_FLAGS



def root_dir() -> Path:
    return Path(os.environ.get("IR_MEASURE_WT", ".")).resolve()


def out_dir() -> Path:
    # New tools default to a temporary directory so an unconfigured run does
    # not create untracked results in the worktree; the older scripts keep
    # their documented `ir-measurement-results` default.
    p = Path(os.environ.get("IR_MEASURE_OUT", str(Path(tempfile.gettempdir()) / "emela-ir-measurement-results")))
    return p if p.is_absolute() else (root_dir() / p)


def emela_spec() -> str:
    return os.environ.get("IR_MEASURE_EMELA", "target/debug/emela")


def cc_spec() -> str:
    return os.environ.get("IR_MEASURE_CC", "").strip() or os.environ.get("EMELA_CC", "").strip() or "cc"


def wasmtime_spec() -> str:
    return os.environ.get("IR_MEASURE_WASMTIME", "").strip() or os.environ.get("EMELA_WASMTIME", "").strip() or "wasmtime"


def objdump_spec() -> str:
    return os.environ.get("IR_MEASURE_OBJDUMP", "objdump")


def perf_spec() -> str:
    return os.environ.get("IR_MEASURE_PERF", "perf")


def manifest_path(root: Path | None = None) -> Path:
    env = os.environ.get("IR_MEASURE_MANIFEST")
    if env:
        return Path(env)
    return (root or root_dir()) / "benchmark" / "ir-measurement" / "manifest.json"


def load_manifest(path: Path | None = None) -> dict[str, Any]:
    p = path or manifest_path()
    return json.loads(Path(p).read_text())


def resolve_executable(spec: str, root: Path | None = None) -> str | None:
    """Return an executable path for `spec` (a path or a PATH name), or None."""
    r = root or root_dir()
    if not spec:
        return None
    if os.sep in spec or spec.startswith("."):
        p = Path(spec)
        if not p.is_absolute():
            if p.exists():
                p = p.resolve()
            elif (r / p).exists():
                p = (r / p).resolve()
        if p.is_file() and os.access(p, os.X_OK):
            return str(p)
        return None
    return shutil.which(spec)


def tool_status(name: str, spec: str, root: Path | None = None) -> dict[str, Any]:
    path = resolve_executable(spec, root)
    rec: dict[str, Any] = {
        "name": name,
        "spec": spec,
        "found": path is not None,
        "path": path,
        "version": None,
        "reason": None,
    }
    if path is None:
        rec["reason"] = f"{name}: executable not found ({spec!r})"
        return rec
    try:
        done = subprocess.run(
            [path, "--version"],
            capture_output=True,
            text=True,
            timeout=10,
        )
        text = (done.stdout or done.stderr or "").strip()
        rec["version"] = text.splitlines()[0] if text else None
    except Exception as exc:  # version probe is best-effort
        rec["version"] = None
        rec["version_error"] = f"{type(exc).__name__}: {exc}"
    return rec


def check_tools(required: Sequence[tuple[str, str]], root: Path | None = None) -> tuple[dict[str, dict], list[str]]:
    """Check `(name, spec)` pairs and return (status map, missing required names)."""
    statuses = {}
    missing = []
    for name, spec in required:
        st = tool_status(name, spec, root)
        statuses[name] = st
        if not st["found"]:
            missing.append(name)
    return statuses, missing


def require_tools(required: Sequence[tuple[str, str]], root: Path | None = None) -> dict[str, dict]:
    statuses, missing = check_tools(required, root)
    if missing:
        lines = [statuses[m]["reason"] for m in missing]
        raise ToolMissingError("missing required tool(s):\n  " + "\n  ".join(lines))
    return statuses


class ToolMissingError(RuntimeError):
    pass


def build_timed(command: Sequence[str], cwd: Path | None = None, env: dict[str, str] | None = None,
                timeout: float | None = None) -> dict[str, Any]:
    t0 = time.perf_counter()
    try:
        done = subprocess.run(
            list(command), cwd=str(cwd) if cwd else None, env=env,
            capture_output=True, text=True, timeout=timeout,
        )
        return {
            "seconds": time.perf_counter() - t0,
            "rc": done.returncode,
            "stdout": done.stdout,
            "stderr": done.stderr,
            "error": None,
        }
    except Exception as exc:
        return {
            "seconds": time.perf_counter() - t0,
            "rc": -1,
            "stdout": "",
            "stderr": "",
            "error": f"{type(exc).__name__}: {exc}",
        }


def run_timed(command: Sequence[str], cwd: Path | None = None, env: dict[str, str] | None = None,
              timeout: float | None = None) -> dict[str, Any]:
    """Run a command, returning stdout/stderr, wall, child CPU seconds and peak RSS bytes."""
    stdout = tempfile.TemporaryFile()
    stderr = tempfile.TemporaryFile()
    t0 = time.perf_counter()
    try:
        proc = subprocess.Popen(
            list(command), cwd=str(cwd) if cwd else None, env=env,
            stdout=stdout, stderr=stderr,
        )
        if hasattr(os, "wait4"):
            try:
                if timeout is None:
                    _, status, usage = os.wait4(proc.pid, 0)
                else:
                    deadline = time.monotonic() + timeout
                    while True:
                        pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
                        if pid != 0:
                            break
                        if time.monotonic() >= deadline:
                            proc.kill()
                            _, status, usage = os.wait4(proc.pid, 0)
                            raise TimeoutError(f"command timed out after {timeout}s")
                        time.sleep(0.01)
                rc = os.waitstatus_to_exitcode(status)
                proc.returncode = rc
                cpu = usage.ru_utime + usage.ru_stime
                peak = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
            except TimeoutError:
                proc.returncode = -9
                raise
            except Exception:
                rc = proc.wait(timeout=timeout)
                proc.returncode = rc
                cpu = None
                peak = None
        else:
            rc = proc.wait(timeout=timeout)
            proc.returncode = rc
            cpu = None
            peak = None
        wall = time.perf_counter() - t0
        stdout.seek(0)
        stderr.seek(0)
        return {
            "rc": rc,
            "stdout": stdout.read().decode(errors="replace"),
            "stderr": stderr.read().decode(errors="replace"),
            "wall": wall,
            "cpu": cpu,
            "peak": peak,
            "error": None,
        }
    except Exception as exc:
        return {
            "rc": -1,
            "stdout": "",
            "stderr": "",
            "wall": time.perf_counter() - t0,
            "cpu": None,
            "peak": None,
            "error": f"{type(exc).__name__}: {exc}",
        }
    finally:
        stdout.close()
        stderr.close()


def emit_native_c(emela: str, project: Path, outdir: Path) -> dict[str, Any]:
    """Run `emela compiler emit --target native` and return the parsed JSON record."""
    outdir.mkdir(parents=True, exist_ok=True)
    res = build_timed(
        [emela, "compiler", "emit", "--target", "native", "--out-dir", str(outdir), str(project)]
    )
    rec: dict[str, Any] = {
        "ok": False,
        "outdir": str(outdir),
        "main_c": str(outdir / "main.c"),
        "sources": [],
        "flags": list(C_FLAGS) + ["-I."],
        "libs": ["-lm"],
        "rc": res["rc"],
        "seconds": res["seconds"],
        "error": None,
    }
    if res.get("error"):
        rec["error"] = res["error"]
        return rec
    try:
        payload = json.loads(res["stdout"])
    except Exception as exc:
        rec["error"] = f"emela compiler emit did not emit JSON: {exc}; stderr={res['stderr'][-300:]}"
        return rec
    if res["rc"] != 0 or not payload.get("ok"):
        diag = payload.get("diagnostics") or []
        rec["error"] = (payload.get("rendered") or res["stderr"] or res["stdout"] or "emit failed")[-600:]
        rec["diagnostics"] = diag
        return rec
    out = payload.get("output") or {}
    rec["ok"] = True
    rec["version"] = payload.get("emela")
    rec["files"] = out.get("files", [])
    rec["cc"] = out.get("cc")
    if out.get("cc"):
        rec["sources"] = out["cc"].get("sources", [])
        rec["flags"] = out["cc"].get("flags", rec["flags"])
        rec["libs"] = out["cc"].get("libs", rec["libs"])
    rec["main_c"] = str(outdir / "main.c")
    if not (outdir / "main.c").is_file():
        rec["ok"] = False
        rec["error"] = f"compiler emit succeeded but {outdir / 'main.c'} is missing"
    return rec


def build_native_emela(emela: str, project: Path, outdir: Path) -> dict[str, Any]:
    """Run `emela build --target native` and record build time and artifacts."""
    outdir.mkdir(parents=True, exist_ok=True)
    res = build_timed([emela, "build", "--target", "native", "--out-dir", str(outdir), str(project)])
    exe = outdir / "main"
    main_c = outdir / "main.c"
    rec = {
        "ok": res["rc"] == 0 and exe.exists(),
        "rc": res["rc"],
        "seconds": res["seconds"],
        "executable": str(exe) if exe.exists() else None,
        "main_c": str(main_c) if main_c.exists() else None,
        "bytes": exe.stat().st_size if exe.exists() else None,
        "main_c_bytes": main_c.stat().st_size if main_c.exists() else None,
        "error": None,
    }
    if not rec["ok"]:
        rec["error"] = (res["stderr"] or res["stdout"] or "").strip()[-600:] or res.get("error")
    return rec


def compile_source_to_object(cc: str, source: Path, output: Path, flags: Sequence[str] = C_FLAGS,
                             include_dirs: Sequence[Path] = (), extra_flags: Sequence[str] = (),
                             cwd: Path | None = None) -> dict[str, Any]:
    output.parent.mkdir(parents=True, exist_ok=True)
    cmd = [cc, *flags]
    for inc in include_dirs:
        cmd += ["-I", str(inc)]
    cmd += list(extra_flags)
    cmd += ["-c", str(source), "-o", str(output)]
    res = build_timed(cmd, cwd=cwd)
    rec = {
        "ok": res["rc"] == 0 and output.exists(),
        "command": cmd,
        "seconds": res["seconds"],
        "rc": res["rc"],
        "error": None,
        "object": str(output),
    }
    if not rec["ok"]:
        rec["error"] = (res["stderr"] or res["stdout"] or "").strip()[-500:] or res.get("error")
    return rec


# ---------------------------------------------------------------------------
# Object / disassembly inspection


@dataclass
class FunctionMetrics:
    name: str
    instructions: int = 0
    loads: int = 0
    stores: int = 0
    calls: int = 0
    indirect_calls: int = 0
    code_bytes: int | None = None

    def as_dict(self) -> dict[str, Any]:
        return {
            "symbol": self.name,
            "instructions": self.instructions,
            "loads": self.loads,
            "stores": self.stores,
            "calls": self.calls,
            "indirect_calls": self.indirect_calls,
            "code_bytes": self.code_bytes,
        }


_OBJLINE_RE = re.compile(r"^\s*([0-9a-fA-F]+):\s+([a-zA-Z][a-zA-Z0-9.]*)\s*(.*)$")
_FUNCHEAD_RE = re.compile(r"^([0-9a-fA-F]+)\s+<([^>]+)>:\s*$")
_SYMSIZE_RE = re.compile(r"^([0-9a-fA-F]+)\s+.{7}\s+\S+\s+([0-9a-fA-F]+)\s+(.+?)\s*$")


def read_symbol_sizes(objdump: str, obj: Path) -> dict[str, int]:
    res = build_timed([objdump, "-t", str(obj)])
    sizes: dict[str, int] = {}
    if res["rc"] != 0:
        return sizes
    for line in res["stdout"].splitlines():
        m = _SYMSIZE_RE.match(line)
        if not m:
            continue
        try:
            sizes[m.group(3)] = int(m.group(2), 16)
        except ValueError:
            continue
    return sizes


def _memory_operands(mnemonic: str, operands: str) -> tuple[int, int]:
    """Heuristic static load/store count for one Intel-syntax instruction.

    The counts are a documented approximation: `lea` is address arithmetic and
    not counted, `cmp`/`test` read memory, moves store into a memory
    destination, and arithmetic with a memory destination is read-modify-write.
    """
    ops = [o.strip() for o in operands.split(",")] if operands.strip() else []
    mem_idx = [i for i, o in enumerate(ops) if "[" in o and "]" in o]
    if not mem_idx:
        return 0, 0
    m = mnemonic.lower()
    if m == "lea":
        return 0, 0
    read_only = m in {
        "cmp", "test", "ucomisd", "comisd", "ucomiss", "comiss", "bt", "call", "jmp",
    } or m.startswith("j")
    if read_only:
        return len(mem_idx), 0
    if m.startswith("push"):
        return len(mem_idx), 0
    if m.startswith("pop"):
        return 0, len(mem_idx)
    if m.startswith("set"):
        return 0, len(mem_idx)
    rmw = (
        m in {
            "add", "sub", "adc", "sbb", "and", "or", "xor", "inc", "dec", "neg", "not",
            "shl", "shr", "sar", "sal", "rol", "ror", "xadd", "cmpxchg", "imul",
            "mul", "div", "idiv", "addsd", "subsd", "mulsd", "divsd", "addss", "subss",
            "mulss", "divss", "andps", "orps", "xorps", "paddd", "paddq",
        }
    )
    loads = stores = 0
    for idx in mem_idx:
        if idx == 0:
            stores += 1
            if rmw:
                loads += 1
        else:
            loads += 1
    return loads, stores


def disassemble_object(objdump: str, obj: Path) -> dict[str, FunctionMetrics]:
    """Disassemble an object and return per-symbol instruction/load/store metrics."""
    res = build_timed([objdump, "-d", "-M", "intel", "--no-show-raw-insn", str(obj)])
    if res["rc"] != 0 or not res["stdout"]:
        return {}
    sizes = read_symbol_sizes(objdump, obj)
    result: dict[str, FunctionMetrics] = {}
    current: FunctionMetrics | None = None
    for line in res["stdout"].splitlines():
        head = _FUNCHEAD_RE.match(line)
        if head:
            name = head.group(2)
            current = FunctionMetrics(name=name)
            result[name] = current
            continue
        if current is None:
            continue
        if line.strip() == "":
            continue
        m = _OBJLINE_RE.match(line)
        if not m:
            continue
        mnemonic = m.group(2)
        operands = m.group(3).split("#", 1)[0].strip()
        current.instructions += 1
        if mnemonic.lower() in ("call", "callq"):
            current.calls += 1
            if not operands.startswith("0x") and "<" not in operands:
                current.indirect_calls += 1
        loads, stores = _memory_operands(mnemonic, operands)
        current.loads += loads
        current.stores += stores
    for name, metrics in result.items():
        metrics.code_bytes = sizes.get(name)
        if metrics.code_bytes is None:
            # objdump may print aliases/stripped names; try exact before dot suffix.
            base = strip_compiler_suffix(name)
            for k, v in sizes.items():
                if strip_compiler_suffix(k) == base:
                    metrics.code_bytes = v
                    break
    return result


def strip_compiler_suffix(name: str) -> str:
    return re.sub(r"\.(?:constprop|isra|part|cold|clone|localalias)(?:\.\d+)?$", "", name)


def normalize_emela_symbol(name: str) -> str:
    base = strip_compiler_suffix(name)
    return re.sub(r"^e\d+_", "", base)


def _name_matches(base: str, pattern: str) -> bool:
    if pattern.startswith("re:"):
        return re.fullmatch(pattern[3:], base) is not None
    # Suspending functions are emitted as a wrapper plus a `_sm` state machine
    # and a `_resume` entry; the real body is one of those variants.
    return base == pattern or base == pattern + "_sm" or base == pattern + "_resume"


def match_pattern(name: str, pattern: str, emela: bool = True) -> bool:
    base = normalize_emela_symbol(name) if emela else strip_compiler_suffix(name)
    return _name_matches(base, pattern)


def select_symbols(metrics: dict[str, FunctionMetrics], patterns: Sequence[str], emela: bool = True
                   ) -> dict[str, FunctionMetrics]:
    selected = {}
    for sym, m in metrics.items():
        if any(match_pattern(sym, p, emela=emela) for p in patterns):
            selected[sym] = m
    return selected


def aggregate_metrics(selected: dict[str, FunctionMetrics]) -> dict[str, Any] | None:
    if not selected:
        return None
    return {
        "symbols": [m.as_dict() for m in selected.values()],
        "instructions": sum(m.instructions for m in selected.values()),
        "loads": sum(m.loads for m in selected.values()),
        "stores": sum(m.stores for m in selected.values()),
        "calls": sum(m.calls for m in selected.values()),
        "indirect_calls": sum(m.indirect_calls for m in selected.values()),
        "code_bytes": sum(m.code_bytes or 0 for m in selected.values()),
    }


# ---------------------------------------------------------------------------
# Generated C / baseline C parsing and residual classification

ANY_TYPE_RE = re.compile(
    r'(?<!\w)(?:-> any\b|: any(?=[,)])|\[any(?=[,\]])|, any(?=[,\]])|\(any\))'
)

CATEGORIES = [
    "mandatory_semantic",
    "missing_proof",
    "representation_abi",
    "backend_info_loss",
    "optimization_stop_point",
    "measurement_policy",
]

@dataclass(frozen=True)
class Rule:
    id: str
    category: str
    regex: re.Pattern[str]
    description: str


def _rules(entries: Iterable[tuple[str, str, str, str]]) -> list[Rule]:
    return [Rule(i, c, re.compile(p), d) for i, c, p, d in entries]


C_RULES = _rules([
    # Mandatory semantic work: first-defect propagation and with/handler release.
    ("defect_check", "mandatory_semantic", r"\bif\s*\(\s*em_defect\s*!=\s*NULL\s*\)",
     "defect propagation check (first-defect order)"),
    ("defect_raise", "mandatory_semantic",
     r"\b(?:em_raise(?:_at|_cstr)?|em_defect_take|em_defect_resume|em_release_failed|em_release_raised)\s*\(",
     "defect/failure unwinding helper"),
    ("with_release_call", "mandatory_semantic",
     r"\be\d+_[A-Za-z0-9_]*_release(?:_by_[A-Za-z0-9_]+)?_?\s*\(",
     "with/handler release call"),
    # Missing proofs: bounds, COW ownership and uniqueness tests.
    ("bounds_size", "missing_proof", r"\bem_array_size\s*\(", "array length read for a bounds test"),
    ("bounds_guarded_load", "missing_proof", r"\bem_array_load_unchecked\s*\(",
     "load behind a runtime bounds test"),
    ("bounds_guarded_write", "missing_proof", r"\bEM_(?:READ|WRITE)_AT\s*\(",
     "guarded index arithmetic for a by-value array element"),
    ("ownership_test", "missing_proof",
     r"\b(?:em_array_owned_at|em_array_own_copy|em_array_own|em_unique)\s*\(",
     "runtime ownership/uniqueness test"),
    ("cow_set_fallback", "missing_proof", r"\bem_array_set\s*\(",
     "Array.set COW fallback or ownership check"),
    ("range_size", "missing_proof", r"\bem_range_size\s*\(", "range length computation"),
    # Representation / ABI: boxes, RC generic drops, descriptors, closure env, Any.
    ("refcount_drop", "representation_abi", r"\bem_drop(?:_block|_shared)?\s*\(",
     "generic reference-count drop"),
    ("refcount_dup", "representation_abi", r"\bem_dup\s*\(", "reference-count increment"),
    ("box_alloc", "representation_abi", r"\b(?:em_alloc|em_alloc_slow|em_box_value|em_box_value_sized)\s*\(",
     "box/aggregate allocation"),
    ("descriptor_use", "representation_abi",
     r"&(?:em_a?d\d+|em_desc_[A-Za-z0-9_]+)\b", "runtime descriptor reference"),
    ("closure_env_slot", "representation_abi",
     r"->slots\[\d+\]\s*=\s*\(em_word\)\{\.fn\s*=|\bem_closure_fn\b|->slots\[\d+\]\.p\b",
     "closure environment storage/read"),
    ("any_boundary_call", "representation_abi", r"\be\d+_[A-Za-z0-9_]*_any_*\s*\(",
     "generic Any-boundary function call"),
    ("generic_array_descriptor", "representation_abi", r"\bem_desc_array_val\b",
     "generic array-element descriptor"),
    # Backend information loss: opaque runtime calls.
    ("opaque_string_runtime", "backend_info_loss",
     r"\b(?:em_str_eq|em_string_[a-z_]+|em_show_[a-z_]+)\s*\(",
     "opaque string/show runtime call"),
    ("opaque_array_runtime", "backend_info_loss",
     r"\b(?:em_array_new|em_array_from_list|em_array_fill|em_array_change_len|"
     r"em_array_at_agg|em_array_load_unchecked_agg|em_array_set_agg|em_array_get|em_array_slice|em_array_concat)\s*\(",
     "opaque array runtime call"),
    ("opaque_float_runtime", "backend_info_loss",
     r"\b(?:em_float_round|em_float_to_string|em_float_parse)\s*\(", "opaque Float runtime call"),
    # Optimisation stop point: indirect closure call after monomorphisation.
    ("closure_indirect_call", "optimization_stop_point", r"\bem_closure_fn\s*\(",
     "indirect call through a closure environment"),
])

CORE_RULES = _rules([
    ("with_release", "mandatory_semantic",
     r"\bwith\s*\{|\b[A-Za-z0-9_]+\$release\s*\(", "with scope / release operation"),
    ("defect_raise", "mandatory_semantic", r"@panic\s*\(|\bassert\s+\w", "defect/panic path"),
    ("array_size", "missing_proof",
     r"@Std\.Array\.size\b|@\$Array\.size\b|\bArray\.size\b", "Array.size before a bounds test"),
    ("array_get", "missing_proof",
     r"@Std\.Array\.get\b|@\$Array\.load_unchecked\b|@\$?Array\.get\b", "Array.get/unchecked load"),
    ("array_set", "missing_proof", r"@Std\.Array\.set\b|@\$Array\.set\b|\bArray\.set\b",
     "Array.set ownership/COW operation"),
    ("bounds_if", "missing_proof", r"\(\w+%\d+ >=\[Int\] 0\) &&\[Bool\]", "generated bounds test"),
    ("ownership_unique", "missing_proof", r"\bem_unique\b|\bunique\b", "uniqueness test"),
    ("any_type", "representation_abi", ANY_TYPE_RE.pattern, "Any type token"),
    ("cell_runtime", "representation_abi", r"@\$Cell\.(?:get|set|new)\b", "mutable cell runtime operation"),
    ("closure_env", "representation_abi", r"\benv_get\b|\bclosure\b", "closure environment operation"),
    ("external_host_call", "backend_info_loss",
     r"@(?:Rootstock\.[A-Za-z0-9_$.]+|\w+\.host_[A-Za-z0-9_]+)\s*\(", "opaque host/runtime call"),
    ("indirect_call", "optimization_stop_point", r"\(\w+%\d+\)\(", "indirect call"),
    ("let_lambda", "optimization_stop_point", r"\blet\s+\w+%\d+(?:\s*:\s*[^=\n]+)?\s*=\s*fn\b",
     "let-bound lambda left inside a function"),
])

# Exact mapping from the stats lines emitted by the compiler instrumentation to
# the residual categories. Core rule names are matched exactly; LIR deopt fields
# are matched by their exact `Stats` field name. Unknown names are kept in the
# structured stats output and reported as unmapped, never guessed.
CORE_RULE_CATEGORY = {
    # Missing proofs: bounds, loop ranges and purity needed to remove checks.
    "bounds": "missing_proof",
    "sizes": "missing_proof",
    "in_range": "missing_proof",
    "cse": "missing_proof",
    # Optimisation stop points: rules whose precondition/shape/specialisation
    # stopped the current pipeline.
    "delta": "optimization_stop_point",
    "mono-delta": "optimization_stop_point",
    "beta": "optimization_stop_point",
    "eta": "optimization_stop_point",
    "iota": "optimization_stop_point",
    "zeta": "optimization_stop_point",
    "rebuild": "optimization_stop_point",
    "fold": "optimization_stop_point",
    "algebra": "optimization_stop_point",
    "ceval": "optimization_stop_point",
    "handlers": "optimization_stop_point",
    "elementwise": "optimization_stop_point",
    "forward": "optimization_stop_point",
    "unswitch": "optimization_stop_point",
    "invariant-vars": "optimization_stop_point",
    "split-vars": "optimization_stop_point",
    "fusion": "optimization_stop_point",
    "option_or": "optimization_stop_point",
    "array_get_match": "optimization_stop_point",
    "bytes_option_or": "optimization_stop_point",
    "bytes_get_match": "optimization_stop_point",
    "map_map": "optimization_stop_point",
    "fold_map": "optimization_stop_point",
    "filter_map": "optimization_stop_point",
    "fold_filter": "optimization_stop_point",
    "map_filter": "optimization_stop_point",
    "array_map_map": "optimization_stop_point",
    "array_fold_map": "optimization_stop_point",
    "array_filter": "optimization_stop_point",
    "array_fold": "optimization_stop_point",
    "array_map": "optimization_stop_point",
    "range_fold": "optimization_stop_point",
    "range_map_array": "optimization_stop_point",
    "range_map": "optimization_stop_point",
    "string_concat": "optimization_stop_point",
    "array_compose": "optimization_stop_point",
    "array_pipeline": "optimization_stop_point",
    # LIR rule names that may appear in older/combined stats inputs.
    "rc": "representation_abi",
    "closure": "representation_abi",
    "drop": "representation_abi",
    "sra": "representation_abi",
    "reuse": "representation_abi",
    "borrow": "representation_abi",
    "devirt": "optimization_stop_point",
    "array_loops": "missing_proof",
}

# Exact LIR `Stats` deopt counter fields (the `Debug` format emitted by
# `IRMEASURE lir-<stage> Stats { field: value, ... }`).
LIR_DEOPT_FIELD_CATEGORY = {
    "array_loop_deopts": "missing_proof",
    "rc_borrow_deopts": "missing_proof",
    "dce_deopts": "missing_proof",
    "sra_deopts": "representation_abi",
    "sra_closure_deopts": "representation_abi",
    "drop_deopts": "representation_abi",
    "devirt_deopts": "optimization_stop_point",
}

ELEMENTWISE_FIELDS = (
    "applied", "deopt", "flatten", "project", "copy", "dead", "in_range", "array_compose",
)

# Explicit mapping from the plan's residual buckets to the classifier's
# pattern rule ids. A rule may occur in more than one bucket where its work has
# two aspects (for example a box allocation is both `box` and `extra_memory_operations`).
PLAN_BUCKET_RULES = {
    "mandatory_checks": [
        "defect_check", "defect_raise", "with_release", "with_release_call",
        "float_contract_guard",
    ],
    "rc_drop": ["refcount_drop", "refcount_dup"],
    "box": [
        "box_alloc", "descriptor_use", "generic_array_descriptor",
        "any_boundary_call", "closure_env_slot",
    ],
    "bounds_cow_checks": [
        "bounds_size", "bounds_guarded_load", "bounds_guarded_write",
        "ownership_test", "cow_set_fallback", "range_size",
        "array_size", "array_get", "array_set", "bounds_if", "ownership_unique",
    ],
    "indirect_call": [
        "closure_indirect_call", "indirect_call", "let_lambda", "closure_env",
    ],
    "runtime_call": [
        "opaque_string_runtime", "opaque_array_runtime", "opaque_float_runtime",
        "external_host_call",
    ],
    "extra_memory_operations": [
        "box_alloc", "descriptor_use", "generic_array_descriptor",
        "any_boundary_call", "closure_env_slot", "refcount_dup", "refcount_drop",
        "opaque_array_runtime", "cell_runtime",
    ],
}


@dataclass
class CFunction:
    name: str
    body: str
    line: int


def mask_c_noncode(text: str) -> str:
    """Replace comments and string/char literals by spaces, keeping newlines."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif text[i] in ('"', "'"):
            quote = text[i]
            out[i] = " "
            i += 1
            while i < n:
                if text[i] == "\\":
                    out[i] = " "
                    if i + 1 < n:
                        out[i + 1] = " "
                    i += 2
                    continue
                ch = text[i]
                out[i] = " " if ch != "\n" else "\n"
                i += 1
                if ch == quote:
                    break
        else:
            i += 1
    return "".join(out)


_FUNC_START_RE = re.compile(
    r"(?m)^static\s+(?:inline\s+)?[^;{}\n]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*?)\)\s*\{"
)


def extract_c_functions(text: str) -> list[CFunction]:
    masked = mask_c_noncode(text)
    funcs: list[CFunction] = []
    for m in _FUNC_START_RE.finditer(masked):
        name = m.group(1)
        brace = m.end() - 1
        depth = 0
        end = None
        for i in range(brace, len(masked)):
            ch = masked[i]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    end = i + 1
                    break
        if end is None:
            continue
        line = text.count("\n", 0, m.start()) + 1
        funcs.append(CFunction(name=name, body=text[brace + 1:end - 1], line=line))
    return funcs


def select_c_functions(funcs: Sequence[CFunction], patterns: Sequence[str], emela: bool = True) -> list[CFunction]:
    out = []
    for f in funcs:
        base = normalize_emela_symbol(f.name) if emela else strip_compiler_suffix(f.name)
        if any(_name_matches(base, p) for p in patterns):
            out.append(f)
    return out


def classify_c_text(text: str, patterns: Sequence[str] | None = None, emela: bool = True,
                    all_functions: bool = False) -> dict[str, Any]:
    funcs = extract_c_functions(text)
    if patterns is not None and not all_functions:
        selected = select_c_functions(funcs, patterns, emela=emela)
    else:
        selected = list(funcs)
    rule_counts: Counter[str] = Counter()
    by_function: dict[str, dict[str, int]] = {}
    for f in selected:
        masked = mask_c_noncode(f.body)
        fcounts = {}
        for rule in C_RULES:
            n = len(rule.regex.findall(masked))
            if n:
                fcounts[rule.id] = n
                rule_counts[rule.id] += n
        by_function[f.name] = fcounts
    file_counts: Counter[str] = Counter()
    if "fp-contract=off" in text:
        file_counts["float_contract_guard"] = 1
    return {
        "functions_found": [f.name for f in funcs],
        "selected_functions": [f.name for f in selected],
        "rule_counts": dict(sorted(rule_counts.items())),
        "file_counts": dict(sorted(file_counts.items())),
        "by_function": by_function,
    }


def category_of_rule(rule_id: str) -> str | None:
    for rule in C_RULES:
        if rule.id == rule_id:
            return rule.category
    if rule_id == "float_contract_guard":
        return "mandatory_semantic"
    for rule in CORE_RULES:
        if rule.id == rule_id:
            return rule.category
    return None


def categories_from_rule_counts(rule_counts: dict[str, int]) -> dict[str, int]:
    out = Counter()
    for rule_id, n in rule_counts.items():
        cat = category_of_rule(rule_id)
        if cat:
            out[cat] += n
    return dict(sorted(out.items()))


def split_core_functions(text: str) -> list[tuple[str, bool, str]]:
    fn_re = re.compile(r"(?m)^((?:export )?(?:suspend )?(?:const )?fn )")
    starts = [m.start() for m in fn_re.finditer(text)]
    starts.append(len(text))
    out: list[tuple[str, bool, str]] = []
    for a, b in zip(starts, starts[1:]):
        chunk = text[a:b]
        first = chunk.splitlines()[0] if chunk else ""
        m = re.search(r"\bfn\s+([^\s(]+)", first)
        name = m.group(1) if m else "<unknown>"
        hot = ("loop(" in chunk) or ("recur(" in chunk)
        out.append((name, hot, chunk))
    return out


def classify_core_text(text: str, functions: Sequence[str] | None = None) -> dict[str, Any]:
    chunks = split_core_functions(text)
    rule_counts: Counter[str] = Counter()
    by_function: dict[str, dict[str, int]] = {}
    hot_names = []
    for name, hot, chunk in chunks:
        if not hot:
            continue
        hot_names.append(name)
        if functions is not None and not any(
            name == p or name.endswith("." + p) or
            (p.startswith("re:") and re.fullmatch(p[3:], name.split(".")[-1]) is not None)
            for p in functions
        ):
            continue
        fcounts = {}
        for rule in CORE_RULES:
            n = len(rule.regex.findall(chunk))
            if n:
                fcounts[rule.id] = n
                rule_counts[rule.id] += n
        by_function[name] = fcounts
    return {
        "hot_functions": hot_names,
        "rule_counts": dict(sorted(rule_counts.items())),
        "by_function": by_function,
    }


def parse_stats_json(paths: Sequence[Path]) -> dict[str, Any]:
    """Aggregate `IRMEASURE` stats lines from `collect_stats.py` JSON files.

    Parses the real line formats emitted by the compiler and expected by
    `aggregate_stats.py`:

    - `IRMEASURE core <rule> applied=<n> deopt=<n>`
    - `IRMEASURE core elementwise applied=<n> deopt=<n> flatten=<n> project=<n>
      copy=<n> dead=<n> in_range=<n> array_compose=<n>`
    - `IRMEASURE core fusion-stats [<n>, <n>, ...]`
    - `IRMEASURE lir-(flow|mid|heap) Stats { field: value, ... }`

    Core rule names and LIR deopt field names are mapped to categories by exact
    lookup; unmapped names are kept separately.
    """
    core_applied: Counter[str] = Counter()
    core_deopt: Counter[str] = Counter()
    elementwise = {k: 0 for k in ELEMENTWISE_FIELDS}
    elementwise_lines = 0
    fusion_stats: list[list[int]] = []
    lir_stages: dict[str, dict[str, int]] = {}
    lir_counter: Counter[str] = Counter()
    files = []
    for path in paths:
        try:
            data = json.loads(Path(path).read_text())
        except Exception:
            continue
        files.append(str(path))
        for prog, rec in data.items():
            for line in rec.get("stats_lines", []):
                line = line.strip()
                m = re.match(
                    r"IRMEASURE core elementwise applied=(\d+) deopt=(\d+) flatten=(\d+) "
                    r"project=(\d+) copy=(\d+) dead=(\d+) in_range=(\d+) array_compose=(\d+)$",
                    line,
                )
                if m:
                    elementwise_lines += 1
                    for key, val in zip(ELEMENTWISE_FIELDS, m.groups()):
                        elementwise[key] += int(val)
                    continue
                m = re.match(r"IRMEASURE core fusion-stats \[([0-9, ]*)\]$", line)
                if m:
                    vals = [int(x) for x in m.group(1).split(",") if x.strip()]
                    fusion_stats.append(vals)
                    continue
                m = re.match(r"IRMEASURE core (\S+) applied=(\d+) deopt=(\d+)$", line)
                if m:
                    rule, a, d = m.group(1), int(m.group(2)), int(m.group(3))
                    core_applied[rule] += a
                    core_deopt[rule] += d
                    continue
                m = re.match(r"IRMEASURE lir-(flow|mid|heap) Stats \{ (.+) \}$", line)
                if m:
                    stage = m.group(1)
                    fields = {}
                    for fm in re.finditer(r"(\w+): (\d+)", m.group(2)):
                        key, val = fm.group(1), int(fm.group(2))
                        fields[key] = fields.get(key, 0) + val
                        lir_counter[key] += val
                    dest = lir_stages.setdefault(stage, {})
                    for key, val in fields.items():
                        dest[key] = dest.get(key, 0) + val
                    continue

    # The elementwise aggregate line already includes array_compose applied and
    # deopt counts. If an older stats stream also emitted a separate
    # `IRMEASURE core array_compose` line, drop that duplicate from the core
    # rule totals rather than counting it twice.
    ignored_array_compose: dict[str, int] = {}
    if elementwise_lines > 0:
        for key, counter in (("applied", core_applied), ("deopt", core_deopt)):
            value = counter.pop("array_compose", None)
            if value is not None:
                ignored_array_compose[key] = value

    by_category: Counter[str] = Counter()
    unmapped: Counter[str] = Counter()
    for rule, n in core_deopt.items():
        cat = CORE_RULE_CATEGORY.get(rule)
        if cat:
            by_category[cat] += n
        else:
            unmapped[rule] += n
    if elementwise["deopt"]:
        cat = CORE_RULE_CATEGORY["elementwise"]
        by_category[cat] += elementwise["deopt"]
    lir_deopt_by_category: Counter[str] = Counter()
    lir_unmapped: Counter[str] = Counter()
    for field, n in lir_counter.items():
        if not (field.endswith("deopt") or field.endswith("deopts")):
            continue
        cat = LIR_DEOPT_FIELD_CATEGORY.get(field)
        if cat:
            lir_deopt_by_category[cat] += n
        else:
            lir_unmapped[field] += n
    fusion_sums: list[int] | None = None
    if fusion_stats and len({len(v) for v in fusion_stats}) == 1:
        fusion_sums = [sum(v[i] for v in fusion_stats) for i in range(len(fusion_stats[0]))]
    return {
        "files": files,
        "core_applied": dict(sorted(core_applied.items())),
        "core_deopt": dict(sorted(core_deopt.items())),
        "core_deopt_by_category": dict(sorted(by_category.items())),
        "core_deopt_unmapped": dict(sorted(unmapped.items())),
        "core_elementwise": {**elementwise, "lines": elementwise_lines},
        "ignored_array_compose_duplicate": ignored_array_compose,
        "core_fusion_stats": {
            "records": len(fusion_stats),
            "by_record_sums": fusion_sums,
            "length": len(fusion_stats[0]) if fusion_stats else 0,
        },
        "lir_stages": {k: dict(sorted(v.items())) for k, v in sorted(lir_stages.items())},
        "lir_counters": dict(sorted(lir_counter.items())),
        "lir_deopt_by_category": dict(sorted(lir_deopt_by_category.items())),
        "lir_deopt_unmapped": dict(sorted(lir_unmapped.items())),
    }


# ---------------------------------------------------------------------------
# Instrumented basic-block execution proxy

COVERAGE_C_SOURCE = r"""
#include <stdio.h>
#include <stdlib.h>

static unsigned long long ir_measure_bb_count;

void __sanitizer_cov_trace_pc(void);
void __sanitizer_cov_trace_pc(void) { ir_measure_bb_count++; }

__attribute__((destructor)) static void ir_measure_bb_done(void) {
  const char *path = getenv("IR_MEASURE_BB_OUT");
  if (path != NULL) {
    FILE *f = fopen(path, "w");
    if (f != NULL) {
      fprintf(f, "%llu\n", ir_measure_bb_count);
      fclose(f);
    }
  }
}
"""


def compile_coverage_object(cc: str, workdir: Path) -> dict[str, Any]:
    workdir.mkdir(parents=True, exist_ok=True)
    src = workdir / "ir_measure_coverage.c"
    src.write_text(COVERAGE_C_SOURCE)
    obj = workdir / "ir_measure_coverage.o"
    res = build_timed([cc, "-std=c11", "-O2", "-c", str(src), "-o", str(obj)])
    return {"ok": res["rc"] == 0 and obj.exists(), "object": str(obj), "error": res.get("error") or res.get("stderr")}


def compile_instrumented_binary(cc: str, sources: Sequence[str], coverage_obj: Path, output: Path,
                                cwd: Path | None = None, flags: Sequence[str] = C_FLAGS,
                                libs: Sequence[str] = ("-lm",)) -> dict[str, Any]:
    output.parent.mkdir(parents=True, exist_ok=True)
    cmd = [cc, *flags, "-fsanitize-coverage=trace-pc", "-o", str(output), *map(str, sources),
           str(coverage_obj), *libs]
    res = build_timed(cmd, cwd=cwd)
    return {
        "ok": res["rc"] == 0 and output.exists(),
        "command": cmd,
        "seconds": res["seconds"],
        "rc": res["rc"],
        "error": None if res["rc"] == 0 else (res["stderr"] or res["stdout"] or "").strip()[-500:],
    }


def run_basic_blocks(binary: Path, args: Sequence[str] = (), cwd: Path | None = None,
                     timeout: float | None = None) -> dict[str, Any]:
    with tempfile.TemporaryDirectory() as td:
        bb_file = Path(td) / "bb.txt"
        env = dict(os.environ, IR_MEASURE_BB_OUT=str(bb_file))
        res = run_timed([str(binary), *map(str, args)], cwd=cwd, env=env, timeout=timeout)
        count = None
        if bb_file.exists():
            try:
                count = int(bb_file.read_text().strip())
            except ValueError:
                count = None
        res["basic_blocks"] = count
        return res


def perf_stat(perf: str, command: Sequence[str], cwd: Path | None = None,
              metrics: str = "instructions,cycles") -> dict[str, Any]:
    cmd = [perf, "stat", "-x", ",", "-e", metrics, "--", *map(str, command)]
    res = build_timed(cmd, cwd=cwd)
    values: dict[str, float] = {}
    if res["rc"] == 0:
        for line in res["stderr"].splitlines():
            parts = line.split(",")
            if len(parts) >= 3:
                try:
                    values[parts[2].strip()] = float(parts[0])
                except ValueError:
                    pass
    return {
        "ok": res["rc"] == 0 and bool(values),
        "values": values,
        "error": None if res["rc"] == 0 else (res["stderr"] or res["stdout"] or "").strip()[-400:],
    }
