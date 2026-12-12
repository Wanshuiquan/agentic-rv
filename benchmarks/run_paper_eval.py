#!/usr/bin/env -S python3 -s
"""Unified CAV Section 5 Experimental Evaluation Runner (RQ0-RQ4)."""

import argparse
import csv
import datetime as dt
import json
import math
import os
import platform
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

_BENCH_DIR = str(Path(__file__).resolve().parent)
if _BENCH_DIR not in sys.path:
    sys.path.insert(0, _BENCH_DIR)
from cargo_paths import (
    compute_source_tree_sha256,
    extract_csv_provenance_body,
    json_loads_unique,
    read_csv_with_provenance,
    resolve_cargo_target_dir,
)


RQ2_PRESETS = {
    "pilot": {
        "windows": "10,50,100,500",
        "events": "600",
        "tail_events": "2000",
        "timeout_ms": "100",
        "rebuild_factor": "2",
    },
    "full": {
        "windows": "10,50,100,500,1000,5000,10000,50000",
        "events": "5000",
        "tail_events": "50000",
        "timeout_ms": "1000",
        "rebuild_factor": "2",
    },
}

RQ3_PRESETS = {
    "pilot": {
        "tenants": "100,500,1000",
        "events_per_tenant": "10",
        "z3_max_tenants": "1000",
        "long_n": "100000",
    },
    "full": {
        "tenants": "100,500,1000,5000,10000,50000,100000",
        "events_per_tenant": "20",
        "z3_max_tenants": "5000",
        "long_n": "10000000",
    },
}

RQ4_PRESETS = {
    "pilot": {
        "events": "50000",
        "rss_events": "200000",
        "rss_checkpoints": "40",
    },
    "full": {
        "events": "500000",
        "rss_events": "10000000",
        "rss_checkpoints": "100",
    },
}

RQ5_PRESETS = {
    "pilot": {
        "windows": "5,10,20",
        "events": "40",
        "threads": "16",
        "batches": "64,512,4096",
        "fallback_rates": "0.0,0.05,0.20",
        "timeout_ms": "500",
    },
    "full": {
        "windows": "5,10,20,50",
        "events": "100",
        "threads": "16",
        "batches": "64,512,4096,16384,50000",
        "fallback_rates": "0.0,0.05,0.20",
        "timeout_ms": "1000",
    },
}

RQ6_PRESETS = {
    "pilot": {
        "threads": "16",
        "tenants": "64",
        "events_per_tenant": "20",
        "windows": "10,50,100",
    },
    "full": {
        "threads": "16",
        "tenants": "256",
        "events_per_tenant": "50",
        "windows": "10,50,100,500",
    },
}


def run_cmd(
    cmd: List[str],
    cwd: Path,
    env: Optional[Dict[str, str]] = None,
    capture: bool = False,
) -> subprocess.CompletedProcess:
    print(f"+ {' '.join(cmd)}", flush=True)
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        check=True,
        text=True,
        capture_output=capture,
    )


def try_cmd_output(cmd: List[str], cwd: Path, env: Optional[Dict[str, str]] = None) -> str:
    try:
        res = subprocess.run(
            cmd,
            cwd=str(cwd),
            env=env,
            check=True,
            text=True,
            capture_output=True,
        )
        return res.stdout.strip()
    except Exception:
        return "unavailable"


def detect_hardware(repo_root: Path, env: Dict[str, str], cuda_mode: str) -> Dict[str, Any]:
    cpu_model = platform.processor() or "unknown"
    try:
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8").splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass

    host_ram_kib = 0
    try:
        for line in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if line.startswith("MemTotal:"):
                host_ram_kib = int(line.split()[1])
                break
    except OSError:
        pass

    gpu_device = "none (CpuSimBackend)"
    nvidia_out = try_cmd_output(
        ["nvidia-smi", "--query-gpu=name,memory.total", "--format=csv,noheader"],
        cwd=repo_root,
        env=env,
    )
    if nvidia_out != "unavailable" and nvidia_out:
        gpu_device = f"{nvidia_out} (cuda_mode={cuda_mode})"

    lean_tc = "unknown"
    tc_file = repo_root / "formalization" / "crv-lean" / "lean-toolchain"
    if tc_file.exists():
        lean_tc = tc_file.read_text(encoding="utf-8").strip()

    git_sha = try_cmd_output(["git", "rev-parse", "HEAD"], cwd=repo_root, env=env)
    git_dirty: Optional[bool]
    dirty_override = env.get("CRV_GIT_DIRTY")
    if dirty_override is not None and dirty_override.strip():
        norm_dirty = dirty_override.strip().lower()
        if norm_dirty in ("1", "true", "yes"):
            git_dirty = True
        elif norm_dirty in ("0", "false", "no"):
            git_dirty = False
        else:
            raise ValueError(f"Invalid CRV_GIT_DIRTY environment value `{dirty_override}`")
    elif not (repo_root / ".git").exists():
        git_dirty = None
    else:
        try:
            st_res = subprocess.run(
                ["git", "status", "--porcelain"],
                cwd=str(repo_root),
                env=env,
                check=False,
                text=True,
                capture_output=True,
            )
            git_dirty = bool(st_res.stdout.strip()) if st_res.returncode == 0 else None
        except OSError:
            git_dirty = None
    source_tree_sha256, source_tree_file_count = compute_source_tree_sha256(repo_root)

    return {
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "git_commit": git_sha,
        "git_dirty": git_dirty,
        "source_tree_sha256": source_tree_sha256,
        "source_tree_file_count": source_tree_file_count,
        "cpu_model": cpu_model,
        "cpu_logical_cores": os.cpu_count() or 1,
        "host_ram_kib": host_ram_kib,
        "host_ram_gib": round(host_ram_kib / (1024 * 1024), 2) if host_ram_kib else 0.0,
        "gpu_device": gpu_device,
        "rustc_version": try_cmd_output(["rustc", "--version"], cwd=repo_root, env=env),
        "z3_version": try_cmd_output(["z3", "--version"], cwd=repo_root, env=env),
        "lean_toolchain": lean_tc,
        "python_version": platform.python_version(),
    }


def parse_json_from_stdout(raw: str) -> Any:
    raw = raw.strip()
    if not raw:
        return {"raw_stdout": ""}
    try:
        return json_loads_unique(raw)
    except json.JSONDecodeError:
        for line in reversed(raw.splitlines()):
            line_s = line.strip()
            if line_s.startswith("{") or line_s.startswith("["):
                try:
                    return json_loads_unique(line_s)
                except json.JSONDecodeError:
                    continue
        return {"raw_stdout": raw}


def _assert_parity_gate(label: str, payload: Any) -> Dict[str, Any]:
    if not isinstance(payload, dict):
        raise RuntimeError(f"RQ0 {label} parity output is not a JSON object: {payload!r}")
    if label == "nra_parity":
        required_keys = {"temporal_cases", "temporal_points", "batch_cases", "batch_formulas", "parity_mismatch"}
        allowed_keys = required_keys | {"passed"}
    else:
        required_keys = {"cases", "points", "parity_mismatch"}
        allowed_keys = {"cases", "points", "parity_mismatch", "passed"}
    extra_keys = sorted(set(payload.keys()) - allowed_keys)
    if extra_keys:
        raise RuntimeError(f"RQ0 {label} contains disallowed keys {extra_keys}: {payload!r}")
    for key in sorted(required_keys):
        val = payload.get(key)
        if type(val) is not int:
            raise RuntimeError(f"RQ0 {label} missing integer field `{key}`: {payload!r}")
    if "passed" in payload and payload["passed"] is not True:
        raise RuntimeError(f"RQ0 {label} `passed` must be True: {payload!r}")
    if label == "nra_parity":
        if (
            payload["temporal_cases"] <= 0
            or payload["temporal_points"] <= 0
            or payload["batch_cases"] <= 0
            or payload["batch_formulas"] <= 0
        ):
            raise RuntimeError(f"RQ0 {label} reported zero cases/points/formulas: {payload!r}")
    elif payload["cases"] <= 0 or payload["points"] <= 0:
        raise RuntimeError(f"RQ0 {label} reported zero cases/points: {payload!r}")
    if payload["parity_mismatch"] != 0:
        raise RuntimeError(f"RQ0 {label} parity mismatch != 0: {payload!r}")
    return payload


def validate_rq0_gate_file(gate_path: Path) -> Dict[str, Any]:
    if not gate_path.is_file() or gate_path.stat().st_size == 0:
        raise RuntimeError(f"Missing or empty RQ0 sanity gate file: {gate_path}")
    try:
        gate = json_loads_unique(gate_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise RuntimeError(f"Invalid RQ0 sanity gate JSON `{gate_path}`: {exc}") from exc
    if not isinstance(gate, dict):
        raise RuntimeError(f"RQ0 sanity gate `{gate_path}` root is not a JSON object")
    expected_sections = {"micro_parity", "suite2_parity", "nra_parity"}
    if set(gate.keys()) != expected_sections:
        raise RuntimeError(
            f"RQ0 sanity gate `{gate_path}` section keys mismatch: "
            f"got {sorted(gate.keys())}, expected {sorted(expected_sections)}"
        )
    for section in ("micro_parity", "suite2_parity", "nra_parity"):
        sub = gate.get(section)
        if not isinstance(sub, dict):
            raise RuntimeError(f"RQ0 sanity gate `{gate_path}` missing `{section}` object")
        _assert_parity_gate(section, sub)
    return gate


def run_rq0(
    smt_bin: Path,
    repo_root: Path,
    out_dir: Path,
    env: Dict[str, str],
    cmd_log: List[str],
) -> None:
    manifest_path = repo_root / "benchmarks" / "policies" / "suite2" / "manifest.json"
    nra_manifest_path = repo_root / "benchmarks" / "policies" / "suite3_nra" / "manifest.json"
    micro_cmd = [str(smt_bin), "parity"]
    suite2_cmd = [str(smt_bin), "suite2-parity", "--manifest", str(manifest_path)]
    nra_cmd = [str(smt_bin), "nra-parity", "--manifest", str(nra_manifest_path)]

    cmd_log.append(" ".join(micro_cmd))
    res_micro = run_cmd(micro_cmd, cwd=repo_root / "crv-rust", env=env, capture=True)

    cmd_log.append(" ".join(suite2_cmd))
    res_suite2 = run_cmd(suite2_cmd, cwd=repo_root / "crv-rust", env=env, capture=True)

    cmd_log.append(" ".join(nra_cmd))
    res_nra = run_cmd(nra_cmd, cwd=repo_root / "crv-rust", env=env, capture=True)

    micro_gate = _assert_parity_gate("micro_parity", parse_json_from_stdout(res_micro.stdout))
    suite2_gate = _assert_parity_gate("suite2_parity", parse_json_from_stdout(res_suite2.stdout))
    nra_gate = _assert_parity_gate("nra_parity", parse_json_from_stdout(res_nra.stdout))

    gate = {
        "micro_parity": micro_gate,
        "suite2_parity": suite2_gate,
        "nra_parity": nra_gate,
    }
    out_path = out_dir / "rq0_sanity_gate.json"
    out_path.write_text(json.dumps(gate, indent=2) + "\n", encoding="utf-8")
    validate_rq0_gate_file(out_path)
    print(f"Wrote {out_path}", flush=True)


RSS_ENGINE_MAP = {
    "in-memory": "in_memory_engine",
    "local": "local_engine",
    "crv-dogwood": "crv_dogwood",
    "crv-window-evict": "crv_window_evict",
}


def _read_csv_skip_comments(path: Path) -> List[Dict[str, str]]:
    rows, _ = read_csv_with_provenance(path)
    return rows


REQUIRED_DOGWOOD_COMPARE_FILES = (
    "dogwood_streaming.csv",
    "dogwood_correlated.csv",
    "dogwood_durable.csv",
    "dogwood_rss.csv",
    "dogwood_parity.csv",
    "dogwood_compare.json",
)

_HEX40_RE = re.compile(r"^[0-9a-fA-F]{40}$")
_HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}$")


def _parse_pos_float(val: Any, col: str, path: Path) -> float:
    try:
        num = float(val)
    except (TypeError, ValueError) as exc:
        raise RuntimeError(f"{path} invalid float `{col}`={val!r}") from exc
    if not math.isfinite(num) or num <= 0.0:
        raise RuntimeError(f"{path} non-finite/non-positive `{col}`={val!r}")
    return num


def _parse_nonneg_float(val: Any, col: str, path: Path) -> float:
    try:
        num = float(val)
    except (TypeError, ValueError) as exc:
        raise RuntimeError(f"{path} invalid float `{col}`={val!r}") from exc
    if not math.isfinite(num) or num < 0.0:
        raise RuntimeError(f"{path} non-finite/negative `{col}`={val!r}")
    return num


def _parse_pos_int(val: Any, col: str, path: Path) -> int:
    try:
        num = int(str(val).strip())
    except (TypeError, ValueError) as exc:
        raise RuntimeError(f"{path} invalid integer `{col}`={val!r}") from exc
    if num <= 0:
        raise RuntimeError(f"{path} non-positive `{col}`={val!r}")
    return num


def _read_nonempty_csv_checked(path: Path, required_cols: set[str]) -> Tuple[List[Dict[str, str]], Optional[Dict[str, Any]]]:
    if not path.is_file() or path.stat().st_size == 0:
        raise RuntimeError(f"Missing or empty required CSV: {path}")
    rows, prov = read_csv_with_provenance(path)
    if not rows:
        raise RuntimeError(f"CSV has header only / zero rows: {path}")
    cols = set(rows[0].keys())
    missing = sorted(required_cols - cols)
    if missing:
        raise RuntimeError(f"CSV `{path}` missing required columns {missing}")
    return rows, prov


def _is_real_gpu_device(val: Any) -> bool:
    if not isinstance(val, str):
        return False
    low = val.strip().lower()
    if not low:
        return False
    if any(tok in low for tok in ("none", "cpusim", "unknown", "unavailable")):
        return False
    if re.search(r"\bcpu\b", low):
        return False
    return True


def _normalize_gpu_identity(val: str) -> str:
    s = val.strip()
    if s.startswith("CudaHardware(") and s.endswith(")"):
        s = s[len("CudaHardware("):-1].strip()
    if "," in s:
        s = s.split(",", 1)[0].strip()
    s = re.sub(r"\s*\(cuda_mode=[^)]*\)\s*$", "", s).strip()
    return s.lower()


def _validate_dw_provenance(label: str, prov: Any) -> Tuple[str, str, int]:
    if not isinstance(prov, dict):
        raise RuntimeError(f"RQ1 dogwood_compare `{label}` missing provenance object")
    gc = prov.get("git_commit")
    if not isinstance(gc, str) or not _HEX40_RE.fullmatch(gc):
        raise RuntimeError(f"RQ1 dogwood_compare `{label}` invalid 40-hex `git_commit`: {gc!r}")
    sha = prov.get("source_tree_sha256")
    if not isinstance(sha, str) or not _HEX64_RE.fullmatch(sha) or sha == ("0" * 64):
        raise RuntimeError(f"RQ1 dogwood_compare `{label}` invalid non-zero 64-hex `source_tree_sha256`: {sha!r}")
    cnt = prov.get("source_file_count", prov.get("source_tree_file_count"))
    if type(cnt) is not int or cnt <= 0:
        raise RuntimeError(f"RQ1 dogwood_compare `{label}` invalid positive `source_file_count`: {cnt!r}")
    return gc.lower(), sha.lower(), cnt


def validate_rq1_outputs(out_dir: Path) -> None:
    rq1_path = out_dir / "rq1_dogwood_suite1.csv"
    rows, _ = _read_nonempty_csv_checked(
        rq1_path,
        {
            "suite",
            "workload",
            "k_partitions",
            "n",
            "window",
            "engine",
            "layer",
            "median_ms",
            "amortized_us",
            "events_per_sec",
            "peak_rss_mib",
            "parity_ok",
        },
    )
    suites = {str(r["suite"]).strip() for r in rows}
    req_suites = {"streaming", "correlated", "durable", "isolated_rss"}
    missing_suites = sorted(req_suites - suites)
    if missing_suites:
        raise RuntimeError(f"{rq1_path} missing required sub-suites: {missing_suites}")
    rss_engines: List[str] = []
    rss_nw: set[Tuple[int, int]] = set()
    for idx, r in enumerate(rows):
        if str(r["parity_ok"]).strip().lower() != "true":
            raise RuntimeError(f"{rq1_path} row {idx} has parity_ok={r['parity_ok']!r} != 'true'")
        n_val = _parse_pos_int(r["n"], "n", rq1_path)
        _parse_pos_float(r["median_ms"], "median_ms", rq1_path)
        _parse_pos_float(r["events_per_sec"], "events_per_sec", rq1_path)
        if str(r["suite"]).strip() == "isolated_rss":
            w_val = _parse_pos_int(r["window"], "window", rq1_path)
            _parse_pos_float(r["peak_rss_mib"], "peak_rss_mib", rq1_path)
            rss_engines.append(str(r["engine"]).strip())
            rss_nw.add((n_val, w_val))
    if len(rss_engines) != len(set(rss_engines)):
        raise RuntimeError(f"{rq1_path} contains duplicate `isolated_rss` engine rows: {rss_engines}")
    req_rss_engines = set(RSS_ENGINE_MAP.values())
    if set(rss_engines) != req_rss_engines:
        raise RuntimeError(
            f"{rq1_path} `isolated_rss` engines mismatch: got={sorted(rss_engines)}, expected={sorted(req_rss_engines)}"
        )
    if len(rss_nw) != 1:
        raise RuntimeError(f"{rq1_path} `isolated_rss` must use a single (n, window), got {sorted(rss_nw)}")


def validate_rq2_outputs(out_dir: Path) -> None:
    scale_path = out_dir / "rq2_window_scaling.csv"
    scale_rows, _ = _read_nonempty_csv_checked(
        scale_path,
        {"workload", "engine", "window_size", "events", "amortized_us", "throughput_ev_s"},
    )
    for r in scale_rows:
        _parse_pos_int(r["window_size"], "window_size", scale_path)
        _parse_pos_int(r["events"], "events", scale_path)
        _parse_pos_float(r["amortized_us"], "amortized_us", scale_path)
        _parse_pos_float(r["throughput_ev_s"], "throughput_ev_s", scale_path)

    tail_path = out_dir / "rq2_tail_trace.csv"
    tail_rows, _ = _read_nonempty_csv_checked(
        tail_path,
        {"workload", "engine", "window_size", "event_idx", "latency_us", "verdict"},
    )
    for r in tail_rows:
        _parse_pos_int(r["window_size"], "window_size", tail_path)
        _parse_nonneg_float(r["latency_us"], "latency_us", tail_path)


def validate_rq3_outputs(out_dir: Path, cuda_mode: str) -> List[str]:
    tp_path = out_dir / "rq3_throughput.csv"
    tp_rows, _ = _read_nonempty_csv_checked(
        tp_path,
        {
            "benchmark",
            "backend",
            "tenants",
            "observed_tenants",
            "total_events",
            "elapsed_ms",
            "throughput_m_ev_s",
            "verdict_parity",
        },
    )
    cuda_backends: set[str] = set()
    has_ms = False
    for idx, r in enumerate(tp_rows):
        if str(r["verdict_parity"]).strip() != "ok":
            raise RuntimeError(f"{tp_path} row {idx} has verdict_parity={r['verdict_parity']!r} != 'ok'")
        ten = _parse_pos_int(r["tenants"], "tenants", tp_path)
        obs = _parse_pos_int(r["observed_tenants"], "observed_tenants", tp_path)
        if obs != ten:
            raise RuntimeError(f"{tp_path} row {idx} observed_tenants={obs} != tenants={ten}")
        _parse_pos_int(r["total_events"], "total_events", tp_path)
        _parse_pos_float(r["elapsed_ms"], "elapsed_ms", tp_path)
        _parse_pos_float(r["throughput_m_ev_s"], "throughput_m_ev_s", tp_path)
        b = str(r["backend"]).strip()
        if b.startswith("cuda-"):
            cuda_backends.add(b)
        if str(r["benchmark"]).strip() == "multitenant_since":
            has_ms = True
    if not has_ms:
        raise RuntimeError(f"{tp_path} missing `multitenant_since` rows")
    if "cuda-hw" in cuda_backends and "cuda-sim" in cuda_backends:
        raise RuntimeError(f"{tp_path} mixes cuda-hw and cuda-sim rows: {sorted(cuda_backends)}")
    if cuda_mode == "hw":
        if "cuda-hw" not in cuda_backends or "cuda-sim" in cuda_backends:
            raise RuntimeError(
                f"Refusing --cuda-mode hw against {tp_path} with CUDA backends={sorted(cuda_backends)}"
            )
        for idx, r in enumerate(tp_rows):
            if str(r["backend"]).strip() == "cuda-hw":
                ems = _parse_pos_float(r["elapsed_ms"], "elapsed_ms", tp_path)
                kms = _parse_pos_float(r.get("kernel_ms"), "kernel_ms", tp_path)
                h2d = _parse_nonneg_float(r.get("h2d_ms"), "h2d_ms", tp_path)
                d2h = _parse_nonneg_float(r.get("d2h_ms"), "d2h_ms", tp_path)
                _parse_pos_float(r.get("kernel_throughput_m_ev_s"), "kernel_throughput_m_ev_s", tp_path)
                if h2d + kms + d2h > ems + 0.002:
                    raise RuntimeError(f"{tp_path} row {idx} cuda-hw h2d+kernel+d2h exceeds elapsed_ms + 0.002")
                if "gpu_device" in r and not _is_real_gpu_device(r.get("gpu_device")):
                    raise RuntimeError(f"{tp_path} row {idx} invalid cuda-hw gpu_device={r.get('gpu_device')!r}")
    elif cuda_mode == "sim":
        if "cuda-hw" in cuda_backends or "cuda-sim" not in cuda_backends:
            raise RuntimeError(
                f"Refusing --cuda-mode sim against {tp_path} with CUDA backends={sorted(cuda_backends)}"
            )

    mem_path = out_dir / "rq3_memory.csv"
    mem_rows, _ = _read_nonempty_csv_checked(
        mem_path,
        {"engine", "tenants", "observed_tenants", "verdict_parity", "status"},
    )
    mem_col = next(
        (c for c in ("process_peak_hwm_mib", "process_peak_hwm_mb", "peak_rss_mib", "peak_rss_mb") if c in mem_rows[0]),
        None,
    )
    if mem_col is None:
        raise RuntimeError(f"{mem_path} missing `process_peak_hwm_mib` (or fallback memory) column")
    active_ok = 0
    for idx, r in enumerate(mem_rows):
        if str(r["status"]).strip() == "skipped_above_cap":
            continue
        if str(r["verdict_parity"]).strip() != "ok":
            raise RuntimeError(f"{mem_path} row {idx} active row verdict_parity != 'ok'")
        ten = _parse_pos_int(r["tenants"], "tenants", mem_path)
        obs = _parse_pos_int(r["observed_tenants"], "observed_tenants", mem_path)
        if obs != ten:
            raise RuntimeError(f"{mem_path} row {idx} observed_tenants={obs} != tenants={ten}")
        _parse_pos_float(r[mem_col], mem_col, mem_path)
        active_ok += 1
    if active_ok == 0:
        raise RuntimeError(f"{mem_path} has zero active validated rows")
    return sorted(cuda_backends)


def validate_rq4_outputs(out_dir: Path) -> None:
    bw_path = out_dir / "rq4_bitwidth_ablation.csv"
    bw_rows, _ = _read_nonempty_csv_checked(
        bw_path,
        {"variant", "workload", "events", "elapsed_ms", "ns_per_event", "rel_overhead_vs_i64", "silent_misjudgments"},
    )
    for r in bw_rows:
        _parse_pos_int(r["events"], "events", bw_path)
        _parse_pos_float(r["elapsed_ms"], "elapsed_ms", bw_path)
        _parse_pos_float(r["ns_per_event"], "ns_per_event", bw_path)

    st_path = out_dir / "rq4_structure_ablation.csv"
    st_rows, _ = _read_nonempty_csv_checked(
        st_path,
        {"variant", "window_size", "events", "p50_us", "p99_us", "p999_us", "max_us", "throughput_ev_s"},
    )
    for r in st_rows:
        _parse_pos_int(r["window_size"], "window_size", st_path)
        _parse_pos_int(r["events"], "events", st_path)
        _parse_pos_float(r["throughput_ev_s"], "throughput_ev_s", st_path)

    rss_path = out_dir / "rq4_rss_curve.csv"
    rss_rows, _ = _read_nonempty_csv_checked(rss_path, {"variant", "event_idx"})
    rss_col = "vm_rss_mib" if "vm_rss_mib" in rss_rows[0] else ("vm_rss_mb" if "vm_rss_mb" in rss_rows[0] else None)
    if rss_col is None:
        raise RuntimeError(f"{rss_path} missing `vm_rss_mib` (or `vm_rss_mb`) column")
    for r in rss_rows:
        _parse_pos_float(r[rss_col], rss_col, rss_path)


def run_rq1(
    repo_root: Path,
    out_dir: Path,
    env: Dict[str, str],
    skip_existing: bool,
    cmd_log: List[str],
) -> Dict[str, Any]:
    dw_dir = repo_root / "benchmarks" / "results" / "dogwood_compare"
    present_dw = [name for name in REQUIRED_DOGWOOD_COMPARE_FILES if (dw_dir / name).exists()]
    missing_dw = [name for name in REQUIRED_DOGWOOD_COMPARE_FILES if not (dw_dir / name).exists()]
    if present_dw and missing_dw:
        raise RuntimeError(
            f"Incomplete cached dogwood_compare directory `{dw_dir}`: missing required files {missing_dw}"
        )

    reused_dogwood_compare = len(missing_dw) == 0
    if not reused_dogwood_compare:
        dw_cmd = [sys.executable, "-sB", str(repo_root / "benchmarks" / "run_dogwood_compare.py")]
        cmd_log.append(" ".join(dw_cmd))
        run_cmd(dw_cmd, cwd=repo_root, env=env)
        missing_after = [name for name in REQUIRED_DOGWOOD_COMPARE_FILES if not (dw_dir / name).exists()]
        if missing_after:
            raise RuntimeError(f"run_dogwood_compare.py failed to produce required files: {missing_after}")

    for name in REQUIRED_DOGWOOD_COMPARE_FILES:
        p = dw_dir / name
        if not p.is_file() or p.stat().st_size == 0:
            raise RuntimeError(f"RQ1 required file missing or 0-byte empty: {p}")

    streaming_csv = dw_dir / "dogwood_streaming.csv"
    corr_csv = dw_dir / "dogwood_correlated.csv"
    dur_csv = dw_dir / "dogwood_durable.csv"
    rss_csv = dw_dir / "dogwood_rss.csv"
    parity_csv = dw_dir / "dogwood_parity.csv"
    dw_json_path = dw_dir / "dogwood_compare.json"

    dw_identities: List[Tuple[str, Tuple[str, str, int]]] = []
    dw_inline_provs: List[Dict[str, Any]] = []
    rows: List[Dict[str, Any]] = []

    stream_rows, stream_prov = _read_nonempty_csv_checked(
        streaming_csv,
        {"workload", "k_partitions", "n", "engine", "layer", "median_ms", "events_per_sec", "p50_us", "p99_us", "max_us", "parity_ok"},
    )
    dw_identities.append(("dogwood_streaming.csv", _validate_dw_provenance("dogwood_streaming.csv", stream_prov)))
    dw_inline_provs.append(stream_prov)  # type: ignore[arg-type]
    for r in stream_rows:
        if str(r["parity_ok"]).strip().lower() != "true":
            raise RuntimeError(f"{streaming_csv} failed parity_ok={r['parity_ok']!r}")
        n = _parse_pos_int(r["n"], "n", streaming_csv)
        med_ms = _parse_pos_float(r["median_ms"], "median_ms", streaming_csv)
        rows.append({
            "suite": "streaming",
            "workload": r["workload"],
            "k_partitions": _parse_pos_int(r["k_partitions"], "k_partitions", streaming_csv),
            "n": n,
            "window": "",
            "engine": r["engine"],
            "layer": r["layer"],
            "median_ms": med_ms,
            "amortized_us": round((med_ms * 1000.0) / max(n, 1), 6),
            "events_per_sec": _parse_pos_float(r["events_per_sec"], "events_per_sec", streaming_csv),
            "p50_us": _parse_nonneg_float(r["p50_us"], "p50_us", streaming_csv),
            "p99_us": _parse_nonneg_float(r["p99_us"], "p99_us", streaming_csv),
            "max_us": _parse_nonneg_float(r["max_us"], "max_us", streaming_csv),
            "peak_rss_mib": "",
            "parity_ok": r["parity_ok"],
        })

    corr_rows, corr_prov = _read_nonempty_csv_checked(
        corr_csv,
        {"workload", "k_keys", "n", "engine", "median_ms", "events_per_sec", "p99_us", "parity_ok"},
    )
    dw_identities.append(("dogwood_correlated.csv", _validate_dw_provenance("dogwood_correlated.csv", corr_prov)))
    dw_inline_provs.append(corr_prov)  # type: ignore[arg-type]
    for r in corr_rows:
        if str(r["parity_ok"]).strip().lower() != "true":
            raise RuntimeError(f"{corr_csv} failed parity_ok={r['parity_ok']!r}")
        n = _parse_pos_int(r["n"], "n", corr_csv)
        med_ms = _parse_pos_float(r["median_ms"], "median_ms", corr_csv)
        rows.append({
            "suite": "correlated",
            "workload": r["workload"],
            "k_partitions": _parse_pos_int(r["k_keys"], "k_keys", corr_csv),
            "n": n,
            "window": "",
            "engine": r["engine"],
            "layer": "correlated",
            "median_ms": med_ms,
            "amortized_us": round((med_ms * 1000.0) / max(n, 1), 6),
            "events_per_sec": _parse_pos_float(r["events_per_sec"], "events_per_sec", corr_csv),
            "p50_us": "",
            "p99_us": _parse_nonneg_float(r["p99_us"], "p99_us", corr_csv),
            "max_us": "",
            "peak_rss_mib": "",
            "parity_ok": r["parity_ok"],
        })

    dur_rows, dur_prov = _read_nonempty_csv_checked(
        dur_csv,
        {"workload", "n", "engine", "durability_mode", "median_ms", "events_per_sec", "p50_us", "p99_us", "max_us", "parity_ok"},
    )
    dw_identities.append(("dogwood_durable.csv", _validate_dw_provenance("dogwood_durable.csv", dur_prov)))
    dw_inline_provs.append(dur_prov)  # type: ignore[arg-type]
    for r in dur_rows:
        if str(r["parity_ok"]).strip().lower() != "true":
            raise RuntimeError(f"{dur_csv} failed parity_ok={r['parity_ok']!r}")
        n = _parse_pos_int(r["n"], "n", dur_csv)
        med_ms = _parse_pos_float(r["median_ms"], "median_ms", dur_csv)
        rows.append({
            "suite": "durable",
            "workload": r["workload"],
            "k_partitions": 1,
            "n": n,
            "window": "",
            "engine": r["engine"],
            "layer": r["durability_mode"],
            "median_ms": med_ms,
            "amortized_us": round((med_ms * 1000.0) / max(n, 1), 6),
            "events_per_sec": _parse_pos_float(r["events_per_sec"], "events_per_sec", dur_csv),
            "p50_us": _parse_nonneg_float(r["p50_us"], "p50_us", dur_csv),
            "p99_us": _parse_nonneg_float(r["p99_us"], "p99_us", dur_csv),
            "max_us": _parse_nonneg_float(r["max_us"], "max_us", dur_csv),
            "peak_rss_mib": "",
            "parity_ok": r["parity_ok"],
        })

    rss_rows_raw, rss_prov = _read_nonempty_csv_checked(
        rss_csv,
        {"engine", "n", "window", "elapsed_ms", "vm_hwm_kib", "parity_ok"},
    )
    dw_identities.append(("dogwood_rss.csv", _validate_dw_provenance("dogwood_rss.csv", rss_prov)))
    dw_inline_provs.append(rss_prov)  # type: ignore[arg-type]
    for r in rss_rows_raw:
        if str(r["parity_ok"]).strip().lower() != "true":
            raise RuntimeError(f"{rss_csv} failed parity_ok={r['parity_ok']!r}")
        raw_eng = r.get("engine", "").strip()
        if raw_eng not in RSS_ENGINE_MAP:
            raise ValueError(f"unexpected engine `{raw_eng}` in {rss_csv}")
        n = _parse_pos_int(r["n"], "n", rss_csv)
        win = _parse_pos_int(r["window"], "window", rss_csv)
        el_ms = _parse_pos_float(r["elapsed_ms"], "elapsed_ms", rss_csv)
        vm_hwm_kib = _parse_pos_float(r["vm_hwm_kib"], "vm_hwm_kib", rss_csv)
        rows.append({
            "suite": "isolated_rss",
            "workload": f"isolated_rss_w{win}",
            "k_partitions": 1,
            "n": n,
            "window": win,
            "engine": RSS_ENGINE_MAP[raw_eng],
            "layer": "isolated_rss",
            "median_ms": el_ms,
            "amortized_us": round((el_ms * 1000.0) / max(n, 1), 6),
            "events_per_sec": round((n * 1000.0) / el_ms, 3),
            "p50_us": "",
            "p99_us": "",
            "max_us": "",
            "peak_rss_mib": round(vm_hwm_kib / 1024.0, 3),
            "parity_ok": r["parity_ok"],
        })

    parity_rows_raw, parity_prov = _read_nonempty_csv_checked(
        parity_csv,
        {"id", "steps_checked", "in_memory_vs_local_matched", "in_memory_vs_crv_matched", "all_matched"},
    )
    dw_identities.append(("dogwood_parity.csv", _validate_dw_provenance("dogwood_parity.csv", parity_prov)))
    for r in parity_rows_raw:
        if str(r["all_matched"]).strip().lower() != "true":
            raise RuntimeError(f"{parity_csv} parity failure on id={r.get('id')!r}: all_matched={r.get('all_matched')!r}")

    try:
        dw_doc = json_loads_unique(dw_json_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise RuntimeError(f"Invalid JSON in {dw_json_path}: {exc}") from exc
    if not isinstance(dw_doc, dict):
        raise RuntimeError(f"{dw_json_path} root is not a JSON object")
    if dw_doc.get("all_passed") is not True:
        raise RuntimeError(f"{dw_json_path} all_passed={dw_doc.get('all_passed')!r} != True")
    dw_json_prov = dw_doc.get("provenance")
    dw_identities.append(("dogwood_compare.json", _validate_dw_provenance("dogwood_compare.json", dw_json_prov)))
    for sec in ("parity_rows", "streaming_rows", "authorizer_rows", "correlated_rows", "durable_rows", "rss_rows"):
        sec_rows = dw_doc.get(sec)
        if not isinstance(sec_rows, list) or not sec_rows:
            raise RuntimeError(f"{dw_json_path} missing or empty `{sec}`")
        flag_key = "all_matched" if sec == "parity_rows" else "parity_ok"
        for idx, entry in enumerate(sec_rows):
            if not isinstance(entry, dict) or entry.get(flag_key) is not True:
                raise RuntimeError(f"{dw_json_path} `{sec}[{idx}]` failed `{flag_key}` check")

    first_src, first_ident = dw_identities[0]
    for src_name, ident in dw_identities[1:]:
        if ident != first_ident:
            raise RuntimeError(
                f"Inconsistent provenance across dogwood_compare artifacts: "
                f"`{first_src}`={first_ident} != `{src_name}`={ident}"
            )

    src_sha, src_cnt = compute_source_tree_sha256(repo_root)
    dw_producer = dict(dw_json_prov)  # type: ignore[arg-type]
    dw_producer.update(dw_inline_provs[0])
    dw_producer.setdefault("source_tree_file_count", first_ident[2])
    header_prov = dict(dw_producer)
    header_prov["reused_dogwood_compare"] = reused_dogwood_compare
    header_prov.setdefault("source_tree_sha256", src_sha)
    header_prov["runner_source_tree_sha256"] = src_sha
    header_prov["runner_source_tree_file_count"] = src_cnt

    out_csv = out_dir / "rq1_dogwood_suite1.csv"
    fieldnames = [
        "suite",
        "workload",
        "k_partitions",
        "n",
        "window",
        "engine",
        "layer",
        "median_ms",
        "amortized_us",
        "events_per_sec",
        "p50_us",
        "p99_us",
        "max_us",
        "peak_rss_mib",
        "parity_ok",
    ]
    with out_csv.open("w", newline="", encoding="utf-8") as f:
        f.write(f"# provenance: {json.dumps(header_prov, separators=(',', ':'))}\n")
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)
    validate_rq1_outputs(out_dir)
    print(f"Wrote {out_csv} ({len(rows)} rows)", flush=True)
    return {
        "reused_dogwood_compare": reused_dogwood_compare,
        "dogwood_compare_provenance": dw_producer or None,
        "source_tree_sha256": src_sha,
        "source_tree_file_count": src_cnt,
    }


def run_rq2(
    smt_bin: Path,
    repo_root: Path,
    out_dir: Path,
    profile: str,
    env: Dict[str, str],
    cmd_log: List[str],
) -> None:
    p = RQ2_PRESETS[profile]
    cmd = [
        str(smt_bin),
        "bench-rq2",
        "--windows", p["windows"],
        "--events", p["events"],
        "--tail-events", p["tail_events"],
        "--timeout-ms", p["timeout_ms"],
        "--rebuild-factor", p["rebuild_factor"],
        "--out-dir", str(out_dir),
    ]
    cmd_log.append(" ".join(cmd))
    run_cmd(cmd, cwd=repo_root / "crv-rust", env=env)


def run_rq3(
    smt_bin: Path,
    repo_root: Path,
    out_dir: Path,
    profile: str,
    cuda_mode: str,
    env: Dict[str, str],
    cmd_log: List[str],
) -> None:
    p = RQ3_PRESETS[profile]
    cmd = [
        str(smt_bin),
        "bench-rq3",
        "--tenants", p["tenants"],
        "--events-per-tenant", p["events_per_tenant"],
        "--z3-max-tenants", p["z3_max_tenants"],
        "--long-n", p["long_n"],
        "--cuda-mode", cuda_mode,
        "--out-dir", str(out_dir),
    ]
    cmd_log.append(" ".join(cmd))
    run_cmd(cmd, cwd=repo_root / "crv-rust", env=env)


def run_rq4(
    smt_bin: Path,
    repo_root: Path,
    out_dir: Path,
    profile: str,
    env: Dict[str, str],
    cmd_log: List[str],
) -> None:
    p = RQ4_PRESETS[profile]
    cmd = [
        str(smt_bin),
        "bench-rq4",
        "--events", p["events"],
        "--rss-events", p["rss_events"],
        "--rss-checkpoints", p["rss_checkpoints"],
        "--out-dir", str(out_dir),
    ]
    cmd_log.append(" ".join(cmd))
    run_cmd(cmd, cwd=repo_root / "crv-rust", env=env)


def validate_rq5_outputs(out_dir: Path) -> None:
    tp_path = out_dir / "rq5_nra_temporal.csv"
    tp_rows, _ = _read_nonempty_csv_checked(
        tp_path,
        {"workload", "engine", "rqc_mode", "parallel_mode", "window_size", "events", "throughput_ev_s", "parity_mismatch"},
    )
    for idx, r in enumerate(tp_rows):
        if int(str(r["parity_mismatch"]).strip()) != 0:
            raise RuntimeError(f"{tp_path} row {idx} has parity_mismatch={r['parity_mismatch']!r}")

    bf_path = out_dir / "rq5_nra_batch_filter.csv"
    bf_rows, _ = _read_nonempty_csv_checked(
        bf_path,
        {"workload", "backend", "batch_size", "total_ms", "throughput_qps", "parity_mismatch"},
    )
    for idx, r in enumerate(bf_rows):
        if int(str(r["parity_mismatch"]).strip()) != 0:
            raise RuntimeError(f"{bf_path} row {idx} has parity_mismatch={r['parity_mismatch']!r}")


def run_rq5(
    smt_bin: Path,
    repo_root: Path,
    out_dir: Path,
    profile: str,
    cuda_mode: str,
    env: Dict[str, str],
    cmd_log: List[str],
) -> None:
    p = RQ5_PRESETS[profile]
    cmd = [
        str(smt_bin),
        "bench-nra",
        "--windows", p["windows"],
        "--events", p["events"],
        "--threads", p["threads"],
        "--batches", p["batches"],
        "--fallback-rates", p["fallback_rates"],
        "--cuda-mode", cuda_mode,
        "--timeout-ms", p["timeout_ms"],
        "--out-dir", str(out_dir),
    ]
    cmd_log.append(" ".join(cmd))
    run_cmd(cmd, cwd=repo_root / "crv-rust", env=env)


def validate_rq6_outputs(out_dir: Path) -> None:
    qe_path = out_dir / "rq6_qe_paradigm_compare.csv"
    qe_rows, _ = _read_nonempty_csv_checked(
        qe_path,
        {"theory", "workload", "rqc_paradigm", "exec_mode", "throughput_ev_s", "parity_mismatch"},
    )
    for idx, r in enumerate(qe_rows):
        if int(str(r["parity_mismatch"]).strip()) != 0:
            raise RuntimeError(f"{qe_path} row {idx} has parity_mismatch={r['parity_mismatch']!r}")


def run_rq6(
    smt_bin: Path,
    repo_root: Path,
    out_dir: Path,
    profile: str,
    cuda_mode: str,
    env: Dict[str, str],
    cmd_log: List[str],
) -> None:
    p = RQ6_PRESETS[profile]
    cmd = [
        str(smt_bin),
        "bench-qe-compare",
        "--threads", p["threads"],
        "--tenants", p["tenants"],
        "--events-per-tenant", p["events_per_tenant"],
        "--windows", p["windows"],
        "--cuda-mode", cuda_mode,
        "--out-dir", str(out_dir),
    ]
    cmd_log.append(" ".join(cmd))
    run_cmd(cmd, cwd=repo_root / "crv-rust", env=env)


_PRODUCER_KEYS = (
    "timestamp_utc",
    "git_commit",
    "git_dirty",
    "source_tree_sha256",
    "source_tree_file_count",
    "cpu_model",
    "cpu_logical_cores",
    "host_ram_kib",
    "host_ram_gib",
    "gpu_device",
    "rustc_version",
    "z3_version",
    "lean_toolchain",
    "python_version",
    "profile",
    "cuda_mode",
    "commands",
)


def _extract_producer_fields(src: Optional[Dict[str, Any]]) -> Optional[Dict[str, Any]]:
    if not isinstance(src, dict):
        return None
    out = {k: src[k] for k in _PRODUCER_KEYS if k in src}
    return out or None


_PRODUCER_CONFLICT_KEYS = ("git_commit", "source_tree_sha256", "gpu_device", "cpu_model")


def _merge_reused_producer(
    fname: str,
    prev_art_prod: Optional[Dict[str, Any]],
    inline_prov: Optional[Dict[str, Any]],
    prev_top_producer: Optional[Dict[str, Any]],
) -> Optional[Dict[str, Any]]:
    if prev_art_prod is not None and inline_prov is not None:
        for k in _PRODUCER_CONFLICT_KEYS:
            if k in prev_art_prod and k in inline_prov:
                v_prev = prev_art_prod[k]
                v_inl = inline_prov[k]
                if v_prev is not None and v_inl is not None and v_prev != v_inl:
                    raise RuntimeError(
                        f"Conflicting provenance key `{k}` between provenance.json and inline CSV provenance "
                        f"for `{fname}`: {v_prev!r} != {v_inl!r}"
                    )
        merged = dict(prev_art_prod)
        merged.update(inline_prov)
        return merged

    if prev_art_prod is not None:
        return dict(prev_art_prod)

    if inline_prov is not None:
        if prev_top_producer is not None:
            for k in ("git_commit", "source_tree_sha256", "cpu_model"):
                if k in prev_top_producer and k in inline_prov and prev_top_producer[k] != inline_prov[k]:
                    raise RuntimeError(
                        f"Conflicting top-level provenance key `{k}` vs inline provenance for `{fname}`: "
                        f"{prev_top_producer[k]!r} != {inline_prov[k]!r}"
                    )
            if "gpu_device" in prev_top_producer and "gpu_device" in inline_prov:
                g_top = _normalize_gpu_identity(str(prev_top_producer["gpu_device"]))
                g_inl = _normalize_gpu_identity(str(inline_prov["gpu_device"]))
                if g_top != g_inl:
                    raise RuntimeError(
                        f"Conflicting top-level `gpu_device` vs inline provenance for `{fname}`: "
                        f"{prev_top_producer['gpu_device']!r} != {inline_prov['gpu_device']!r}"
                    )
            merged = dict(prev_top_producer)
            merged.update(inline_prov)
            return merged
        return dict(inline_prov)

    if prev_top_producer is not None:
        return dict(prev_top_producer)
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description="Unified CAV Section 5 Experiment Runner")
    parser.add_argument("--profile", choices=["pilot", "full"], default="pilot")
    parser.add_argument("--rq", choices=["all", "0", "1", "2", "3", "4", "5", "6"], default="all")
    parser.add_argument("--out-dir", type=Path, default=None)
    parser.add_argument("--cuda-mode", choices=["sim", "hw"], default="sim")
    parser.add_argument("--colab-gpu-dir", type=Path, default=None, help="Optional Colab GPU results directory to overlay in plots")
    parser.add_argument("--plot", action=argparse.BooleanOptionalAction, default=True)
    parser.add_argument("--skip-existing", action="store_true")
    parser.add_argument("--skip-build", action="store_true")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    rust_dir = repo_root / "crv-rust"
    out_dir = args.out_dir if args.out_dir else (repo_root / "benchmarks" / "results" / f"paper_{args.profile}")
    if not out_dir.is_absolute():
        out_dir = repo_root / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    prov_path = out_dir / "provenance.json"
    prev_prov: Optional[Dict[str, Any]] = None
    if prov_path.exists():
        loaded_prev = json_loads_unique(prov_path.read_text(encoding="utf-8"))
        if not isinstance(loaded_prev, dict):
            raise RuntimeError(f"Invalid provenance JSON `{prov_path}`: root is not an object")
        prev_prov = loaded_prev

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    if cargo_bin not in env.get("PATH", ""):
        env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"
    env["PYTHONNOUSERSITE"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    cmd_log: List[str] = []
    need_rust = args.rq in ("all", "0", "2", "3", "4", "5", "6")
    if need_rust and not args.skip_build:
        build_cmd = ["cargo", "build", "--release", "-p", "crv-smt-baseline", "-p", "crv-bench"]
        cmd_log.append(" ".join(build_cmd))
        run_cmd(build_cmd, cwd=rust_dir, env=env)

    target_dir = resolve_cargo_target_dir(rust_dir, env)
    smt_bin = target_dir / "release" / "crv-smt-baseline"

    rq_artifact_map = {
        "0": ["rq0_sanity_gate.json"],
        "1": ["rq1_dogwood_suite1.csv"],
        "2": ["rq2_window_scaling.csv", "rq2_tail_trace.csv"],
        "3": ["rq3_throughput.csv", "rq3_memory.csv"],
        "4": ["rq4_bitwidth_ablation.csv", "rq4_structure_ablation.csv", "rq4_rss_curve.csv"],
        "5": ["rq5_nra_temporal.csv", "rq5_nra_batch_filter.csv"],
        "6": ["rq6_qe_paradigm_compare.csv"],
    }
    rq_status: Dict[str, str] = {}
    rq1_meta: Optional[Dict[str, Any]] = None

    if args.rq in ("all", "0"):
        gate_path = out_dir / "rq0_sanity_gate.json"
        if args.skip_existing and gate_path.exists():
            validate_rq0_gate_file(gate_path)
            rq_status["0"] = "reused_existing"
        else:
            run_rq0(smt_bin, repo_root, out_dir, env, cmd_log)
            validate_rq0_gate_file(gate_path)
            rq_status["0"] = "executed"

    if args.rq in ("all", "1"):
        if args.skip_existing and (out_dir / "rq1_dogwood_suite1.csv").exists():
            validate_rq1_outputs(out_dir)
            rq_status["1"] = "reused_existing"
        else:
            rq1_meta = run_rq1(repo_root, out_dir, env, args.skip_existing, cmd_log)
            validate_rq1_outputs(out_dir)
            rq_status["1"] = "executed"

    if args.rq in ("all", "2"):
        if (
            args.skip_existing
            and (out_dir / "rq2_window_scaling.csv").exists()
            and (out_dir / "rq2_tail_trace.csv").exists()
        ):
            validate_rq2_outputs(out_dir)
            rq_status["2"] = "reused_existing"
        else:
            run_rq2(smt_bin, repo_root, out_dir, args.profile, env, cmd_log)
            validate_rq2_outputs(out_dir)
            rq_status["2"] = "executed"

    if args.rq in ("all", "3"):
        rq3_tp_path = out_dir / "rq3_throughput.csv"
        rq3_mem_path = out_dir / "rq3_memory.csv"
        if args.skip_existing and rq3_tp_path.exists() and rq3_mem_path.exists():
            detected_existing = validate_rq3_outputs(out_dir, args.cuda_mode)
            if args.cuda_mode == "hw":
                _, tp_inline = read_csv_with_provenance(rq3_tp_path)
                prev_arts = prev_prov.get("artifacts", {}) if isinstance(prev_prov, dict) else {}
                prev_tp_art = prev_arts.get("rq3_throughput.csv") if isinstance(prev_arts, dict) else None
                prev_tp_prod = (
                    prev_tp_art.get("producer")
                    if isinstance(prev_tp_art, dict) and isinstance(prev_tp_art.get("producer"), dict)
                    else None
                )
                prev_top = _extract_producer_fields(prev_prov)
                hw_proof_sources = [p for p in (tp_inline, prev_tp_prod, prev_top) if isinstance(p, dict)]
                if not any(_is_real_gpu_device(p.get("gpu_device")) and str(p.get("git_commit", "")).strip() not in ("", "unavailable") for p in hw_proof_sources):
                    raise RuntimeError(
                        f"Refusing --skip-existing --cuda-mode hw against `{rq3_tp_path}`: "
                        f"lacks valid hardware producer provenance proof (backends={detected_existing})"
                    )
            rq_status["3"] = "reused_existing"
        else:
            run_rq3(smt_bin, repo_root, out_dir, args.profile, args.cuda_mode, env, cmd_log)
            validate_rq3_outputs(out_dir, args.cuda_mode)
            rq_status["3"] = "executed"

    if args.rq in ("all", "4"):
        if (
            args.skip_existing
            and (out_dir / "rq4_bitwidth_ablation.csv").exists()
            and (out_dir / "rq4_structure_ablation.csv").exists()
            and (out_dir / "rq4_rss_curve.csv").exists()
        ):
            validate_rq4_outputs(out_dir)
            rq_status["4"] = "reused_existing"
        else:
            run_rq4(smt_bin, repo_root, out_dir, args.profile, env, cmd_log)
            validate_rq4_outputs(out_dir)
            rq_status["4"] = "executed"

    if args.rq in ("all", "5"):
        if (
            args.skip_existing
            and (out_dir / "rq5_nra_temporal.csv").exists()
            and (out_dir / "rq5_nra_batch_filter.csv").exists()
        ):
            validate_rq5_outputs(out_dir)
            rq_status["5"] = "reused_existing"
        else:
            run_rq5(smt_bin, repo_root, out_dir, args.profile, args.cuda_mode, env, cmd_log)
            validate_rq5_outputs(out_dir)
            rq_status["5"] = "executed"

    if args.rq in ("all", "6"):
        if args.skip_existing and (out_dir / "rq6_qe_paradigm_compare.csv").exists():
            validate_rq6_outputs(out_dir)
            rq_status["6"] = "reused_existing"
        else:
            run_rq6(smt_bin, repo_root, out_dir, args.profile, args.cuda_mode, env, cmd_log)
            validate_rq6_outputs(out_dir)
            rq_status["6"] = "executed"

    detected_cuda_backends: List[str] = []
    rq3_tp_path = out_dir / "rq3_throughput.csv"
    if rq3_tp_path.exists():
        tp_rows, _ = read_csv_with_provenance(rq3_tp_path)
        detected_cuda_backends = sorted({
            r.get("backend", "")
            for r in tp_rows
            if r.get("backend", "").startswith("cuda-")
        })
        if "cuda-hw" in detected_cuda_backends and "cuda-sim" in detected_cuda_backends:
            raise RuntimeError(f"{rq3_tp_path} mixes cuda-hw and cuda-sim rows: {detected_cuda_backends}")

    current_env = detect_hardware(repo_root, env, args.cuda_mode)
    current_producer = dict(current_env)
    current_producer["measurement_role"] = "producer"
    current_producer["profile"] = args.profile
    current_producer["cuda_mode"] = "hw" if "cuda-hw" in detected_cuda_backends else ("sim" if detected_cuda_backends else args.cuda_mode)
    current_producer["commands"] = list(cmd_log)

    prev_artifacts = prev_prov.get("artifacts", {}) if isinstance(prev_prov, dict) and isinstance(prev_prov.get("artifacts"), dict) else {}
    prev_top_producer = _extract_producer_fields(prev_prov)

    artifacts: Dict[str, Any] = {}
    first_reused_inline: Optional[Dict[str, Any]] = None
    for rq_id, fnames in rq_artifact_map.items():
        st_label = rq_status.get(rq_id, "not_requested")
        for fname in fnames:
            fpath = out_dir / fname
            if fpath.exists():
                st = fpath.stat()
                inline_prov: Optional[Dict[str, Any]] = None
                if fname.endswith(".csv"):
                    inline_prov, _ = extract_csv_provenance_body(fpath)
                art_status = st_label if st_label != "not_requested" else "preexisting_unrequested"
                art_entry: Dict[str, Any] = {
                    "rq": rq_id,
                    "status": art_status,
                    "mtime_utc": dt.datetime.fromtimestamp(st.st_mtime, tz=dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                    "bytes": st.st_size,
                }
                if inline_prov is not None:
                    art_entry["inline_provenance"] = inline_prov
                if art_status == "executed":
                    if fname == "rq1_dogwood_suite1.csv" and rq1_meta is not None:
                        art_entry["producer"] = rq1_meta["dogwood_compare_provenance"] or dict(current_producer)
                        art_entry["reused_dogwood_compare"] = rq1_meta["reused_dogwood_compare"]
                        art_entry["source_tree_sha256"] = rq1_meta["source_tree_sha256"]
                        art_entry["source_tree_file_count"] = rq1_meta["source_tree_file_count"]
                    else:
                        if inline_prov is not None:
                            merged_exec = dict(current_producer)
                            merged_exec.update(inline_prov)
                            art_entry["producer"] = merged_exec
                        else:
                            art_entry["producer"] = dict(current_producer)
                else:
                    prev_art_entry = prev_artifacts.get(fname)
                    prev_art_prod = (
                        dict(prev_art_entry["producer"])
                        if isinstance(prev_art_entry, dict) and isinstance(prev_art_entry.get("producer"), dict)
                        else None
                    )
                    preserved_prod = _merge_reused_producer(fname, prev_art_prod, inline_prov, prev_top_producer)
                    if preserved_prod is None:
                        art_entry["producer"] = {
                            "producer_status": "unavailable",
                            "gpu_device": "unavailable (missing producer provenance)",
                            "cpu_model": "unavailable",
                            "commands": [],
                        }
                    else:
                        art_entry["producer"] = preserved_prod
                    if first_reused_inline is None and inline_prov is not None:
                        first_reused_inline = dict(inline_prov)
                artifacts[fname] = art_entry
            else:
                artifacts[fname] = {"rq": rq_id, "status": "missing"}

    executed_rqs = sorted([k for k, v in rq_status.items() if v == "executed"])
    reused_rqs = sorted([k for k, v in rq_status.items() if v == "reused_existing"])

    reuse_record = {
        "measurement_role": "reuse_audit_only",
        "timestamp_utc": current_env["timestamp_utc"],
        "git_commit": current_env["git_commit"],
        "git_dirty": current_env["git_dirty"],
        "source_tree_sha256": current_env["source_tree_sha256"],
        "source_tree_file_count": current_env["source_tree_file_count"],
        "cpu_model": current_env["cpu_model"],
        "gpu_device": current_env["gpu_device"],
        "rq": args.rq,
        "requested_cuda_mode": args.cuda_mode,
        "reused_rqs": reused_rqs,
        "commands": cmd_log,
    }
    prev_reuse_checks = (
        list(prev_prov.get("reuse_checks", []))
        if isinstance(prev_prov, dict) and isinstance(prev_prov.get("reuse_checks"), list)
        else []
    )

    if not executed_rqs:
        if prev_prov is not None or first_reused_inline is not None:
            if prev_prov is not None:
                prov = dict(prev_prov)
            else:
                prov = dict(first_reused_inline)  # type: ignore[arg-type]
                prov.setdefault("commands", [])
            prov.setdefault("profile", args.profile)
            prov.setdefault("gpu_device", "unavailable (missing producer provenance)")
            prov.setdefault("cpu_model", "unavailable")
        else:
            prov = {
                "producer_status": "unavailable",
                "git_commit": "unavailable",
                "git_dirty": None,
                "source_tree_sha256": "unavailable",
                "source_tree_file_count": 0,
                "cpu_model": "unavailable",
                "gpu_device": "unavailable (missing producer provenance)",
                "commands": [],
                "profile": args.profile,
            }
        prov["measurement_role"] = "reuse_audit_only"
        prov["rq"] = args.rq
        prov["requested_cuda_mode"] = args.cuda_mode
        prov["cuda_mode"] = "hw" if "cuda-hw" in detected_cuda_backends else ("sim" if detected_cuda_backends else prov.get("cuda_mode", args.cuda_mode))
        prov["detected_cuda_backends"] = detected_cuda_backends
        prov["skip_existing"] = args.skip_existing
        prov["executed_rqs"] = []
        prov["reused_rqs"] = reused_rqs
        prov["artifacts"] = artifacts
        prov["reuse_host"] = current_env
        prov["last_reused_by"] = reuse_record
        prov["reuse_checks"] = prev_reuse_checks + [reuse_record]
    else:
        prov = dict(current_env)
        prov["measurement_role"] = "producer"
        prov["profile"] = args.profile
        prov["rq"] = args.rq
        prov["requested_cuda_mode"] = args.cuda_mode
        prov["cuda_mode"] = "hw" if "cuda-hw" in detected_cuda_backends else ("sim" if detected_cuda_backends else args.cuda_mode)
        prov["detected_cuda_backends"] = detected_cuda_backends
        prov["skip_existing"] = args.skip_existing
        prov["executed_rqs"] = executed_rqs
        prov["reused_rqs"] = reused_rqs
        prov["artifacts"] = artifacts
        prov["commands"] = cmd_log
        if rq1_meta is not None and rq1_meta.get("dogwood_compare_provenance"):
            prov["dogwood_compare_provenance"] = rq1_meta["dogwood_compare_provenance"]
        if prev_reuse_checks:
            prov["reuse_checks"] = prev_reuse_checks
        if reused_rqs:
            prov["reuse_host"] = current_env
            prov["last_reused_by"] = reuse_record

    prov_path.write_text(json.dumps(prov, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {prov_path}", flush=True)

    if args.plot:
        required_plot_rqs = ["1", "2", "3", "4", "5", "6"] if args.rq == "all" else ([args.rq] if args.rq in ("1", "2", "3", "4", "5", "6") else [])
        plot_cmd = [
            sys.executable,
            "-sB",
            str(repo_root / "benchmarks" / "plot_paper_figures.py"),
            "--results-dir",
            str(out_dir),
        ]
        if args.colab_gpu_dir is not None:
            plot_cmd.extend(["--colab-gpu-dir", str(args.colab_gpu_dir)])
        if required_plot_rqs:
            plot_cmd.extend(["--require-rqs", ",".join(required_plot_rqs)])
        run_cmd(plot_cmd, cwd=repo_root, env=env)
        expected_plot_outputs = {
            "1": ["fig1_rq1_dogwood.pdf", "fig1_rq1_dogwood.png", "table1_rq1.md"],
            "2": ["fig2_rq2_window_and_tails.pdf", "fig2_rq2_window_and_tails.png"],
            "3": ["fig3_rq3_multitenant_throughput_mem.pdf", "fig3_rq3_multitenant_throughput_mem.png"],
            "4": ["fig4_rq4_ablation_rss.pdf", "fig4_rq4_ablation_rss.png", "table2_rq4.md"],
            "5": ["fig5_rq5_nra.pdf", "fig5_rq5_nra.png", "table3_nra.md"],
            "6": ["fig6_rq6_qe_paradigm_compare.pdf", "fig6_rq6_qe_paradigm_compare.png", "table4_qe_compare.md"],
        }
        for rq_id in required_plot_rqs:
            for out_name in expected_plot_outputs[rq_id]:
                op = out_dir / out_name
                if not op.is_file() or op.stat().st_size == 0:
                    raise RuntimeError(f"Expected plot/table artifact missing or empty for RQ{rq_id}: {op}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
