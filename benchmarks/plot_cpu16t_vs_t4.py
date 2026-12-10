#!/usr/bin/env -S python3 -sB
"""Merge and plot Ryzen 9 5950X (1T & 16T) vs Colab NVIDIA Tesla T4 GPU benchmarks.

Every GPU row in Section 1 (Partitioned CSR Since) and Section 2 (Suite II Helly)
comes strictly from a single homogeneous benchmark run CSV with explicit provenance
and parity/fallback validation (never cross-mixing two separate runs or external
event CSVs).
"""

import argparse
import io
import os
from pathlib import Path
import re
import sys
from typing import Any, Dict, List, Mapping, Optional, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

_BENCH_DIR = str(Path(__file__).resolve().parent)
if _BENCH_DIR not in sys.path:
    sys.path.insert(0, _BENCH_DIR)
from cargo_paths import extract_csv_provenance_body


EXPECTED_CSR_KEYS = {
    (50_000, 1),
    (50_000, 16),
    (50_000, 256),
    (50_000, 1024),
}

EXPECTED_CSR_ALGORITHMS = (
    "cpu_rayon16_bsearch",
    "cpu_rayon16_merge",
    "cuda_hw_bsearch",
    "cuda_hw_merge",
)

EXPECTED_SUITE2_KEYS = {
    ("Q-FX", 10_000, 16, 16),
    ("Q-FX", 10_000, 256, 16),
    ("Q-FX", 100_000, 256, 32),
    ("Q-FX", 100_000, 1_000, 32),
    ("Q-FX", 500_000, 1_000, 64),
    ("Q-FX", 1_000_000, 4_096, 64),
    ("Q-FX", 1_000_000, 10_000, 64),
    ("Q-CALIB", 10_000, 16, 16),
    ("Q-CALIB", 10_000, 256, 16),
    ("Q-CALIB", 100_000, 256, 32),
    ("Q-CALIB", 100_000, 1_000, 32),
    ("Q-CALIB", 500_000, 1_000, 64),
    ("Q-CALIB", 1_000_000, 4_096, 64),
    ("Q-CALIB", 1_000_000, 10_000, 64),
}

PANEL_D_SEGMENTS = [
    ("Rust Host Marshal", "#9467bd"),
    ("Rust Unpack/Dispatch", "#8c564b"),
    ("C Host SegTree + CUDA Alloc/Sync", "#ff7f0e"),
    ("PCIe H2D", "#1f77b4"),
    ("CUDA Kernel", "#d62728"),
    ("PCIe D2H", "#2ca02c"),
]


def _format_rel_path(path: Path, repo_root: Optional[Path], out_dir: Path) -> str:
    resolved = path.resolve()
    if repo_root is not None:
        try:
            return resolved.relative_to(repo_root.resolve()).as_posix()
        except ValueError:
            pass
    try:
        return Path(os.path.relpath(resolved, out_dir.resolve())).as_posix()
    except ValueError:
        return resolved.name


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9,
        "axes.titlesize": 10,
        "axes.labelsize": 9,
        "xtick.labelsize": 7.5,
        "ytick.labelsize": 8,
        "legend.fontsize": 6.8,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def fmt_nk(n: int, k: int, w: int | None = None) -> str:
    def short(v: int) -> str:
        if v >= 1_000_000 and v % 1_000_000 == 0:
            return f"{v // 1_000_000}M"
        if v >= 1_000 and v % 1_000 == 0:
            return f"{v // 1_000}k"
        return str(v)

    if w is None:
        return f"({short(n)},{short(k)})"
    return f"({short(n)},{short(k)},{w})"


def _read_csv_and_provenance(path: Path) -> Tuple[pd.DataFrame, Dict[str, Any]]:
    prov, body = extract_csv_provenance_body(path)
    if not body.strip():
        return pd.DataFrame(), (prov or {})
    df = pd.read_csv(io.StringIO(body, newline=""))
    return df, (prov or {})


def _resolve_colab_csr_path(colab_dir: Path) -> Path:
    candidates = [
        colab_dir / "claim3_pilot" / "claim3_partitioned_csr.csv",
        colab_dir / "claim3_partitioned_csr.csv",
    ]
    for p in candidates:
        if p.exists():
            return p
    raise FileNotFoundError(f"Missing claim3_partitioned_csr.csv under {colab_dir}")


def _resolve_colab_suite2_path(colab_dir: Path) -> Path:
    candidates = [
        colab_dir / "suite2_gpu" / "suite2_gpu_vs_cpu.csv",
        colab_dir / "suite2_gpu_vs_cpu.csv",
    ]
    for p in candidates:
        if p.exists():
            return p
    raise FileNotFoundError(f"Missing suite2_gpu_vs_cpu.csv under {colab_dir}")


def _require_bool_true(series: pd.Series, name: str, path: Path) -> None:
    norm = series.astype(str).str.strip().str.lower()
    if not norm.isin(["true", "1"]).all():
        raise ValueError(f"{path} contains failed `{name}` rows")


def _require_bool_false(series: pd.Series, name: str, path: Path) -> None:
    norm = series.astype(str).str.strip().str.lower()
    if not norm.isin(["false", "0"]).all():
        raise ValueError(f"{path} contains `{name} != false` rows")


def _require_zero_int(series: pd.Series, name: str, path: Path) -> None:
    vals = pd.to_numeric(series, errors="coerce")
    if not np.isfinite(vals).all() or (vals != 0).any():
        raise ValueError(f"{path} contains non-zero or non-numeric `{name}`")


def _require_positive_numeric(df: pd.DataFrame, cols: List[str], path: Path) -> None:
    for col in cols:
        if col not in df.columns:
            raise ValueError(f"{path} missing required column `{col}`")
        df[col] = pd.to_numeric(df[col], errors="coerce")
        if not np.isfinite(df[col]).all() or (df[col] <= 0).any():
            raise ValueError(f"{path} contains non-finite or non-positive values in `{col}`")


def _require_nonnegative_numeric(df: pd.DataFrame, cols: List[str], path: Path) -> None:
    for col in cols:
        if col not in df.columns:
            raise ValueError(f"{path} missing required column `{col}`")
        df[col] = pd.to_numeric(df[col], errors="coerce")
        if not np.isfinite(df[col]).all() or (df[col] < 0).any():
            raise ValueError(f"{path} contains non-finite or negative values in `{col}`")


def _is_valid_gpu_device(val: Any) -> bool:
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


def _normalize_gpu_device(val: str) -> str:
    s = val.strip()
    if s.startswith("CudaHardware(") and s.endswith(")"):
        s = s[len("CudaHardware("):-1].strip()
    if "," in s:
        s = s.split(",", 1)[0].strip()
    s = re.sub(r"\s*\(cuda_mode=[^)]*\)\s*$", "", s).strip()
    return s.lower()


def _is_valid_cpu_model(val: Any) -> bool:
    if not isinstance(val, str):
        return False
    low = val.strip().lower()
    return bool(low) and low not in ("unknown", "unavailable", "none", "na")


def _check_meps_series(
    n_series: pd.Series,
    ms_series: pd.Series,
    meps_series: pd.Series,
    label: str,
    path: Path,
    *,
    decimals_ms: int,
    decimals_meps: int = 4,
) -> None:
    n_arr = pd.to_numeric(n_series, errors="coerce").to_numpy(dtype=float)
    ms_arr = pd.to_numeric(ms_series, errors="coerce").to_numpy(dtype=float)
    rep_arr = pd.to_numeric(meps_series, errors="coerce").to_numpy(dtype=float)
    if not (
        np.isfinite(n_arr).all()
        and (n_arr > 0).all()
        and np.isfinite(ms_arr).all()
        and (ms_arr > 0).all()
        and np.isfinite(rep_arr).all()
        and (rep_arr > 0).all()
    ):
        raise ValueError(f"{path} has non-finite or non-positive values in `{label}` throughput validation")
    half_ms = 0.5 * (10.0 ** (-decimals_ms))
    half_meps = 0.5 * (10.0 ** (-decimals_meps)) + 1e-5
    ms_lo = np.maximum(ms_arr - half_ms, 1e-12)
    ms_hi = ms_arr + half_ms
    lo_arr = n_arr / (ms_hi * 1000.0) - half_meps
    hi_arr = n_arr / (ms_lo * 1000.0) + half_meps
    bad = (rep_arr < lo_arr) | (rep_arr > hi_arr)
    if bad.any():
        idx = int(np.flatnonzero(bad)[0])
        raise ValueError(
            f"{path} `{label}` mismatch at row {idx}: reported={rep_arr[idx]:.6f} "
            f"outside rounding interval [{lo_arr[idx]:.6f}, {hi_arr[idx]:.6f}] "
            f"(n={n_arr[idx]:.0f}, ms={ms_arr[idx]:.{decimals_ms}f})"
        )


def _check_unique_keys(df: pd.DataFrame, key_cols: List[str], path: Path) -> None:
    if df.duplicated(subset=key_cols).any():
        raise ValueError(f"{path} contains duplicate keys on {key_cols}")


def _parse_claim3_csr_cpu(path: Path, expected_keys: set[Tuple[int, int]]) -> Tuple[pd.DataFrame, Dict[str, Any]]:
    df, prov = _read_csv_and_provenance(path)
    if df.empty:
        raise ValueError(f"{path} is empty")
    _require_bool_true(df["parity_ok"], "parity_ok", path)
    _require_bool_false(df["fallback_triggered"], "fallback_triggered", path)

    cpu_model = str(prov.get("cpu_model", "")).strip()
    if not _is_valid_cpu_model(cpu_model):
        raise ValueError(f"{path} provenance missing valid `cpu_model`: {prov.get('cpu_model')!r}")

    sub = df[(df["skew"] == "uniform") & (df["backend"].isin(["cpu_rayon16_bsearch", "cpu_rayon16_merge"]))].copy()
    _check_unique_keys(sub, ["n", "k_partitions", "backend"], path)
    _require_positive_numeric(sub, ["n", "k_partitions", "median_ms", "throughput_meps"], path)
    _check_meps_series(
        sub["n"],
        sub["median_ms"],
        sub["throughput_meps"],
        "throughput_meps",
        path,
        decimals_ms=6,
        decimals_meps=4,
    )

    rows_by_key: Dict[Tuple[int, int], Dict[str, Any]] = {}
    for r in sub.itertuples():
        key = (int(r.n), int(r.k_partitions))
        entry = rows_by_key.setdefault(key, {"n": key[0], "k_segments": key[1]})
        calc_meps = float(r.n) / (float(r.median_ms) * 1000.0)
        if str(r.backend) == "cpu_rayon16_bsearch":
            entry["ryzen_16t_bsearch_meps"] = calc_meps
        elif str(r.backend) == "cpu_rayon16_merge":
            entry["ryzen_16t_merge_meps"] = calc_meps

    missing = sorted(expected_keys - set(rows_by_key.keys()))
    if missing:
        raise ValueError(f"{path} missing matched CPU keys {missing}")
    for key in expected_keys:
        entry = rows_by_key[key]
        if "ryzen_16t_bsearch_meps" not in entry or "ryzen_16t_merge_meps" not in entry:
            raise ValueError(f"{path} missing bsearch or merge CPU backend at {key}")
        entry["ryzen_1t_sq_meps"] = np.nan
        entry["ryzen_16t_sq_meps"] = np.nan

    out = pd.DataFrame([rows_by_key[k] for k in sorted(expected_keys)])
    return out, {
        "source_path": path,
        "cpu_model": cpu_model,
        "rayon_threads": [16],
        "timestamp_utc": prov.get("timestamp_utc", "unknown"),
        "git_commit": prov.get("git_commit", "unknown"),
        "source_tree_sha256": prov.get("source_tree_sha256"),
    }


def _parse_local_cpu_csr(path: Path) -> Tuple[pd.DataFrame, Dict[str, Any]]:
    df, prov = _read_csv_and_provenance(path)
    if df.empty:
        raise ValueError(f"{path} is empty")
    _check_unique_keys(df, ["n", "k_segments"], path)
    _require_zero_int(df["mismatches"], "mismatches", path)
    _require_positive_numeric(
        df,
        ["n", "k_segments", "cpu_1t_sq_ms", "cpu_rayon_sq_ms", "cpu_rayon_merge_ms",
         "cpu_1t_sq_meps", "cpu_rayon_sq_meps", "cpu_rayon_merge_meps"],
        path,
    )
    _check_meps_series(df["n"], df["cpu_1t_sq_ms"], df["cpu_1t_sq_meps"], "cpu_1t_sq_meps", path, decimals_ms=4, decimals_meps=4)
    _check_meps_series(df["n"], df["cpu_rayon_sq_ms"], df["cpu_rayon_sq_meps"], "cpu_rayon_sq_meps", path, decimals_ms=4, decimals_meps=4)
    _check_meps_series(df["n"], df["cpu_rayon_merge_ms"], df["cpu_rayon_merge_meps"], "cpu_rayon_merge_meps", path, decimals_ms=4, decimals_meps=4)
    if "cpu_model" not in df.columns or "rayon_threads" not in df.columns:
        raise ValueError(f"{path} missing required `cpu_model` or `rayon_threads` column")
    cpu_models = sorted({str(x).strip() for x in df["cpu_model"]})
    if len(cpu_models) != 1 or not _is_valid_cpu_model(cpu_models[0]):
        raise ValueError(f"{path} invalid `cpu_model` values: {cpu_models}")
    prov_cpu = prov.get("cpu_model")
    if prov_cpu is not None and str(prov_cpu).strip() != cpu_models[0]:
        raise ValueError(f"{path} provenance cpu_model={prov_cpu!r} != CSV cpu_model={cpu_models[0]!r}")
    thr_vals = pd.to_numeric(df["rayon_threads"], errors="coerce")
    if not np.isfinite(thr_vals).all() or (thr_vals <= 0).any() or (thr_vals != thr_vals.round()).any():
        raise ValueError(f"{path} contains invalid `rayon_threads` values")
    threads = sorted({int(x) for x in thr_vals})

    if "cpu_rayon_bsearch_ms" in df.columns:
        bs_ms = pd.to_numeric(df["cpu_rayon_bsearch_ms"], errors="coerce")
        bsearch_meps = np.where(
            bs_ms.notna() & np.isfinite(bs_ms) & (bs_ms > 0),
            df["n"].astype(float) / (bs_ms * 1000.0),
            np.nan,
        )
    else:
        bsearch_meps = np.nan

    out = pd.DataFrame({
        "n": df["n"].astype(int),
        "k_segments": df["k_segments"].astype(int),
        "ryzen_1t_sq_meps": df["cpu_1t_sq_meps"].astype(float),
        "ryzen_16t_sq_meps": df["cpu_rayon_sq_meps"].astype(float),
        "ryzen_16t_merge_meps": df["cpu_rayon_merge_meps"].astype(float),
        "ryzen_16t_bsearch_meps": bsearch_meps,
    })

    return out, {
        "source_path": path,
        "cpu_model": cpu_models[0],
        "rayon_threads": threads,
        "timestamp_utc": prov.get("timestamp_utc", "local_cpu_csr.csv"),
        "git_commit": prov.get("git_commit", "unrecorded"),
        "source_tree_sha256": prov.get("source_tree_sha256"),
    }


def build_merged_csr(
    colab_dir: Path,
    local_dir: Path,
    repo_root: Optional[Path] = None,
    allow_custom_grid: bool = False,
) -> Tuple[pd.DataFrame, Dict[str, Any]]:
    colab_csr_path = _resolve_colab_csr_path(colab_dir)
    colab_raw, colab_prov = _read_csv_and_provenance(colab_csr_path)
    if colab_raw.empty:
        raise ValueError(f"{colab_csr_path} is empty")
    _require_bool_true(colab_raw["parity_ok"], "parity_ok", colab_csr_path)
    _require_bool_false(colab_raw["fallback_triggered"], "fallback_triggered", colab_csr_path)

    colab_cpu = str(colab_prov.get("cpu_model", "")).strip()
    if not _is_valid_cpu_model(colab_cpu):
        raise ValueError(f"{colab_csr_path} provenance missing valid `cpu_model`: {colab_prov.get('cpu_model')!r}")

    uniform_all = colab_raw[colab_raw["skew"] == "uniform"].copy()
    hw_rows = uniform_all[uniform_all["backend"].isin(["cuda_hw_bsearch", "cuda_hw_merge"])].copy()
    if hw_rows.empty:
        raise ValueError(f"{colab_csr_path} contains no uniform cuda_hw_{{bsearch,merge}} rows")
    if not hw_rows["execution_target"].astype(str).str.startswith("CudaHardware(").all():
        raise ValueError(f"{colab_csr_path} contains non-CudaHardware target in cuda_hw_* rows")
    hw_targets = sorted({str(x).strip() for x in hw_rows["execution_target"]})
    if any(not _is_valid_gpu_device(t) for t in hw_targets):
        raise ValueError(f"{colab_csr_path} contains invalid GPU execution_target: {hw_targets}")
    norm_hw_gpus = {_normalize_gpu_device(t) for t in hw_targets}
    if len(norm_hw_gpus) != 1 or not next(iter(norm_hw_gpus)):
        raise ValueError(f"{colab_csr_path} contains mixed or empty GPU targets: {hw_targets}")
    norm_target_gpu = next(iter(norm_hw_gpus))
    raw_prov_gpu = colab_prov.get("gpu_device")
    if not _is_valid_gpu_device(raw_prov_gpu):
        raise ValueError(f"{colab_csr_path} provenance missing valid hardware `gpu_device`: {raw_prov_gpu!r}")
    if _normalize_gpu_device(str(raw_prov_gpu)) != norm_target_gpu:
        raise ValueError(
            f"{colab_csr_path} provenance gpu_device={raw_prov_gpu!r} disagrees with execution_target={hw_targets}"
        )

    _check_unique_keys(hw_rows, ["n", "k_partitions", "backend"], colab_csr_path)
    _require_nonnegative_numeric(hw_rows, ["marshal_median_ms", "h2d_ms", "d2h_ms"], colab_csr_path)
    _require_positive_numeric(
        hw_rows,
        ["n", "k_partitions", "median_ms", "dispatch_median_ms", "kernel_median_ms", "throughput_meps"],
        colab_csr_path,
    )
    _check_meps_series(
        hw_rows["n"],
        hw_rows["median_ms"],
        hw_rows["throughput_meps"],
        "throughput_meps",
        colab_csr_path,
        decimals_ms=6,
        decimals_meps=4,
    )

    gpu_by_key: Dict[Tuple[int, int], Dict[str, Any]] = {}
    for r in hw_rows.itertuples():
        key = (int(r.n), int(r.k_partitions))
        warm_ms = float(r.h2d_ms) + float(r.kernel_median_ms) + float(r.d2h_ms)
        if warm_ms > float(r.dispatch_median_ms) + 5e-4:
            raise ValueError(
                f"{colab_csr_path} h2d+kernel+d2h={warm_ms:.6f} > dispatch_median_ms={float(r.dispatch_median_ms):.6f} + 5e-4 at {key}"
            )
        if float(r.marshal_median_ms) + float(r.dispatch_median_ms) > float(r.median_ms) + 5e-6:
            raise ValueError(
                f"{colab_csr_path} marshal+dispatch={float(r.marshal_median_ms) + float(r.dispatch_median_ms):.6f} > median_ms={float(r.median_ms):.6f} + 5e-6 at {key}"
            )
        calc_total_meps = float(r.n) / (float(r.median_ms) * 1000.0)
        calc_ffi_meps = float(r.n) / (float(r.dispatch_median_ms) * 1000.0)
        calc_warm_meps = float(r.n) / (warm_ms * 1000.0)
        calc_kernel_meps = float(r.n) / (float(r.kernel_median_ms) * 1000.0)

        entry = gpu_by_key.setdefault(key, {"n": key[0], "k_segments": key[1]})
        if str(r.backend) == "cuda_hw_bsearch":
            c_alloc_sync_ms = float(r.dispatch_median_ms) - warm_ms
            unpack_dispatch_ms = float(r.median_ms) - float(r.marshal_median_ms) - float(r.dispatch_median_ms)
            entry.update({
                "t4_total_ms": float(r.median_ms),
                "t4_marshal_ms": float(r.marshal_median_ms),
                "t4_unpack_dispatch_ms": unpack_dispatch_ms,
                "t4_dispatch_ms": float(r.dispatch_median_ms),
                "h2d_ms": float(r.h2d_ms),
                "kernel_ms": float(r.kernel_median_ms),
                "d2h_ms": float(r.d2h_ms),
                "t4_warm_ms": warm_ms,
                "t4_ffi_launch_ms": c_alloc_sync_ms,
                "t4_host_residual_ms": unpack_dispatch_ms,
                "t4_total_e2e_meps": calc_total_meps,
                "t4_ffi_e2e_meps": calc_ffi_meps,
                "t4_warm_e2e_meps": calc_warm_meps,
                "t4_kernel_meps": calc_kernel_meps,
            })
        elif str(r.backend) == "cuda_hw_merge":
            entry.update({
                "t4_merge_total_e2e_meps": calc_total_meps,
                "t4_merge_ffi_e2e_meps": calc_ffi_meps,
                "t4_merge_warm_e2e_meps": calc_warm_meps,
                "t4_merge_kernel_meps": calc_kernel_meps,
            })

    expected_keys = set(gpu_by_key.keys())
    if not allow_custom_grid:
        if expected_keys != EXPECTED_CSR_KEYS:
            missing_grid = sorted(EXPECTED_CSR_KEYS - expected_keys)
            extra_grid = sorted(expected_keys - EXPECTED_CSR_KEYS)
            raise ValueError(
                f"{colab_csr_path} CSR grid mismatch (pass --allow-custom-grid for subsets): "
                f"missing={missing_grid}, extra={extra_grid}"
            )
        # Unconditionally require all 4 expected algorithms in Colab CSR CSV for every (n, k) key.
        for key in sorted(EXPECTED_CSR_KEYS):
            present = set(
                uniform_all[(uniform_all["n"].astype(int) == key[0]) & (uniform_all["k_partitions"].astype(int) == key[1])]["backend"].astype(str)
            )
            missing_algs = [a for a in EXPECTED_CSR_ALGORITHMS if a not in present]
            if missing_algs:
                raise ValueError(
                    f"{colab_csr_path} missing expected CSR algorithms at {key}: {missing_algs}"
                )

    for key, entry in gpu_by_key.items():
        if "t4_kernel_meps" not in entry or "t4_merge_kernel_meps" not in entry:
            raise ValueError(f"{colab_csr_path} missing cuda_hw_bsearch or cuda_hw_merge at {key}")

    gpu_df = pd.DataFrame([gpu_by_key[k] for k in sorted(expected_keys)])

    local_claim3_csr = local_dir / "claim3_partitioned_csr.csv"
    local_cpu_csr = local_dir / "local_cpu_csr.csv"
    if local_claim3_csr.exists():
        cpu_df, local_csr_meta = _parse_claim3_csr_cpu(local_claim3_csr, expected_keys)
    elif local_cpu_csr.exists():
        cpu_all_df, local_csr_meta = _parse_local_cpu_csr(local_cpu_csr)
        cpu_keys = {(int(r.n), int(r.k_segments)) for r in cpu_all_df.itertuples()}
        missing_in_local = sorted(expected_keys - cpu_keys)
        if not missing_in_local:
            cpu_df = cpu_all_df
        elif (
            repo_root is not None
            and local_dir.resolve() == (repo_root / "benchmarks/results/local_ryzen16t").resolve()
            and (repo_root / "benchmarks/results/pilot/claim3_partitioned_csr.csv").exists()
        ):
            cpu_df, local_csr_meta = _parse_claim3_csr_cpu(
                repo_root / "benchmarks/results/pilot/claim3_partitioned_csr.csv",
                expected_keys,
            )
        else:
            raise ValueError(f"{local_cpu_csr} missing matched (n, k_segments) keys: {missing_in_local}")
    else:
        raise FileNotFoundError(f"Missing claim3_partitioned_csr.csv or local_cpu_csr.csv under {local_dir}")

    if not allow_custom_grid and local_csr_meta.get("rayon_threads") != [16]:
        raise ValueError(
            f"Local CSR baseline requires rayon_threads == [16] under default grid, got {local_csr_meta.get('rayon_threads')}"
        )

    merged = gpu_df.merge(cpu_df, on=["n", "k_segments"], how="inner")
    if len(merged) != len(expected_keys):
        raise ValueError(f"CSR merge dropped keys: merged={len(merged)} vs gpu={len(expected_keys)}")
    for req_alg_col in ("ryzen_16t_bsearch_meps", "ryzen_16t_merge_meps", "t4_kernel_meps", "t4_merge_kernel_meps"):
        vals = pd.to_numeric(merged[req_alg_col], errors="coerce")
        if not np.isfinite(vals).all() or (vals <= 0).any():
            raise ValueError(f"Merged CSR missing finite positive paired values in `{req_alg_col}`")

    cpu_best = np.nanmax(
        np.vstack([
            merged["ryzen_16t_sq_meps"].to_numpy(dtype=float),
            merged["ryzen_16t_bsearch_meps"].to_numpy(dtype=float),
            merged["ryzen_16t_merge_meps"].to_numpy(dtype=float),
        ]),
        axis=0,
    )
    merged["ryzen_16t_best_meps"] = cpu_best
    merged["t4_total_vs_ryzen16t"] = (merged["t4_total_e2e_meps"] / cpu_best).round(3)
    merged["t4_ffi_vs_ryzen16t"] = (merged["t4_ffi_e2e_meps"] / cpu_best).round(3)
    merged["t4_warm_vs_ryzen16t"] = (merged["t4_warm_e2e_meps"] / cpu_best).round(3)
    merged["t4_kernel_vs_ryzen16t"] = (merged["t4_kernel_meps"] / cpu_best).round(3)
    merged = merged.sort_values(["n", "k_segments"]).reset_index(drop=True)

    meta = {
        "colab_csr": {
            "source_path": colab_csr_path,
            "cpu_model": colab_cpu,
            "gpu_device": str(raw_prov_gpu).strip(),
            "gpu_device_normalized": norm_target_gpu,
            "timestamp_utc": colab_prov.get("timestamp_utc", "unknown"),
            "git_commit": colab_prov.get("git_commit", "unknown"),
            "source_tree_sha256": colab_prov.get("source_tree_sha256"),
        },
        "local_csr": local_csr_meta,
    }
    return merged, meta


def build_merged_suite2(
    colab_dir: Path,
    local_dir: Path,
    allow_custom_grid: bool = False,
) -> Tuple[pd.DataFrame, Dict[str, Any]]:
    ryzen_path = local_dir / "suite2_gpu_vs_cpu.csv"
    t4_path = _resolve_colab_suite2_path(colab_dir)

    ryzen_s2, ryzen_prov = _read_csv_and_provenance(ryzen_path)
    t4_s2, t4_prov = _read_csv_and_provenance(t4_path)
    if ryzen_s2.empty or t4_s2.empty:
        raise ValueError("Suite II CSV is empty")

    required_s2 = [
        "workload",
        "n",
        "k_segments",
        "window_size",
        "cpu_model",
        "rayon_threads",
        "gpu_device",
        "cpu_1t_ms",
        "cpu_rayon_ms",
        "cpu_1t_meps",
        "cpu_rayon_meps",
        "gpu_marshal_ms",
        "gpu_ffi_e2e_ms",
        "gpu_ffi_meps",
        "gpu_total_e2e_ms",
        "gpu_total_meps",
        "gpu_h2d_ms",
        "gpu_kernel_ms",
        "gpu_d2h_ms",
        "gpu_stream_warm_ms",
        "gpu_stream_warm_meps",
        "fallback_triggered",
        "parity_mismatch",
    ]
    missing_s2 = [c for c in required_s2 if c not in t4_s2.columns]
    if missing_s2:
        raise ValueError(f"{t4_path} missing required 27-col Suite II columns: {missing_s2}")
    if "cpu_model" not in ryzen_s2.columns or "rayon_threads" not in ryzen_s2.columns:
        raise ValueError(f"{ryzen_path} missing required `cpu_model` or `rayon_threads` column")

    _require_zero_int(ryzen_s2["parity_mismatch"], "parity_mismatch", ryzen_path)
    _require_zero_int(t4_s2["parity_mismatch"], "parity_mismatch", t4_path)
    _require_bool_false(t4_s2["fallback_triggered"], "fallback_triggered", t4_path)

    # Host identity checks within Suite II CSVs & provenance
    t4_gpus = sorted({str(x).strip() for x in t4_s2["gpu_device"]})
    if len(t4_gpus) != 1 or not _is_valid_gpu_device(t4_gpus[0]):
        raise ValueError(f"{t4_path} invalid `gpu_device` values: {t4_gpus}")
    norm_t4_gpu = _normalize_gpu_device(t4_gpus[0])
    if "gpu_device" in t4_prov:
        if not _is_valid_gpu_device(t4_prov["gpu_device"]) or _normalize_gpu_device(str(t4_prov["gpu_device"])) != norm_t4_gpu:
            raise ValueError(f"{t4_path} provenance gpu_device={t4_prov['gpu_device']!r} != CSV {t4_gpus[0]!r}")

    t4_cpus = sorted({str(x).strip() for x in t4_s2["cpu_model"]})
    if len(t4_cpus) != 1 or not _is_valid_cpu_model(t4_cpus[0]):
        raise ValueError(f"{t4_path} invalid `cpu_model` values: {t4_cpus}")
    if "cpu_model" in t4_prov and str(t4_prov["cpu_model"]).strip() != t4_cpus[0]:
        raise ValueError(f"{t4_path} provenance cpu_model={t4_prov['cpu_model']!r} != CSV {t4_cpus[0]!r}")

    ryzen_cpus = sorted({str(x).strip() for x in ryzen_s2["cpu_model"]})
    if len(ryzen_cpus) != 1 or not _is_valid_cpu_model(ryzen_cpus[0]):
        raise ValueError(f"{ryzen_path} invalid `cpu_model` values: {ryzen_cpus}")
    if "cpu_model" in ryzen_prov and str(ryzen_prov["cpu_model"]).strip() != ryzen_cpus[0]:
        raise ValueError(f"{ryzen_path} provenance cpu_model={ryzen_prov['cpu_model']!r} != CSV {ryzen_cpus[0]!r}")

    ryzen_threads = sorted({int(x) for x in pd.to_numeric(ryzen_s2["rayon_threads"], errors="raise")})
    if not allow_custom_grid and ryzen_threads != [16]:
        raise ValueError(f"{ryzen_path} requires rayon_threads == [16] under default grid, got {ryzen_threads}")

    key_cols = ["workload", "n", "k_segments", "window_size"]
    _check_unique_keys(ryzen_s2, key_cols, ryzen_path)
    _check_unique_keys(t4_s2, key_cols, t4_path)

    _require_positive_numeric(
        ryzen_s2,
        ["n", "k_segments", "window_size", "cpu_1t_ms", "cpu_rayon_ms", "cpu_1t_meps", "cpu_rayon_meps"],
        ryzen_path,
    )
    _check_meps_series(ryzen_s2["n"], ryzen_s2["cpu_1t_ms"], ryzen_s2["cpu_1t_meps"], "cpu_1t_meps", ryzen_path, decimals_ms=4, decimals_meps=4)
    _check_meps_series(ryzen_s2["n"], ryzen_s2["cpu_rayon_ms"], ryzen_s2["cpu_rayon_meps"], "cpu_rayon_meps", ryzen_path, decimals_ms=4, decimals_meps=4)
    if {"gpu_total_e2e_ms", "gpu_total_meps"}.issubset(ryzen_s2.columns):
        _require_positive_numeric(ryzen_s2, ["gpu_total_e2e_ms", "gpu_total_meps"], ryzen_path)
        _check_meps_series(ryzen_s2["n"], ryzen_s2["gpu_total_e2e_ms"], ryzen_s2["gpu_total_meps"], "gpu_total_meps", ryzen_path, decimals_ms=4, decimals_meps=4)

    _require_nonnegative_numeric(t4_s2, ["gpu_marshal_ms", "gpu_h2d_ms", "gpu_d2h_ms"], t4_path)
    _require_positive_numeric(
        t4_s2,
        [
            "n",
            "k_segments",
            "window_size",
            "cpu_1t_ms",
            "cpu_rayon_ms",
            "cpu_1t_meps",
            "cpu_rayon_meps",
            "gpu_ffi_e2e_ms",
            "gpu_total_e2e_ms",
            "gpu_kernel_ms",
            "gpu_stream_warm_ms",
            "gpu_ffi_meps",
            "gpu_total_meps",
            "gpu_stream_warm_meps",
        ],
        t4_path,
    )
    _check_meps_series(t4_s2["n"], t4_s2["cpu_1t_ms"], t4_s2["cpu_1t_meps"], "cpu_1t_meps", t4_path, decimals_ms=4, decimals_meps=4)
    _check_meps_series(t4_s2["n"], t4_s2["cpu_rayon_ms"], t4_s2["cpu_rayon_meps"], "cpu_rayon_meps", t4_path, decimals_ms=4, decimals_meps=4)
    _check_meps_series(t4_s2["n"], t4_s2["gpu_ffi_e2e_ms"], t4_s2["gpu_ffi_meps"], "gpu_ffi_meps", t4_path, decimals_ms=4, decimals_meps=4)
    _check_meps_series(t4_s2["n"], t4_s2["gpu_total_e2e_ms"], t4_s2["gpu_total_meps"], "gpu_total_meps", t4_path, decimals_ms=4, decimals_meps=4)
    _check_meps_series(t4_s2["n"], t4_s2["gpu_stream_warm_ms"], t4_s2["gpu_stream_warm_meps"], "gpu_stream_warm_meps", t4_path, decimals_ms=4, decimals_meps=4)

    warm_sum = t4_s2["gpu_h2d_ms"] + t4_s2["gpu_kernel_ms"] + t4_s2["gpu_d2h_ms"]
    if (np.abs(warm_sum - t4_s2["gpu_stream_warm_ms"]) > 0.002).any():
        raise ValueError(f"{t4_path} violates |gpu_h2d_ms + gpu_kernel_ms + gpu_d2h_ms - gpu_stream_warm_ms| <= 0.002")
    if (t4_s2["gpu_stream_warm_ms"] > t4_s2["gpu_ffi_e2e_ms"] + 2.5e-4).any():
        raise ValueError(f"{t4_path} violates gpu_stream_warm_ms <= gpu_ffi_e2e_ms + 2.5e-4")
    if (warm_sum > t4_s2["gpu_ffi_e2e_ms"] + 2.5e-4).any():
        raise ValueError(f"{t4_path} violates gpu_h2d_ms + gpu_kernel_ms + gpu_d2h_ms <= gpu_ffi_e2e_ms + 2.5e-4")
    if (t4_s2["gpu_marshal_ms"] + t4_s2["gpu_ffi_e2e_ms"] > t4_s2["gpu_total_e2e_ms"] + 2.5e-4).any():
        raise ValueError(f"{t4_path} violates gpu_marshal_ms + gpu_ffi_e2e_ms <= gpu_total_e2e_ms + 2.5e-4")

    ryzen_keys = {(str(r.workload), int(r.n), int(r.k_segments), int(r.window_size)) for r in ryzen_s2.itertuples()}
    t4_keys = {(str(r.workload), int(r.n), int(r.k_segments), int(r.window_size)) for r in t4_s2.itertuples()}
    if not allow_custom_grid:
        if ryzen_keys != EXPECTED_SUITE2_KEYS or t4_keys != EXPECTED_SUITE2_KEYS:
            raise ValueError(
                f"Suite II grid mismatch (pass --allow-custom-grid for subsets): "
                f"local_missing={sorted(EXPECTED_SUITE2_KEYS - ryzen_keys)}, "
                f"colab_missing={sorted(EXPECTED_SUITE2_KEYS - t4_keys)}"
            )

    t4_selected = t4_s2[
        [
            "workload",
            "n",
            "k_segments",
            "window_size",
            "gpu_marshal_ms",
            "gpu_ffi_e2e_ms",
            "gpu_total_e2e_ms",
            "gpu_h2d_ms",
            "gpu_kernel_ms",
            "gpu_d2h_ms",
            "gpu_stream_warm_ms",
            "gpu_ffi_meps",
            "gpu_total_meps",
            "gpu_stream_warm_meps",
        ]
    ].rename(
        columns={
            "gpu_h2d_ms": "h2d_ms",
            "gpu_kernel_ms": "kernel_ms",
            "gpu_d2h_ms": "d2h_ms",
            "gpu_ffi_meps": "t4_ffi_e2e_meps",
            "gpu_total_meps": "t4_total_e2e_meps",
            "gpu_stream_warm_meps": "t4_warm_e2e_meps",
        }
    )

    merged = (
        ryzen_s2[["workload", "n", "k_segments", "window_size", "cpu_1t_meps", "cpu_rayon_meps"]]
        .rename(columns={"cpu_1t_meps": "ryzen_1t_meps", "cpu_rayon_meps": "ryzen_16t_meps"})
        .merge(t4_selected, on=key_cols, how="inner")
    )
    if merged.empty or len(merged) != len(t4_s2) or len(merged) != len(ryzen_s2):
        raise ValueError(
            f"Suite II merge key mismatch: merged={len(merged)}, colab={len(t4_s2)}, local={len(ryzen_s2)}"
        )

    merged["t4_unpack_dispatch_ms"] = merged["gpu_total_e2e_ms"] - merged["gpu_marshal_ms"] - merged["gpu_ffi_e2e_ms"]
    merged["t4_ffi_launch_ms"] = merged["gpu_ffi_e2e_ms"] - (merged["h2d_ms"] + merged["kernel_ms"] + merged["d2h_ms"])
    merged["t4_host_residual_ms"] = merged["t4_unpack_dispatch_ms"]
    merged["t4_kernel_meps"] = merged["n"] / (merged["kernel_ms"] * 1000.0)
    merged["t4_total_vs_ryzen1t"] = (merged["t4_total_e2e_meps"] / merged["ryzen_1t_meps"]).round(3)
    merged["t4_ffi_vs_ryzen1t"] = (merged["t4_ffi_e2e_meps"] / merged["ryzen_1t_meps"]).round(3)
    merged["t4_warm_vs_ryzen1t"] = (merged["t4_warm_e2e_meps"] / merged["ryzen_1t_meps"]).round(3)
    merged["t4_kernel_vs_ryzen1t"] = (merged["t4_kernel_meps"] / merged["ryzen_1t_meps"]).round(3)
    merged["t4_total_vs_ryzen16t"] = (merged["t4_total_e2e_meps"] / merged["ryzen_16t_meps"]).round(3)
    merged["t4_ffi_vs_ryzen16t"] = (merged["t4_ffi_e2e_meps"] / merged["ryzen_16t_meps"]).round(3)
    merged["t4_warm_vs_ryzen16t"] = (merged["t4_warm_e2e_meps"] / merged["ryzen_16t_meps"]).round(3)
    merged["t4_kernel_vs_ryzen16t"] = (merged["t4_kernel_meps"] / merged["ryzen_16t_meps"]).round(3)
    merged = merged.sort_values(["workload", "n", "k_segments"]).reset_index(drop=True)

    meta = {
        "colab_suite2": {
            "source_path": t4_path,
            "cpu_model": t4_cpus[0],
            "rayon_threads": sorted({int(x) for x in t4_s2["rayon_threads"]}),
            "gpu_device": t4_gpus[0],
            "gpu_device_normalized": norm_t4_gpu,
            "source_tree_sha256": t4_prov.get("source_tree_sha256"),
        },
        "local_suite2": {
            "source_path": ryzen_path,
            "cpu_model": ryzen_cpus[0],
            "rayon_threads": ryzen_threads,
            "source_tree_sha256": ryzen_prov.get("source_tree_sha256"),
        },
    }
    return merged, meta


def _validate_host_identities(
    csr_meta: Mapping[str, Any],
    s2_meta: Mapping[str, Any],
    *,
    allow_custom_grid: bool = False,
) -> None:
    c_csr = csr_meta.get("colab_csr", {})
    l_csr = csr_meta.get("local_csr", {})
    c_s2 = s2_meta.get("colab_suite2", {})
    l_s2 = s2_meta.get("local_suite2", {})

    csr_gpu = str(c_csr.get("gpu_device", "")).strip()
    s2_gpu = str(c_s2.get("gpu_device", "")).strip()
    if not _is_valid_gpu_device(csr_gpu) or not _is_valid_gpu_device(s2_gpu):
        raise ValueError(f"Invalid Colab hardware GPU identity: csr={csr_gpu!r}, suite2={s2_gpu!r}")
    if _normalize_gpu_device(csr_gpu) != _normalize_gpu_device(s2_gpu):
        raise ValueError(
            f"Colab GPU device mismatch between CSR and Suite II: `{csr_gpu}` != `{s2_gpu}`"
        )

    csr_c_cpu = str(c_csr.get("cpu_model", "")).strip()
    s2_c_cpu = str(c_s2.get("cpu_model", "")).strip()
    if not _is_valid_cpu_model(csr_c_cpu) or not _is_valid_cpu_model(s2_c_cpu):
        raise ValueError(f"Invalid Colab CPU model: csr={csr_c_cpu!r}, suite2={s2_c_cpu!r}")
    if csr_c_cpu != s2_c_cpu:
        raise ValueError(f"Colab CPU model mismatch between CSR and Suite II: `{csr_c_cpu}` != `{s2_c_cpu}`")

    csr_l_cpu = str(l_csr.get("cpu_model", "")).strip()
    s2_l_cpu = str(l_s2.get("cpu_model", "")).strip()
    if not _is_valid_cpu_model(csr_l_cpu) or not _is_valid_cpu_model(s2_l_cpu):
        raise ValueError(f"Invalid local CPU model: csr={csr_l_cpu!r}, suite2={s2_l_cpu!r}")
    if csr_l_cpu != s2_l_cpu:
        raise ValueError(f"Local CPU model mismatch between CSR and Suite II: `{csr_l_cpu}` != `{s2_l_cpu}`")

    if not allow_custom_grid:
        if l_csr.get("rayon_threads") != [16]:
            raise ValueError(f"Local CSR baseline requires rayon_threads == [16], got {l_csr.get('rayon_threads')}")
        if l_s2.get("rayon_threads") != [16]:
            raise ValueError(f"Local Suite II baseline requires rayon_threads == [16], got {l_s2.get('rayon_threads')}")


def compute_panel_d_breakdown(row: Mapping[str, Any]) -> Tuple[List[Tuple[str, float]], float]:
    """Single-invocation profiled breakdown summing strictly to Total E2E ms with non-negative segments."""
    total_ms = float(row.get("t4_total_ms", row.get("gpu_total_e2e_ms", 0.0)))
    marshal_ms = float(row.get("t4_marshal_ms", row.get("gpu_marshal_ms", 0.0)))
    ffi_ms = float(row.get("t4_dispatch_ms", row.get("gpu_ffi_e2e_ms", 0.0)))
    h2d_ms = float(row.get("h2d_ms", row.get("gpu_h2d_ms", 0.0)))
    kernel_ms = float(row.get("kernel_ms", row.get("gpu_kernel_ms", 0.0)))
    d2h_ms = float(row.get("d2h_ms", row.get("gpu_d2h_ms", 0.0)))

    for name, val in (
        ("total_ms", total_ms),
        ("marshal_ms", marshal_ms),
        ("ffi_ms", ffi_ms),
        ("h2d_ms", h2d_ms),
        ("kernel_ms", kernel_ms),
        ("d2h_ms", d2h_ms),
    ):
        if not np.isfinite(val) or val < 0.0:
            raise ValueError(f"Panel (d) single-invocation profiled breakdown invalid `{name}`={val!r}")

    unpack_ms = total_ms - marshal_ms - ffi_ms
    c_alloc_sync_ms = ffi_ms - (h2d_ms + kernel_ms + d2h_ms)
    if unpack_ms < 0.0:
        raise ValueError(
            f"Panel (d) negative Rust Unpack/Dispatch residual ({unpack_ms:.6f} ms): "
            f"total={total_ms:.6f} < marshal+ffi={marshal_ms + ffi_ms:.6f}"
        )
    if c_alloc_sync_ms < 0.0:
        raise ValueError(
            f"Panel (d) negative C Host SegTree + CUDA Alloc/Sync residual ({c_alloc_sync_ms:.6f} ms): "
            f"ffi={ffi_ms:.6f} < h2d+kernel+d2h={h2d_ms + kernel_ms + d2h_ms:.6f}"
        )
    parts = [
        ("Rust Host Marshal", marshal_ms),
        ("Rust Unpack/Dispatch", unpack_ms),
        ("C Host SegTree + CUDA Alloc/Sync", c_alloc_sync_ms),
        ("PCIe H2D", h2d_ms),
        ("CUDA Kernel", kernel_ms),
        ("PCIe D2H", d2h_ms),
    ]
    return parts, total_ms


def _build_comparison_figure(csr_df: pd.DataFrame, s2_df: pd.DataFrame) -> Tuple[plt.Figure, bytes, bytes]:
    if csr_df.empty or s2_df.empty:
        raise ValueError("Cannot plot comparison with empty CSR or Suite II DataFrame")

    configure_style()
    fig, axes = plt.subplots(2, 2, figsize=(11.5, 7.6))
    ax_a, ax_b, ax_c, ax_d = axes[0, 0], axes[0, 1], axes[1, 0], axes[1, 1]

    # (a) Partitioned CSR Since
    x_a = np.arange(len(csr_df))
    labels_a = [fmt_nk(int(r.n), int(r.k_segments)) for r in csr_df.itertuples()]
    if csr_df["ryzen_1t_sq_meps"].notna().any():
        ax_a.plot(x_a, csr_df["ryzen_1t_sq_meps"], label="Ryzen 1T (SinceQueue)", color="#7f7f7f", marker="s", linestyle="--", linewidth=1.4, markersize=3.8)
    if csr_df["ryzen_16t_sq_meps"].notna().any():
        ax_a.plot(x_a, csr_df["ryzen_16t_sq_meps"], label="Ryzen 16T (SinceQueue)", color="#1f77b4", marker="o", linestyle="-", linewidth=1.6, markersize=4.0)
    if csr_df["ryzen_16t_bsearch_meps"].notna().any():
        ax_a.plot(x_a, csr_df["ryzen_16t_bsearch_meps"], label="Ryzen 16T (BinarySearch)", color="#8c564b", marker="P", linestyle="--", linewidth=1.5, markersize=4.0)
    ax_a.plot(x_a, csr_df["ryzen_16t_merge_meps"], label="Ryzen 16T (MergeRank)", color="#17becf", marker="v", linestyle=":", linewidth=1.5, markersize=4.0)
    ax_a.plot(x_a, csr_df["t4_total_e2e_meps"], label="Tesla T4 (Total E2E)", color="#9467bd", marker="X", linestyle=":", linewidth=1.6, markersize=4.2)
    ax_a.plot(x_a, csr_df["t4_ffi_e2e_meps"], label="Tesla T4 (FFI E2E)", color="#ff7f0e", marker="^", linestyle="-.", linewidth=1.5, markersize=4.0)
    ax_a.plot(x_a, csr_df["t4_warm_e2e_meps"], label="Tesla T4 (Warm Stream)", color="#2ca02c", marker="D", linestyle="-", linewidth=1.6, markersize=4.0)
    ax_a.plot(x_a, csr_df["t4_kernel_meps"], label="Tesla T4 (Kernel-only)", color="#d62728", marker="*", linestyle="-", linewidth=1.7, markersize=5.0)
    ax_a.set_yscale("log")
    step_a = 1 if len(x_a) <= 8 else 2
    ax_a.set_xticks(x_a[::step_a])
    ax_a.set_xticklabels(labels_a[::step_a], rotation=32, ha="right")
    ax_a.set_ylabel("Throughput (M events/s)")
    ax_a.set_title("(a) Partitioned CSR Since: Ryzen 16T vs. Tesla T4")
    ax_a.legend(loc="best", ncol=2, frameon=True)

    # (b) Suite II Q-FX & (c) Suite II Q-CALIB
    for ax, wname, title in [
        (ax_b, "Q-FX", "(b) Suite II Q-FX (Point Exclusion)"),
        (ax_c, "Q-CALIB", "(c) Suite II Q-CALIB (Drift Envelope)"),
    ]:
        sub = s2_df[s2_df["workload"] == wname].reset_index(drop=True)
        if sub.empty:
            ax.text(0.5, 0.5, f"No rows for {wname}", ha="center", va="center", transform=ax.transAxes)
            ax.set_title(title)
            continue
        x = np.arange(len(sub))
        labels = [fmt_nk(int(r.n), int(r.k_segments), int(r.window_size)) for r in sub.itertuples()]
        ax.plot(x, sub["ryzen_1t_meps"], label="Ryzen 1T", color="#7f7f7f", marker="s", linestyle="--", linewidth=1.5, markersize=4.2)
        ax.plot(x, sub["ryzen_16t_meps"], label="Ryzen 16T", color="#1f77b4", marker="o", linestyle="-", linewidth=1.7, markersize=4.5)
        ax.plot(x, sub["t4_total_e2e_meps"], label="Tesla T4 (Total E2E)", color="#9467bd", marker="X", linestyle=":", linewidth=1.6, markersize=4.4)
        ax.plot(x, sub["t4_ffi_e2e_meps"], label="Tesla T4 (FFI E2E)", color="#ff7f0e", marker="^", linestyle="-.", linewidth=1.6, markersize=4.5)
        ax.plot(x, sub["t4_warm_e2e_meps"], label="Tesla T4 (Warm E2E (H2D+Kern+D2H))", color="#2ca02c", marker="D", linestyle="-", linewidth=1.7, markersize=4.5)
        ax.plot(x, sub["t4_kernel_meps"], label="Tesla T4 (Kernel-only)", color="#d62728", marker="*", linestyle="-", linewidth=1.8, markersize=5.5)
        ax.set_yscale("log")
        ax.set_xticks(x)
        ax.set_xticklabels(labels, rotation=28, ha="right")
        ax.set_ylabel("Throughput (M events/s)")
        ax.set_title(title)
        ax.legend(loc="best", frameon=True)

    # (d) Single-Invocation Profiled Breakdown (dynamically selecting workloads present in s2_df)
    csr_row = csr_df.sort_values(["n", "k_segments"]).iloc[-1].to_dict()
    cats = [f"Since\n{fmt_nk(int(csr_row['n']), int(csr_row['k_segments']))}"]
    panel_rows: List[Dict[str, Any]] = [csr_row]
    preferred_workloads = [w for w in ("Q-FX", "Q-CALIB") if not s2_df[s2_df["workload"] == w].empty]
    extra_workloads = sorted(set(s2_df["workload"].astype(str)) - set(preferred_workloads))
    for wname in preferred_workloads + extra_workloads:
        wrow = s2_df[s2_df["workload"] == wname].sort_values(["n", "k_segments", "window_size"]).iloc[-1].to_dict()
        cats.append(f"{wname}\n{fmt_nk(int(wrow['n']), int(wrow['k_segments']), int(wrow['window_size']))}")
        panel_rows.append(wrow)

    breakdowns = [compute_panel_d_breakdown(r) for r in panel_rows]
    totals_ref = [tot for _, tot in breakdowns]
    pct = np.array([
        [100.0 * val / max(tot, 1e-12) for _, val in parts]
        for parts, tot in breakdowns
    ])
    x_d = np.arange(len(cats))
    bottom = np.zeros(len(cats), dtype=float)
    for col_idx, (seg_label, seg_color) in enumerate(PANEL_D_SEGMENTS):
        vals = pct[:, col_idx]
        ax_d.bar(x_d, vals, bottom=bottom, width=0.52, label=seg_label, color=seg_color)
        bottom = bottom + vals

    for idx, tot in enumerate(totals_ref):
        top_y = max(100.0, float(bottom[idx])) + 1.5
        ax_d.text(idx, top_y, f"{tot:.2f} ms\n(kern {pct[idx, 4]:.1f}%)", ha="center", va="bottom", fontsize=7.2)
    ax_d.set_ylim(0, max(122.0, float(np.max(bottom)) + 18.0))
    ax_d.set_xticks(x_d)
    ax_d.set_xticklabels(cats)
    ax_d.set_ylabel("Share of Total E2E Time (%)")
    ax_d.set_title("(d) Tesla T4 Single-Invocation Profiled Breakdown")
    ax_d.legend(loc="upper right", ncol=2, fontsize=6.0, frameon=True)

    fig.tight_layout()
    pdf_buf = io.BytesIO()
    png_buf = io.BytesIO()
    fig.savefig(pdf_buf, format="pdf", bbox_inches="tight", metadata={"CreationDate": None})
    fig.savefig(png_buf, format="png", dpi=300, bbox_inches="tight")
    plt.close(fig)
    return fig, pdf_buf.getvalue(), png_buf.getvalue()


def plot_comparison(csr_df: pd.DataFrame, s2_df: pd.DataFrame, out_dir: Path) -> None:
    _, pdf_bytes, png_bytes = _build_comparison_figure(csr_df, s2_df)
    out_dir.mkdir(parents=True, exist_ok=True)
    pdf_path = out_dir / "fig_ryzen16t_vs_t4_comparison.pdf"
    png_path = out_dir / "fig_ryzen16t_vs_t4_comparison.png"
    pdf_path.write_bytes(pdf_bytes)
    png_path.write_bytes(png_bytes)
    print(f"Saved {pdf_path} and {png_path}", flush=True)


def _render_summary_markdown(
    csr_df: pd.DataFrame,
    s2_df: pd.DataFrame,
    out_dir: Path,
    meta: Optional[Dict[str, Any]] = None,
    repo_root: Optional[Path] = None,
) -> str:
    meta = meta or {}
    c_csr = meta.get("colab_csr", {})
    l_csr = meta.get("local_csr", {})
    c_s2 = meta.get("colab_suite2", {})
    l_s2 = meta.get("local_suite2", {})

    def _rel(val: Any, default: str) -> str:
        if isinstance(val, Path):
            return _format_rel_path(val, repo_root, out_dir)
        if isinstance(val, str) and val:
            p = Path(val)
            return _format_rel_path(p, repo_root, out_dir) if p.is_absolute() else val
        return default

    c_csr_src = _rel(c_csr.get("source_path"), "claim3_partitioned_csr.csv")
    l_csr_src = _rel(l_csr.get("source_path"), "local_cpu_csr.csv")
    c_s2_src = _rel(c_s2.get("source_path"), "suite2_gpu_vs_cpu.csv")
    l_s2_src = _rel(l_s2.get("source_path"), "suite2_gpu_vs_cpu.csv")

    lines = [
        "# Ryzen 9 5950X (1T & 16T) vs. Colab NVIDIA Tesla T4 GPU Comparison",
        "",
        "## Hardware & Run Provenance",
        f"- **Colab CSR `Since`**: `{c_csr.get('gpu_device', 'unknown')}` on `{c_csr.get('cpu_model', 'unknown')}` (`timestamp={c_csr.get('timestamp_utc', 'unknown')}`, `commit={c_csr.get('git_commit', 'unknown')}`, source: `{c_csr_src}`)",
        f"- **Local CPU CSR `Since`**: `{l_csr.get('cpu_model', 'unknown')}` (`timestamp={l_csr.get('timestamp_utc', 'unknown')}`, `commit={l_csr.get('git_commit', 'unknown')}`, source: `{l_csr_src}`)",
        f"- **Colab Suite II Helly**: `{c_s2.get('gpu_device', 'unknown')}` on `{c_s2.get('cpu_model', 'unknown')}` (threads={c_s2.get('rayon_threads', '?')}, source: `{c_s2_src}`)",
        f"- **Local CPU Suite II Helly**: `{l_s2.get('cpu_model', 'unknown')}` (threads={l_s2.get('rayon_threads', '?')}, source: `{l_s2_src}`)",
        "- **Panel (d) Note**: single-invocation profiled breakdown of end-to-end milliseconds (6 non-negative components summing to `Total E2E`).",
        "",
        "## 1. Partitioned CSR `Since` (`merged_csr_since_ryzen16t_vs_t4.csv`)",
        "",
        "| `(N, K)` | Ryzen 16T Best (Meps) | T4 Total E2E (Meps) | T4 FFI E2E (Meps) | T4 Warm Stream (Meps) | T4 Kernel (Meps) | T4 Total vs 16T | T4 Kernel vs 16T |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in csr_df.itertuples():
        lines.append(
            f"| `{fmt_nk(int(r.n), int(r.k_segments))}` | {r.ryzen_16t_best_meps:.2f} | "
            f"{r.t4_total_e2e_meps:.2f} | {r.t4_ffi_e2e_meps:.2f} | {r.t4_warm_e2e_meps:.2f} | "
            f"{r.t4_kernel_meps:.2f} | {r.t4_total_vs_ryzen16t:.2f}x | {r.t4_kernel_vs_ryzen16t:.2f}x |"
        )
    lines.extend([
        "",
        "## 2. Suite II Composite Helly (`merged_suite2_helly_ryzen16t_vs_t4.csv`)",
        "",
        "| Workload | `(N, K, W)` | Ryzen 1T (Meps) | Ryzen 16T (Meps) | T4 Total E2E (Meps) | T4 FFI E2E (Meps) | T4 Warm E2E (H2D+Kern+D2H) (Meps) | T4 Kernel (Meps) | T4 Total vs 16T | T4 FFI vs 16T | T4 Warm vs 16T | T4 Kernel vs 16T |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ])
    for r in s2_df.itertuples():
        lines.append(
            f"| `{r.workload}` | `{fmt_nk(int(r.n), int(r.k_segments), int(r.window_size))}` | "
            f"{r.ryzen_1t_meps:.2f} | {r.ryzen_16t_meps:.2f} | {r.t4_total_e2e_meps:.2f} | {r.t4_ffi_e2e_meps:.2f} | "
            f"{r.t4_warm_e2e_meps:.2f} | {r.t4_kernel_meps:.2f} | "
            f"{r.t4_total_vs_ryzen16t:.2f}x | {r.t4_ffi_vs_ryzen16t:.2f}x | {r.t4_warm_vs_ryzen16t:.2f}x | {r.t4_kernel_vs_ryzen16t:.2f}x |"
        )
    return "\n".join(lines) + "\n"


def write_summary(
    csr_df: pd.DataFrame,
    s2_df: pd.DataFrame,
    out_dir: Path,
    meta: Optional[Dict[str, Any]] = None,
    repo_root: Optional[Path] = None,
) -> None:
    text = _render_summary_markdown(csr_df, s2_df, out_dir, meta=meta, repo_root=repo_root)
    out_dir.mkdir(parents=True, exist_ok=True)
    summary_path = out_dir / "SUMMARY.md"
    summary_path.write_text(text, encoding="utf-8")
    print(f"Wrote {summary_path}", flush=True)


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description="Merge and plot Ryzen 16T vs Colab T4 benchmarks")
    parser.add_argument("--colab-dir", type=Path, default=repo_root / "benchmarks" / "results" / "colab_gpu")
    parser.add_argument("--local-dir", type=Path, default=repo_root / "benchmarks" / "results" / "local_ryzen16t")
    parser.add_argument("--out-dir", type=Path, default=repo_root / "benchmarks" / "results" / "cpu16t_vs_t4")
    parser.add_argument("--allow-custom-grid", action="store_true", help="Allow valid subsets instead of enforcing full 4-point CSR and 14-point Suite II grids")
    args = parser.parse_args()

    colab_dir = args.colab_dir if args.colab_dir.is_absolute() else (repo_root / args.colab_dir)
    local_dir = args.local_dir if args.local_dir.is_absolute() else (repo_root / args.local_dir)
    out_dir = args.out_dir if args.out_dir.is_absolute() else (repo_root / args.out_dir)

    # Perform all reads, validations, host identity checks, figure rendering, and serialization
    # in memory before creating or mutating any files in `out_dir`.
    csr_df, csr_meta = build_merged_csr(colab_dir, local_dir, repo_root=repo_root, allow_custom_grid=args.allow_custom_grid)
    s2_df, s2_meta = build_merged_suite2(colab_dir, local_dir, allow_custom_grid=args.allow_custom_grid)
    combined_meta = {**csr_meta, **s2_meta}
    _validate_host_identities(csr_meta, s2_meta, allow_custom_grid=args.allow_custom_grid)

    csr_csv_text = csr_df.to_csv(index=False)
    s2_csv_text = s2_df.to_csv(index=False)
    _, pdf_bytes, png_bytes = _build_comparison_figure(csr_df, s2_df)
    summary_text = _render_summary_markdown(csr_df, s2_df, out_dir, meta=combined_meta, repo_root=repo_root)

    out_dir.mkdir(parents=True, exist_ok=True)
    csr_csv = out_dir / "merged_csr_since_ryzen16t_vs_t4.csv"
    s2_csv = out_dir / "merged_suite2_helly_ryzen16t_vs_t4.csv"
    pdf_path = out_dir / "fig_ryzen16t_vs_t4_comparison.pdf"
    png_path = out_dir / "fig_ryzen16t_vs_t4_comparison.png"
    summary_path = out_dir / "SUMMARY.md"

    csr_csv.write_text(csr_csv_text, encoding="utf-8")
    s2_csv.write_text(s2_csv_text, encoding="utf-8")
    pdf_path.write_bytes(pdf_bytes)
    png_path.write_bytes(png_bytes)
    summary_path.write_text(summary_text, encoding="utf-8")
    print(f"Wrote {csr_csv} ({len(csr_df)} rows) and {s2_csv} ({len(s2_df)} rows)", flush=True)
    print(f"Saved {pdf_path} and {png_path}", flush=True)
    print(f"Wrote {summary_path}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
