#!/usr/bin/env -S python3 -s
"""Publication-quality CAV Section 5 figure & table generator."""

import argparse
import io
import re
import sys
from pathlib import Path
from typing import Optional, Set

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

_BENCH_DIR = str(Path(__file__).resolve().parent)
if _BENCH_DIR not in sys.path:
    sys.path.insert(0, _BENCH_DIR)
from cargo_paths import extract_csv_provenance_body


REQUIRED_RSS_ENGINES = (
    "in_memory_engine",
    "local_engine",
    "crv_dogwood",
    "crv_window_evict",
)


def _check_meps_interval(
    events_arr: np.ndarray,
    ms_arr: np.ndarray,
    rep_arr: np.ndarray,
    decimals_ms: int,
    decimals_meps: int,
    label: str,
    context: str,
) -> None:
    if not (
        np.isfinite(events_arr).all()
        and (events_arr > 0).all()
        and np.isfinite(ms_arr).all()
        and (ms_arr > 0).all()
        and np.isfinite(rep_arr).all()
        and (rep_arr > 0).all()
    ):
        raise ValueError(f"{context} has non-finite or non-positive values in `{label}` validation")

    half_ms = 0.5 * (10.0 ** (-decimals_ms))
    half_meps = 0.5 * (10.0 ** (-decimals_meps)) + 1e-5
    lo_ms = np.maximum(ms_arr - half_ms, 1e-12)
    hi_ms = ms_arr + half_ms
    lo_meps = events_arr / (hi_ms * 1000.0) - half_meps
    hi_meps = events_arr / (lo_ms * 1000.0) + half_meps
    bad = (rep_arr < lo_meps) | (rep_arr > hi_meps)
    if bad.any():
        idx = int(np.flatnonzero(bad)[0])
        raise ValueError(
            f"{context} `{label}` mismatch at row {idx}: reported={rep_arr[idx]:.6f} "
            f"outside rounding interval [{lo_meps[idx]:.6f}, {hi_meps[idx]:.6f}] "
            f"(events={events_arr[idx]:.0f}, ms={ms_arr[idx]:.{decimals_ms}f})"
        )


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9,
        "axes.titlesize": 10,
        "axes.labelsize": 9,
        "xtick.labelsize": 8,
        "ytick.labelsize": 8,
        "legend.fontsize": 7.5,
        "figure.titlesize": 11,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def save_fig(fig: plt.Figure, out_dir: Path, stem: str) -> None:
    pdf_path = out_dir / f"{stem}.pdf"
    png_path = out_dir / f"{stem}.png"
    fig.savefig(pdf_path, bbox_inches="tight", metadata={"CreationDate": None})
    fig.savefig(png_path, dpi=300, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {pdf_path} and {png_path}", flush=True)


def load_csv(path: Path, required: bool = False) -> Optional[pd.DataFrame]:
    if not path.exists():
        if required:
            raise RuntimeError(f"Missing required CSV for figure generation: {path}")
        print(f"[skip] missing {path}", flush=True)
        return None
    _, body = extract_csv_provenance_body(path)
    if not body.strip():
        if required:
            raise RuntimeError(f"Empty required CSV for figure generation: {path}")
        print(f"[skip] empty {path}", flush=True)
        return None
    df = pd.read_csv(io.StringIO(body, newline=""))
    if df.empty:
        if required:
            raise RuntimeError(f"Header-only/empty required CSV for figure generation: {path}")
        print(f"[skip] empty {path}", flush=True)
        return None
    return df


def plot_rq1(results_dir: Path, out_dir: Path, required: bool = False) -> None:
    df = load_csv(results_dir / "rq1_dogwood_suite1.csv", required=required)
    if df is None:
        return

    stream = df[df["suite"] == "streaming"].copy()
    if stream.empty:
        if required:
            raise RuntimeError("rq1_dogwood_suite1.csv has no `streaming` rows")
        print("[skip] no streaming rows in rq1_dogwood_suite1.csv", flush=True)
        return

    rss_col = (
        "peak_rss_mib"
        if "peak_rss_mib" in df.columns
        else ("peak_rss_mb" if "peak_rss_mb" in df.columns else None)
    )
    if rss_col is None:
        raise ValueError("rq1_dogwood_suite1.csv missing peak_rss_mib column")

    # Table 1
    lines = [
        "# Table 1: Suite I Upstream Dogwood vs. agentic-rv Summary",
        "",
        "| Suite | Workload | K | N | Engine | Median (ms) | Amortized (us/ev) | Throughput (ev/s) | p99 (us) | Peak RSS (MiB) | Parity |",
        "|---|---|---:|---:|---|---:|---:|---:|---:|---:|---|",
    ]
    for _, r in df.iterrows():
        rss_num = pd.to_numeric(r.get(rss_col, ""), errors="coerce")
        rss = f"{float(rss_num):.3f}" if pd.notna(rss_num) and np.isfinite(rss_num) and float(rss_num) > 0 else "-"
        p99_num = pd.to_numeric(r.get("p99_us", ""), errors="coerce")
        p99 = f"{float(p99_num):.2f}" if pd.notna(p99_num) and np.isfinite(p99_num) else "-"
        lines.append(
            f"| {r['suite']} | `{r['workload']}` | {int(r['k_partitions'])} | {int(r['n']):,} | "
            f"`{r['engine']}` | {float(r['median_ms']):.3f} | {float(r['amortized_us']):.4f} | "
            f"{float(r['events_per_sec']):,.0f} | {p99} | {rss} | {r['parity_ok']} |"
        )
    table_path = out_dir / "table1_rq1.md"
    table_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {table_path}", flush=True)

    # Fig 1: Two-panel (a) Streaming throughput vs N, (b) Isolated Peak RSS VmHWM (MiB)
    fig, axes = plt.subplots(1, 2, figsize=(9.2, 3.4))
    ax0, ax1 = axes

    sub = stream[stream["workload"] == "formerly_unpinned"]
    if sub.empty:
        sub = stream[stream["workload"] == stream["workload"].iloc[0]]

    engines = [
        ("in_memory_engine", "Dogwood InMemory", "#7f7f7f", "s", "--"),
        ("local_engine", "Dogwood Local", "#1f77b4", "o", "-."),
        ("crv_single_anchor_on_events", "agentic-rv (SingleAnchor)", "#d62728", "^", "-"),
        ("crv_since_queue_core", "agentic-rv (SinceQueue)", "#2ca02c", "D", "-"),
        ("crv_parallel_since_16t", "agentic-rv (Parallel-16T)", "#9467bd", "v", ":"),
    ]
    for eng_id, label, color, marker, ls in engines:
        esub = sub[sub["engine"] == eng_id].sort_values("n")
        if esub.empty:
            continue
        ax0.plot(
            esub["n"],
            esub["events_per_sec"] / 1e6,
            label=label,
            color=color,
            marker=marker,
            linestyle=ls,
            linewidth=1.6,
            markersize=4.5,
        )

    ax0.set_xscale("log")
    ax0.set_yscale("log")
    ax0.set_xlabel("Trace Length $N$ (events)")
    ax0.set_ylabel("Throughput (M events/s)")
    ax0.set_title("(a) Suite I Streaming Throughput")
    ax0.legend(loc="best", frameon=True)

    rss_rows = df[df["suite"].astype(str) == "isolated_rss"].copy()
    if rss_rows.empty:
        raise ValueError(
            f"rq1_dogwood_suite1.csv contains no suite=='isolated_rss' rows for Fig 1b"
        )
    if rss_rows["engine"].astype(str).duplicated().any():
        dups = sorted(set(rss_rows.loc[rss_rows["engine"].astype(str).duplicated(), "engine"].astype(str)))
        raise ValueError(f"rq1_dogwood_suite1.csv `isolated_rss` contains duplicate engine rows: {dups}")

    present_engines = set(rss_rows["engine"].astype(str))
    missing_engines = sorted(set(REQUIRED_RSS_ENGINES) - present_engines)
    extra_engines = sorted(present_engines - set(REQUIRED_RSS_ENGINES))
    if missing_engines or extra_engines:
        raise ValueError(
            f"rq1_dogwood_suite1.csv `isolated_rss` engine mismatch: "
            f"missing={missing_engines}, extra={extra_engines}"
        )

    rss_rows["rss_val"] = pd.to_numeric(rss_rows[rss_col], errors="coerce")
    rss_rows["n_val"] = pd.to_numeric(rss_rows["n"], errors="coerce")
    if "window" not in rss_rows.columns:
        raise ValueError("rq1_dogwood_suite1.csv `isolated_rss` missing required `window` column")
    rss_rows["w_val"] = pd.to_numeric(rss_rows["window"], errors="coerce")
    if (
        not np.isfinite(rss_rows["rss_val"]).all()
        or (rss_rows["rss_val"] <= 0).any()
        or not np.isfinite(rss_rows["n_val"]).all()
        or (rss_rows["n_val"] <= 0).any()
        or (rss_rows["n_val"] != rss_rows["n_val"].round()).any()
        or not np.isfinite(rss_rows["w_val"]).all()
        or (rss_rows["w_val"] <= 0).any()
        or (rss_rows["w_val"] != rss_rows["w_val"].round()).any()
    ):
        raise ValueError(
            f"rq1_dogwood_suite1.csv `isolated_rss` contains invalid `{rss_col}`, `n`, or `window`"
        )

    nw_pairs = {(int(r.n_val), int(r.w_val)) for r in rss_rows.itertuples()}
    if len(nw_pairs) != 1:
        raise ValueError(
            f"rq1_dogwood_suite1.csv `isolated_rss` must share a single (n, window) across all 4 bars, got {sorted(nw_pairs)}"
        )

    eng_order = {eng: idx for idx, eng in enumerate(REQUIRED_RSS_ENGINES)}
    rss_rows["_ord"] = rss_rows["engine"].astype(str).map(eng_order)
    rss_rows = rss_rows.sort_values("_ord").reset_index(drop=True)

    eng_names = [str(e) for e in rss_rows["engine"]]
    rss_vals = [float(v) for v in rss_rows["rss_val"]]
    colors = ["#2ca02c" if "crv" in e else "#1f77b4" for e in eng_names]
    y_pos = np.arange(len(eng_names))
    ax1.barh(y_pos, rss_vals, color=colors, alpha=0.85)
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(eng_names)
    ax1.invert_yaxis()
    ax1.set_xlabel("Peak Process VmHWM (MiB)")
    rss_n, rss_w = next(iter(nw_pairs))
    ax1.set_title(f"(b) Isolated Memory Footprint (n={rss_n:,}, W={rss_w})")

    fig.tight_layout()
    save_fig(fig, out_dir, "fig1_rq1_dogwood")


def plot_rq2(results_dir: Path, out_dir: Path, required: bool = False) -> None:
    df_scale = load_csv(results_dir / "rq2_window_scaling.csv", required=required)
    df_tail = load_csv(results_dir / "rq2_tail_trace.csv", required=required)
    if df_scale is None and df_tail is None:
        return

    fig, axes = plt.subplots(1, 2, figsize=(9.6, 3.6))
    ax0, ax1 = axes

    if df_scale is not None:
        rq2_hwm_col = next(
            (c for c in ("z3_peak_hwm_mib", "peak_rss_mib", "z3_peak_hwm_mb", "peak_rss_mb") if c in df_scale.columns),
            None,
        )
        if rq2_hwm_col is not None:
            hwm_vals = pd.to_numeric(df_scale[rq2_hwm_col], errors="coerce")
            z3_mask = df_scale["engine"].astype(str).str.startswith("Z3") & hwm_vals.notna()
            if z3_mask.any() and not np.isfinite(hwm_vals.loc[z3_mask]).all():
                raise ValueError(f"rq2_window_scaling.csv contains non-finite {rq2_hwm_col}")
        palette = {
            "agentic-rv": ("#2ca02c", "o", "-"),
            "HellyDeque": ("#2ca02c", "o", "-"),
            "Z3-Inc-QF": ("#1f77b4", "s", "--"),
            "Z3-Inc-QE": ("#d62728", "^", ":"),
        }
        for (engine, workload), grp in df_scale.groupby(["engine", "workload"]):
            grp = grp.sort_values("window_size")
            color, marker, ls = palette.get(str(engine), ("#555555", "x", "-."))
            ax0.plot(
                grp["window_size"],
                grp["amortized_us"],
                label=f"{engine} ({workload})",
                color=color,
                marker=marker,
                linestyle=ls,
                linewidth=1.5,
                markersize=4,
                alpha=0.9,
            )
        ax0.axhline(10000.0, color="red", linestyle="--", linewidth=1.3, label="10 ms SLA Redline")
        ax0.set_xscale("log")
        ax0.set_yscale("log")
        ax0.set_xlabel("Active Window Size $W$")
        ax0.set_ylabel("Amortized Latency ($\\mu$s / event)")
        ax0.set_title("(a) Window Scaling ($W$ vs. Latency)")
        ax0.legend(loc="best", ncol=1, fontsize=6.5, frameon=True)
    else:
        ax0.text(0.5, 0.5, "Missing rq2_window_scaling.csv", ha="center", va="center", transform=ax0.transAxes)

    if df_tail is not None:
        tail_colors = {
            "agentic-rv": "#2ca02c",
            "HellyDeque": "#2ca02c",
            "Z3-Inc-QF": "#1f77b4",
            "Z3-Inc-QE": "#d62728",
        }
        group_cols = ["engine", "window_size"] if "window_size" in df_tail.columns else ["engine"]
        for key, grp in df_tail.groupby(group_cols):
            if isinstance(key, tuple):
                engine, win = key
                w_label = f" (W={int(win)})"
            else:
                engine = key
                w_label = ""
            vals = np.sort(grp["latency_us"].astype(float).values)
            if len(vals) == 0:
                continue
            cdf = np.arange(1, len(vals) + 1) / float(len(vals))
            p50 = np.percentile(vals, 50)
            p99 = np.percentile(vals, 99)
            p999 = np.percentile(vals, 99.9)
            c = tail_colors.get(str(engine), "#555555")
            ax1.plot(
                vals,
                cdf,
                label=f"{engine}{w_label} (p50={p50:.1f}, p99={p99:.1f}, p99.9={p999:.1f} us)",
                color=c,
                linewidth=1.6,
            )
        ax1.axvline(10000.0, color="red", linestyle="--", linewidth=1.2, label="10 ms SLA")
        ax1.set_xscale("log")
        ax1.set_xlabel("Per-Event Latency ($\\mu$s)")
        ax1.set_ylabel("Empirical CDF")
        ax1.set_title("(b) Continuous Stream Tail Latency CDF")
        ax1.legend(loc="lower right", fontsize=6.5, frameon=True)
    else:
        ax1.text(0.5, 0.5, "Missing rq2_tail_trace.csv", ha="center", va="center", transform=ax1.transAxes)

    fig.tight_layout()
    save_fig(fig, out_dir, "fig2_rq2_window_and_tails")


def plot_rq3(
    results_dir: Path,
    out_dir: Path,
    required: bool = False,
    colab_gpu_dir: Optional[Path] = None,
) -> None:
    df_tp = load_csv(results_dir / "rq3_throughput.csv", required=required)
    df_mem = load_csv(results_dir / "rq3_memory.csv", required=required)
    if df_tp is None and df_mem is None:
        return

    if df_tp is not None and colab_gpu_dir is not None and (colab_gpu_dir / "rq3_throughput.csv").exists():
        colab_tp = load_csv(colab_gpu_dir / "rq3_throughput.csv", required=False)
        if colab_tp is not None and "backend" in colab_tp.columns:
            colab_hw = colab_tp[colab_tp["backend"].astype(str).str.strip() == "cuda-hw"]
            if not colab_hw.empty:
                df_tp = pd.concat([df_tp, colab_hw], ignore_index=True)

    fig, axes = plt.subplots(1, 2, figsize=(9.4, 3.5))
    ax0, ax1 = axes

    if df_tp is not None:
        req_tp_cols = {
            "benchmark",
            "backend",
            "tenants",
            "observed_tenants",
            "total_events",
            "elapsed_ms",
            "throughput_m_ev_s",
            "verdict_parity",
        }
        missing_tp = sorted(req_tp_cols - set(df_tp.columns))
        if missing_tp:
            raise ValueError(f"rq3_throughput.csv missing required columns: {missing_tp}")

        parity_vals = df_tp["verdict_parity"].astype(str).str.strip()
        if not (parity_vals == "ok").all():
            bad_rows = df_tp[parity_vals != "ok"][["backend", "verdict_parity"]].to_dict("records")
            raise ValueError(f"rq3_throughput.csv contains non-ok `verdict_parity` rows: {bad_rows}")

        filtered = df_tp.copy()
        tenants_num = pd.to_numeric(filtered["tenants"], errors="coerce")
        obs_tenants_num = pd.to_numeric(filtered["observed_tenants"], errors="coerce")
        tot_ev = pd.to_numeric(filtered["total_events"], errors="coerce")
        el_ms = pd.to_numeric(filtered["elapsed_ms"], errors="coerce")
        rep_tput = pd.to_numeric(filtered["throughput_m_ev_s"], errors="coerce")
        if (
            not np.isfinite(tenants_num).all()
            or (tenants_num <= 0).any()
            or (tenants_num != tenants_num.round()).any()
            or not np.isfinite(obs_tenants_num).all()
            or (obs_tenants_num <= 0).any()
            or (obs_tenants_num != obs_tenants_num.round()).any()
            or (obs_tenants_num != tenants_num).any()
            or not np.isfinite(tot_ev).all()
            or (tot_ev <= 0).any()
            or (tot_ev != tot_ev.round()).any()
        ):
            raise ValueError(
                "rq3_throughput.csv requires finite positive integer `observed_tenants == tenants` and `total_events > 0`"
            )
        _check_meps_interval(
            tot_ev.to_numpy(dtype=float),
            el_ms.to_numpy(dtype=float),
            rep_tput.to_numpy(dtype=float),
            decimals_ms=3,
            decimals_meps=4,
            label="throughput_m_ev_s",
            context="rq3_throughput.csv",
        )

        hw_mask = filtered["backend"].astype(str).str.strip() == "cuda-hw"
        if hw_mask.any():
            req_hw_cols = {"elapsed_ms", "kernel_ms", "h2d_ms", "d2h_ms", "kernel_throughput_m_ev_s"}
            missing_hw_cols = sorted(req_hw_cols - set(filtered.columns))
            if missing_hw_cols:
                raise ValueError(f"rq3_throughput.csv `cuda-hw` rows missing required columns: {missing_hw_cols}")
            hw_df = filtered[hw_mask]
            ems = pd.to_numeric(hw_df["elapsed_ms"], errors="coerce")
            kms = pd.to_numeric(hw_df["kernel_ms"], errors="coerce")
            h2d = pd.to_numeric(hw_df["h2d_ms"], errors="coerce")
            d2h = pd.to_numeric(hw_df["d2h_ms"], errors="coerce")
            kvals = pd.to_numeric(hw_df["kernel_throughput_m_ev_s"], errors="coerce")
            hw_ev = pd.to_numeric(hw_df["total_events"], errors="coerce")
            if not (
                np.isfinite(ems).all() and (ems > 0).all()
                and np.isfinite(kms).all() and (kms > 0).all()
                and np.isfinite(h2d).all() and (h2d >= 0).all()
                and np.isfinite(d2h).all() and (d2h >= 0).all()
                and np.isfinite(kvals).all() and (kvals > 0).all()
            ):
                raise ValueError("rq3_throughput.csv `cuda-hw` row has missing, non-finite, or non-positive phase/kernel timings")
            if ((h2d + kms + d2h) > (ems + 0.002)).any():
                raise ValueError("rq3_throughput.csv `cuda-hw` row violates h2d_ms + kernel_ms + d2h_ms <= elapsed_ms + 0.002")
            _check_meps_interval(
                hw_ev.to_numpy(dtype=float),
                kms.to_numpy(dtype=float),
                kvals.to_numpy(dtype=float),
                decimals_ms=3,
                decimals_meps=4,
                label="kernel_throughput_m_ev_s",
                context="rq3_throughput.csv",
            )

        excluded = sorted(
            set(filtered.loc[filtered["benchmark"] != "multitenant_since", "benchmark"].astype(str))
        )
        if excluded:
            print(
                f"[rq3] excluding non-multitenant_since benchmarks from CSR throughput axis: {excluded}",
                flush=True,
            )
        filtered = filtered[filtered["benchmark"] == "multitenant_since"].copy()
        if filtered.empty:
            raise ValueError("rq3_throughput.csv has zero `multitenant_since` rows")
        filtered["tenants_num"] = pd.to_numeric(filtered["observed_tenants"], errors="coerce")
        filtered["tput_num"] = pd.to_numeric(filtered["throughput_m_ev_s"], errors="coerce")
        filtered = filtered[
            filtered["tenants_num"].notna() & (filtered["tenants_num"] > 0) & filtered["tput_num"].notna() & (filtered["tput_num"] > 0)
        ].copy()
        if filtered.empty:
            raise ValueError("rq3_throughput.csv yielded zero valid `multitenant_since` rows after filtering")
        multi = filtered[filtered["tenants_num"] > 1].copy()
        if multi.empty:
            multi = filtered.copy()
        backend_styles = {
            "cpu-1t": ("#7f7f7f", "s", "--"),
            "cpu-rayon": ("#1f77b4", "o", "-"),
            "cuda-sim": ("#ff7f0e", "^", "-."),
            "cuda-hw": ("#2ca02c", "D", "-"),
            "z3-rayon-pool": ("#d62728", "x", ":"),
        }
        for backend, grp in multi.groupby("backend"):
            grp = grp.sort_values("tenants_num")
            color, marker, ls = backend_styles.get(str(backend), ("#444444", "o", "-"))
            e2e_label = f"{backend} (e2e)" if str(backend) in ("cuda-hw", "cuda-sim") else str(backend)
            ax0.plot(
                grp["tenants_num"],
                grp["tput_num"],
                label=e2e_label,
                color=color,
                marker=marker,
                linestyle=ls,
                linewidth=1.6,
                markersize=4.5,
            )
            if str(backend) == "cuda-hw":
                kvals = pd.to_numeric(grp["kernel_throughput_m_ev_s"], errors="coerce")
                ax0.plot(
                    grp["tenants_num"],
                    kvals,
                    label=f"{backend} (kernel-only)",
                    color=color,
                    linestyle=":",
                    linewidth=1.2,
                )
        ax0.set_xscale("log")
        ax0.set_yscale("log")
        ax0.set_xlabel("Concurrent Tenants $P$")
        ax0.set_ylabel("Throughput (M events/s)")
        ax0.set_title("(a) Multi-Tenant CSR Since (`multitenant_since`)")
        ax0.legend(loc="best", frameon=True)
    else:
        ax0.text(0.5, 0.5, "Missing rq3_throughput.csv", ha="center", va="center", transform=ax0.transAxes)

    if df_mem is not None:
        if "verdict_parity" not in df_mem.columns or "status" not in df_mem.columns or "engine" not in df_mem.columns:
            raise ValueError("rq3_memory.csv missing required `engine`/`status`/`verdict_parity` column")
        non_skipped = df_mem[df_mem["status"].astype(str) != "skipped_above_cap"].copy()
        if not (non_skipped["verdict_parity"].astype(str) == "ok").all():
            raise ValueError("rq3_memory.csv contains non-ok `verdict_parity` on active rows")
        ok = non_skipped[non_skipped["status"].astype(str) == "ok"].copy()
        if ok.empty:
            ok = non_skipped.copy()
        if ok.empty:
            raise ValueError("rq3_memory.csv has zero active non-skipped rows")
        mem_col = next(
            (c for c in ("process_peak_hwm_mib", "process_peak_hwm_mb", "peak_rss_mib", "peak_rss_mb") if c in ok.columns),
            None,
        )
        if mem_col is None:
            raise ValueError("rq3_memory.csv missing process_peak_hwm_mib column")
        use_hwm = mem_col.startswith("process_peak_hwm_")
        if "tenants" in ok.columns and "observed_tenants" in ok.columns:
            t_raw = pd.to_numeric(ok["tenants"], errors="coerce")
            ot_raw = pd.to_numeric(ok["observed_tenants"], errors="coerce")
            if (
                not np.isfinite(t_raw).all()
                or (t_raw <= 0).any()
                or not np.isfinite(ot_raw).all()
                or (ot_raw <= 0).any()
                or (ot_raw != t_raw).any()
            ):
                raise ValueError("rq3_memory.csv active rows require `observed_tenants == tenants > 0`")
        mem_tenant_col = "observed_tenants" if "observed_tenants" in ok.columns else "tenants"
        ok["tenants_num"] = pd.to_numeric(ok[mem_tenant_col], errors="coerce")
        ok["mem_num"] = pd.to_numeric(ok[mem_col], errors="coerce")
        if (
            not np.isfinite(ok["tenants_num"]).all()
            or (ok["tenants_num"] <= 0).any()
            or not np.isfinite(ok["mem_num"]).all()
            or (ok["mem_num"] <= 0).any()
        ):
            raise ValueError(f"rq3_memory.csv active rows have invalid tenants or `{mem_col}` values")
        if ok.empty:
            raise ValueError("rq3_memory.csv yielded zero valid rows")
        for engine, grp in ok.groupby("engine"):
            grp = grp.sort_values("tenants_num")
            color = "#2ca02c" if "csr" in str(engine) or "agentic" in str(engine) else "#d62728"
            ax1.plot(
                grp["tenants_num"],
                grp["mem_num"],
                label=str(engine),
                color=color,
                marker="o",
                linewidth=1.6,
                markersize=4.5,
            )
        ax1.set_xscale("log")
        ax1.set_yscale("log")
        ax1.set_xlabel("Concurrent Tenants $P$")
        ax1.set_ylabel("Isolated Process Peak VmHWM (MiB)" if use_hwm else "Legacy Cumulative Peak RSS (MiB)")
        ax1.set_title(
            "(b) Multi-Tenant Memory (Isolated VmHWM)"
            if use_hwm
            else "(b) Multi-Tenant Memory (Legacy Cumulative RSS)"
        )
        ax1.legend(loc="best", frameon=True)
    else:
        ax1.text(0.5, 0.5, "Missing rq3_memory.csv", ha="center", va="center", transform=ax1.transAxes)

    fig.tight_layout()
    save_fig(fig, out_dir, "fig3_rq3_multitenant_throughput_mem")


def plot_rq4(results_dir: Path, out_dir: Path, required: bool = False) -> None:
    df_bw = load_csv(results_dir / "rq4_bitwidth_ablation.csv", required=required)
    df_st = load_csv(results_dir / "rq4_structure_ablation.csv", required=required)
    df_rss = load_csv(results_dir / "rq4_rss_curve.csv", required=required)
    if df_bw is None and df_st is None and df_rss is None:
        return

    # Table 2
    t2_lines = ["# Table 2: RQ4 Arithmetic Bit-Width & Data Structure Ablation", ""]
    if df_bw is not None:
        t2_lines.extend([
            "## Arithmetic Bit-Width Ablation",
            "",
            "| Variant | Workload | Events | Elapsed (ms) | ns/event | Overhead vs `i64` | Silent Misjudgments |",
            "|---|---|---:|---:|---:|---:|---:|",
        ])
        for _, r in df_bw.iterrows():
            t2_lines.append(
                f"| `{r['variant']}` | `{r['workload']}` | {int(r['events']):,} | "
                f"{float(r['elapsed_ms']):.3f} | {float(r['ns_per_event']):.2f} | "
                f"{float(r['rel_overhead_vs_i64']):.2f}x | {int(r['silent_misjudgments'])} |"
            )
        t2_lines.append("")
    if df_st is not None:
        t2_lines.extend([
            "## Online Data Structure Ablation",
            "",
            "| Variant | Window $W$ | Events | p50 (us) | p99 (us) | p99.9 (us) | max (us) | Throughput (ev/s) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for _, r in df_st.iterrows():
            t2_lines.append(
                f"| `{r['variant']}` | {int(r['window_size'])} | {int(r['events']):,} | "
                f"{float(r['p50_us']):.3f} | {float(r['p99_us']):.3f} | {float(r['p999_us']):.3f} | "
                f"{float(r['max_us']):.3f} | {float(r['throughput_ev_s']):,.0f} |"
            )
        t2_lines.append("")
    table_path = out_dir / "table2_rq4.md"
    table_path.write_text("\n".join(t2_lines) + "\n", encoding="utf-8")
    print(f"Wrote {table_path}", flush=True)

    fig, axes = plt.subplots(1, 2, figsize=(9.4, 3.5))
    ax0, ax1 = axes

    if df_bw is not None:
        grp = df_bw.groupby("variant", as_index=False).agg({
            "ns_per_event": "mean",
            "silent_misjudgments": "sum",
        })
        variants = list(grp["variant"])
        ns_vals = list(grp["ns_per_event"])
        mis = list(grp["silent_misjudgments"])
        colors = ["#d62728" if m > 0 else "#2ca02c" if "128" in v else "#1f77b4" for v, m in zip(variants, mis)]
        bars = ax0.bar(variants, ns_vals, color=colors, alpha=0.85)
        for bar, m in zip(bars, mis):
            label = f"mis={int(m)}" if m > 0 else "exact"
            ax0.text(
                bar.get_x() + bar.get_width() / 2.0,
                bar.get_height(),
                label,
                ha="center",
                va="bottom",
                fontsize=7.5,
            )
        ax0.set_ylabel("Mean Latency (ns / event)")
        ax0.set_title("(a) Arithmetic Bit-Width Cost & Safety")
    else:
        ax0.text(0.5, 0.5, "Missing rq4_bitwidth_ablation.csv", ha="center", va="center", transform=ax0.transAxes)

    if df_rss is not None:
        rss_y_col = next(
            (c for c in ("vm_rss_mib", "vm_rss_mb") if c in df_rss.columns),
            None,
        )
        if rss_y_col is None:
            raise ValueError("rq4_rss_curve.csv missing required per-checkpoint `vm_rss_mib` (or `vm_rss_mb`) column")
        plotted_any = False
        for variant, grp in df_rss.groupby("variant"):
            grp = grp.sort_values("event_idx").copy()
            grp["rss_y"] = pd.to_numeric(grp[rss_y_col], errors="coerce")
            if not np.isfinite(grp["rss_y"]).all() or (grp["rss_y"] <= 0).any():
                raise ValueError(f"rq4_rss_curve.csv variant `{variant}` has non-finite or non-positive `{rss_y_col}` values")
            if grp.empty:
                continue
            label = str(variant)
            if "post_rss_mib" in grp.columns:
                post_vals = pd.to_numeric(grp["post_rss_mib"], errors="coerce")
                if post_vals.notna().any() and np.isfinite(post_vals.iloc[-1]):
                    label = f"{variant} (end={float(post_vals.iloc[-1]):.1f} MiB)"
            color = "#2ca02c" if "evict" in str(variant) and "no_" not in str(variant) else "#d62728"
            ax1.plot(
                grp["event_idx"],
                grp["rss_y"],
                label=label,
                color=color,
                linewidth=1.6,
            )
            plotted_any = True
        if not plotted_any:
            raise ValueError("rq4_rss_curve.csv yielded zero valid checkpoint curves")
        ax1.set_xlabel("Stream Event Index")
        ax1.set_ylabel("Checkpoint Process VmRSS (MiB)")
        ax1.set_title("(b) Long-Horizon Streaming Memory ($O(W)$)")
        ax1.legend(loc="best", frameon=True)
    else:
        ax1.text(0.5, 0.5, "Missing rq4_rss_curve.csv", ha="center", va="center", transform=ax1.transAxes)

    fig.tight_layout()
    save_fig(fig, out_dir, "fig4_rq4_ablation_rss")


def plot_rq5(
    results_dir: Path,
    out_dir: Path,
    required: bool = False,
    colab_gpu_dir: Optional[Path] = None,
) -> None:
    df_tp = load_csv(results_dir / "rq5_nra_temporal.csv", required=required)
    df_bf = load_csv(results_dir / "rq5_nra_batch_filter.csv", required=required)
    if df_tp is None and df_bf is None:
        return

    if df_bf is not None and colab_gpu_dir is not None and (colab_gpu_dir / "rq5_nra_batch_filter.csv").exists():
        colab_bf = load_csv(colab_gpu_dir / "rq5_nra_batch_filter.csv", required=False)
        if colab_bf is not None and "backend" in colab_bf.columns:
            colab_hw = colab_bf[colab_bf["backend"].astype(str).str.contains("cuda_hw", na=False)]
            if not colab_hw.empty:
                df_bf = pd.concat([df_bf, colab_hw], ignore_index=True)

    t3_lines = ["# Table 3: Suite III NRA Temporal & Route-3 Batch Filter Summary", ""]
    if df_tp is not None:
        t3_lines.extend([
            "## Temporal NRA (`rq5_nra_temporal.csv`)",
            "",
            "| Workload | Engine | RQC Mode | Parallel | Threads | W | Events | Compile (us) | p50 (us) | p99 (us) | Throughput (ev/s) | Timeout Rate | Parity Mismatch |",
            "|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ])
        for _, r in df_tp.iterrows():
            t3_lines.append(
                f"| `{r['workload']}` | `{r['engine']}` | `{r['rqc_mode']}` | `{r['parallel_mode']}` | "
                f"{int(r['threads'])} | {int(r['window_size'])} | {int(r['events']):,} | "
                f"{float(r['compile_us']):.1f} | {float(r['per_event_p50_us']):.1f} | {float(r['per_event_p99_us']):.1f} | "
                f"{float(r['throughput_ev_s']):,.1f} | {float(r['timeout_rate']):.3f} | {int(r['parity_mismatch'])} |"
            )
        t3_lines.append("")

    if df_bf is not None:
        t3_lines.extend([
            "## Route-3 1D Barrier Batch Filter (`rq5_nra_batch_filter.csv`)",
            "",
            "| Workload | Backend | Batch Size | Fallback Target | Actual Fallback | Total (ms) | Kernel (ms) | Throughput (qps) | GPU Device | Parity Mismatch |",
            "|---|---|---:|---:|---:|---:|---:|---:|---|---:|",
        ])
        for _, r in df_bf.iterrows():
            t3_lines.append(
                f"| `{r['workload']}` | `{r['backend']}` | {int(r['batch_size']):,} | "
                f"{float(r['fallback_rate_target']):.2f} | {float(r['actual_fallback_rate']):.3f} | "
                f"{float(r['total_ms']):.3f} | {float(r['kernel_ms']):.3f} | "
                f"{float(r['throughput_qps']):,.1f} | `{r['gpu_device']}` | {int(r['parity_mismatch'])} |"
            )
        t3_lines.append("")

    table_path = out_dir / "table3_nra.md"
    table_path.write_text("\n".join(t3_lines), encoding="utf-8")
    print(f"Wrote {table_path}", flush=True)

    fig, axes = plt.subplots(1, 2, figsize=(10.2, 3.8))
    ax0, ax1 = axes

    if df_tp is not None:
        df_tp = df_tp.copy()
        df_tp["label"] = df_tp["engine"].astype(str) + " (" + df_tp["rqc_mode"].astype(str) + ", " + df_tp["parallel_mode"].astype(str) + ")"
        grp = df_tp.groupby(["workload", "label"], as_index=False)["throughput_ev_s"].mean()
        workloads = sorted(grp["workload"].unique())
        labels = sorted(grp["label"].unique())
        x = np.arange(len(workloads))
        width = 0.8 / max(len(labels), 1)
        for idx, lbl in enumerate(labels):
            sub = grp[grp["label"] == lbl].set_index("workload")
            vals = [float(sub.loc[w, "throughput_ev_s"]) if w in sub.index else 0.0 for w in workloads]
            ax0.bar(x + (idx - (len(labels) - 1) / 2.0) * width, vals, width=width, label=lbl, alpha=0.88)
        ax0.set_yscale("log")
        ax0.set_xticks(x)
        ax0.set_xticklabels(workloads, rotation=15, ha="right")
        ax0.set_ylabel("Throughput (events/s)")
        ax0.set_title("(a) Temporal NRA: Symbolic vs. Collapse vs. Z3")
        ax0.legend(loc="best", fontsize=6.0, frameon=True)
    else:
        ax0.text(0.5, 0.5, "Missing rq5_nra_temporal.csv", ha="center", va="center", transform=ax0.transAxes)

    if df_bf is not None:
        bf_grp = df_bf.groupby(["backend", "batch_size"], as_index=False)["throughput_qps"].mean()
        for backend, sub in bf_grp.groupby("backend"):
            sub = sub.sort_values("batch_size")
            ax1.plot(
                sub["batch_size"],
                sub["throughput_qps"],
                marker="o",
                linewidth=1.5,
                markersize=4.2,
                label=str(backend),
            )
        ax1.set_xscale("log")
        ax1.set_yscale("log")
        ax1.set_xlabel("Batch Size (1D NRA Queries)")
        ax1.set_ylabel("Throughput (queries/s)")
        ax1.set_title("(b) Route-3 1D Barrier Batch Filter")
        ax1.legend(loc="best", fontsize=6.5, frameon=True)
    else:
        ax1.text(0.5, 0.5, "Missing rq5_nra_batch_filter.csv", ha="center", va="center", transform=ax1.transAxes)

    fig.tight_layout()
    save_fig(fig, out_dir, "fig5_rq5_nra")


def plot_rq6(
    results_dir: Path,
    out_dir: Path,
    required: bool = False,
    colab_gpu_dir: Optional[Path] = None,
) -> None:
    df = load_csv(results_dir / "rq6_qe_paradigm_compare.csv", required=required)
    if df is None:
        return

    if colab_gpu_dir is not None and (colab_gpu_dir / "rq6_qe_paradigm_compare.csv").exists():
        colab_qe = load_csv(colab_gpu_dir / "rq6_qe_paradigm_compare.csv", required=False)
        if colab_qe is not None and "exec_mode" in colab_qe.columns:
            mask = (
                colab_qe["exec_mode"].astype(str).str.contains("gpu_batch|cuda_hw", case=False, na=False)
                | colab_qe["gpu_device"].astype(str).str.contains("Tesla|NVIDIA|GeForce|A100|L4", case=False, na=False)
            )
            colab_hw = colab_qe[mask]
            if not colab_hw.empty:
                df = pd.concat([df, colab_hw], ignore_index=True)

    lines = [
        "# Table 4: 2-QE-Algorithm Comparison Across Theories & Parallel Backends",
        "",
        "| Theory | Workload | RQC Paradigm | Exec Mode | Threads | W | Tenants | Total Events | Compile (us) | Per-Event (us) | Throughput (ev/s) | Speedup vs 1T | GPU Device | Parity Mismatch |",
        "|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|",
    ]
    for _, r in df.iterrows():
        lines.append(
            f"| `{r['theory']}` | `{r['workload']}` | `{r['rqc_paradigm']}` | `{r['exec_mode']}` | "
            f"{int(r['threads'])} | {int(r['window_size'])} | {int(r['tenants'])} | {int(r['total_events']):,} | "
            f"{float(r['compile_us']):.1f} | {float(r['per_event_us']):.3f} | {float(r['throughput_ev_s']):,.1f} | "
            f"{float(r['speedup_vs_1t']):.2f}x | `{r['gpu_device']}` | {int(r['parity_mismatch'])} |"
        )
    table_path = out_dir / "table4_qe_compare.md"
    table_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {table_path}", flush=True)

    fig, axes = plt.subplots(1, 2, figsize=(10.2, 3.8))
    ax0, ax1 = axes

    serial = df[df["exec_mode"].astype(str).str.contains("serial", case=False, na=False)].copy()
    if serial.empty:
        serial = df.copy()
    grp0 = serial.groupby(["theory", "rqc_paradigm"], as_index=False)[["compile_us", "per_event_us"]].mean()
    x0 = np.arange(len(grp0))
    lbls0 = [f"{r['theory']}\n({r['rqc_paradigm']})" for _, r in grp0.iterrows()]
    w0 = 0.36
    ax0.bar(x0 - w0 / 2, grp0["compile_us"], width=w0, label="Compile/Collapse (us)", color="#1f77b4", alpha=0.88)
    ax0.bar(x0 + w0 / 2, grp0["per_event_us"], width=w0, label="Per-Event Eval (us)", color="#ff7f0e", alpha=0.88)
    ax0.set_yscale("log")
    ax0.set_xticks(x0)
    ax0.set_xticklabels(lbls0, rotation=22, ha="right", fontsize=7.0)
    ax0.set_ylabel("Time (us)")
    ax0.set_title("(a) Compile/Collapse vs. Per-Event Eval Time")
    ax0.legend(loc="best", frameon=True)

    grp1 = df.groupby(["rqc_paradigm", "exec_mode"], as_index=False)["throughput_ev_s"].mean()
    paradigms = sorted(grp1["rqc_paradigm"].unique())
    modes = sorted(grp1["exec_mode"].unique())
    x1 = np.arange(len(paradigms))
    w1 = 0.8 / max(len(modes), 1)
    for idx, mode in enumerate(modes):
        sub = grp1[grp1["exec_mode"] == mode].set_index("rqc_paradigm")
        vals = [float(sub.loc[p, "throughput_ev_s"]) if p in sub.index else 0.0 for p in paradigms]
        ax1.bar(x1 + (idx - (len(modes) - 1) / 2.0) * w1, vals, width=w1, label=mode, alpha=0.88)
    ax1.set_yscale("log")
    ax1.set_xticks(x1)
    ax1.set_xticklabels(paradigms, rotation=20, ha="right", fontsize=7.5)
    ax1.set_ylabel("Mean Throughput (events/s)")
    ax1.set_title("(b) Parallel & Online Scaling by QE Paradigm")
    ax1.legend(loc="best", fontsize=6.5, frameon=True)

    fig.tight_layout()
    save_fig(fig, out_dir, "fig6_rq6_qe_paradigm_compare")


def main() -> int:
    parser = argparse.ArgumentParser(description="Plot CAV Section 5 figures and tables")
    parser.add_argument("--results-dir", type=Path, required=True, help="Directory containing rq*.csv files")
    parser.add_argument("--out-dir", type=Path, default=None, help="Output directory for figures/tables (defaults to --results-dir)")
    parser.add_argument("--colab-gpu-dir", type=Path, default=None, help="Optional Colab GPU results directory to overlay")
    parser.add_argument(
        "--require-rqs",
        default="",
        help="Comma-separated RQ IDs (subset of 1,2,3,4,5,6) that must have non-empty valid CSVs",
    )
    args = parser.parse_args()

    require_rqs: Set[str] = {tok.strip() for tok in args.require_rqs.split(",") if tok.strip()}
    invalid_rqs = sorted(require_rqs - {"1", "2", "3", "4", "5", "6"})
    if invalid_rqs:
        raise ValueError(f"Unsupported --require-rqs IDs: {invalid_rqs}")

    configure_style()
    results_dir = args.results_dir.resolve()
    out_dir = args.out_dir.resolve() if args.out_dir else results_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    colab_gpu_dir = args.colab_gpu_dir.resolve() if args.colab_gpu_dir else None

    plot_rq1(results_dir, out_dir, required=("1" in require_rqs))
    plot_rq2(results_dir, out_dir, required=("2" in require_rqs))
    plot_rq3(results_dir, out_dir, required=("3" in require_rqs), colab_gpu_dir=colab_gpu_dir)
    plot_rq4(results_dir, out_dir, required=("4" in require_rqs))
    plot_rq5(results_dir, out_dir, required=("5" in require_rqs), colab_gpu_dir=colab_gpu_dir)
    plot_rq6(results_dir, out_dir, required=("6" in require_rqs), colab_gpu_dir=colab_gpu_dir)
    return 0


if __name__ == "__main__":
    sys.exit(main())
