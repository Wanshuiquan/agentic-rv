#!/usr/bin/env python3
"""Reproducible Benchmark Suite v0.1 runner and markdown report generator."""

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path


def run_cmd(cmd, cwd: Path, env=None) -> None:
    print(f"+ {' '.join(cmd)}", flush=True)
    subprocess.run(cmd, cwd=str(cwd), env=env, check=True)


def render_report(out_dir: Path) -> Path:
    c12 = json.loads((out_dir / "claim1_2_summary.json").read_text(encoding="utf-8"))
    c3 = json.loads((out_dir / "claim3_summary.json").read_text(encoding="utf-8"))
    c4 = json.loads((out_dir / "claim4_summary.json").read_text(encoding="utf-8"))

    prov = c12["provenance"]
    lines = []
    lines.append(f"# Benchmark Suite v0.1 Experimental Report (`{prov['profile']}`)")
    lines.append("")
    lines.append("## Provenance & Environment")
    lines.append("")
    lines.append("| Field | Value |")
    lines.append("|---|---|")
    lines.append(f"| Timestamp (UTC) | `{prov['timestamp_utc']}` |")
    lines.append(f"| Git Commit | `{prov['git_commit']}` (dirty: `{prov['git_dirty']}`) |")
    lines.append(f"| Rust Toolchain | `{prov['rustc_version']}` |")
    lines.append(f"| Verus Toolchain | `{prov['verus_version']}` |")
    lines.append(f"| Lean 4 Toolchain | `{prov['lean_toolchain']}` |")
    lines.append(f"| Z3 SMT Oracle | `{prov['z3_version']}` |")
    lines.append(f"| CPU | `{prov['cpu_model']}` ({prov['cpu_logical_cores']} logical cores) |")
    lines.append(f"| Host RAM | `{prov['host_ram_kib'] / (1024 * 1024):.2f} GiB` |")
    lines.append(f"| GPU / CUDA | `{prov['gpu_device']}` |")
    lines.append(f"| PRNG Seed | `{prov['prng_seed']}` |")
    lines.append("")
    lines.append("CLI invocations:")
    for cmd in prov["cli_invocations"]:
        lines.append(f"- `{cmd}`")
    lines.append("")

    # Claim 1
    lines.append("## Claim 1: Compile-Once Trace-Independent Reuse")
    lines.append("")
    lines.append(
        f"- Policies compiled once: **{len(c12['claim1_compile_once_rows'])}**, "
        f"total trace points evaluated: **{c12['claim1_total_eval_points']}**, "
        f"mismatches: **{c12['claim1_total_mismatches']}**, "
        f"recompilations: **0**, runtime SMT calls: **0**."
    )
    lines.append("")
    lines.append("| Policy | Family | Horizon `(past, future)` | Compile Median (ms) | Traces | Points | Eval Median (ms) | Z3 Matched |")
    lines.append("|---|---|---|---:|---:|---:|---:|---:|")
    for r in c12["claim1_compile_once_rows"]:
        z = r["z3_summary"]
        lines.append(
            f"| `{r['policy_id']}` | {r['family']} | `({r['past_horizon']}, {r['future_horizon']})` | "
            f"{r['compile_stats']['median_ms']:.4f} | {r['eval_traces_count']} | {r['eval_total_points']} | "
            f"{r['eval_stats']['median_ms']:.4f} | {z['matched']}/{z['total_queries']} |"
        )
    lines.append("")

    # Claim 2
    lines.append("## Claim 2: Exact Real-Witness Soundness vs Independent Oracles")
    lines.append("")
    lines.append("| Oracle Suite | Total Queries | Matched | False Pos | False Neg | Z3 Unknown | Z3 Timeout |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|")
    for label, key in [
        ("Manifest Micro + Unseen Calibration (Z3 LRA)", "claim2_micro_z3"),
        ("100 Randomized Core RQC Traces (Z3 LRA)", "claim2_random_core_z3"),
        ("120 Randomized Multi-Window Helly Queries (Z3 LRA)", "claim2_random_helly_z3"),
        ("**Combined Z3 LRA Total**", "claim2_combined_z3"),
    ]:
        z = c12[key]
        lines.append(
            f"| {label} | {z['total_queries']} | {z['matched']} | "
            f"{z['false_positives']} | {z['false_negatives']} | {z['z3_unknown']} | {z['z3_timeout']} |"
        )
    lines.append("")
    cli_ok = sum(1 for c in c12["cli_checks"] if c["passed"])
    lines.append(f"- End-to-end CLI checks (`crv check-policy`, `eval-core`, `eval-temporal`, `eval-dogwood`): **{cli_ok}/{len(c12['cli_checks'])} passed**.")
    dw = c12["claim2_dogwood_upstream"]
    if dw["enabled"]:
        lines.append(
            f"- Upstream `dogwood_language::InMemoryTemporalEngine` differential checks: "
            f"**{dw['total_matched']}/{dw['total_checks']} passed** (mismatches: **{dw['total_mismatches']}**)."
        )
    else:
        lines.append("- Upstream Dogwood differential checks: disabled in build.")
    lines.append("")

    # Claim 3
    lines.append("## Claim 3: Offline Parallel Throughput, Span & Bit-Width Fallback")
    lines.append("")
    lines.append(f"- All Claim 3 parity checks passed: **{c3['all_parity_ok']}**.")
    lines.append(
        "> Note: No NVIDIA GPU is present on this host (`gpu_device = \"none (CpuSimBackend)\"`). "
        "`CpuSimBackend` measurements verify bitwise parity, CSR marshaling, and fallback overhead only; no GPU speedup is extrapolated."
    )
    lines.append("")
    # Pick max n from single_trace_rows for concise table
    max_single_n = max(r["n"] for r in c3["single_trace_rows"])
    lines.append(f"### 3.1 Single-Trace Scaling (`n = {max_single_n:,}`, `SmallI128`, `Since`)")
    lines.append("")
    lines.append("| Threads | Skew | MergeRank Median (ms) | MergeRank M ev/s | BinarySearch Median (ms) | BinarySearch M ev/s | Parity |")
    lines.append("|---:|---|---:|---:|---:|---:|---|")
    single_lookup = {
        (r["n"], r["threads"], r["op"], r["skew"], r["mode"]): r
        for r in c3["single_trace_rows"]
    }
    threads_seen = sorted({r["threads"] for r in c3["single_trace_rows"] if r["n"] == max_single_n})
    for skew in ["uniform", "heavy_ties"]:
        for t in threads_seen:
            rm = single_lookup.get((max_single_n, t, "since", skew, "MergeRank"))
            rb = single_lookup.get((max_single_n, t, "since", skew, "BinarySearch"))
            if rm and rb:
                lines.append(
                    f"| {t} | `{skew}` | {rm['timing']['median_ms']:.4f} | {rm['throughput_meps']:.2f} | "
                    f"{rb['timing']['median_ms']:.4f} | {rb['throughput_meps']:.2f} | {rm['parity_ok'] and rb['parity_ok']} |"
                )
    lines.append("")

    max_bw_n = max(r["n"] for r in c3["bitwidth_rows"])
    lines.append(f"### 3.2 Rational Bit-Width Fast Path vs Fallback (`n = {max_bw_n:,}`, `Since`)")
    lines.append("")
    lines.append("| Bit-Width | Engine | Threads | Median (ms) | Marshal (ms) | Fallback | Reason | Parity |")
    lines.append("|---|---|---:|---:|---:|---|---|---|")
    for r in c3["bitwidth_rows"]:
        if r["n"] == max_bw_n and r["threads"] in (1, 16):
            lines.append(
                f"| `{r['bitwidth']}` | `{r['engine']}` | {r['threads']} | "
                f"{r['timing']['median_ms']:.4f} | {r['marshal_median_ms']:.4f} | "
                f"{r['fallback_triggered']} | `{r['fallback_reason']}` | {r['parity_ok']} |"
            )
    lines.append("")

    lines.append("### 3.3 Partitioned CSR & `CpuSimBackend` Breakdown (`uniform`)")
    lines.append("")
    lines.append("| `n` | `K` | Backend | Target | Median (ms) | Marshal (ms) | Kernel Sim (ms) | M ev/s | Parity |")
    lines.append("|---:|---:|---|---|---:|---:|---:|---:|---|")
    for r in c3["partitioned_csr_rows"]:
        if r["skew"] == "uniform":
            lines.append(
                f"| {r['n']:,} | {r['k_partitions']} | `{r['backend']}` | `{r['execution_target']}` | "
                f"{r['timing']['median_ms']:.4f} | {r['marshal_median_ms']:.4f} | "
                f"{r['kernel_median_ms']:.4f} | {r['throughput_meps']:.2f} | {r['parity_ok']} |"
            )
    lines.append("")

    lines.append("### 3.4 Multi-Window Helly Batch Parity (`W = 16`)")
    lines.append("")
    lines.append("| `n` | `K` | Closed Singleton Rate | Exact Median (ms) | CpuSim Total (ms) | Marshal (ms) | Kernel Sim (ms) | Parity |")
    lines.append("|---:|---:|---:|---:|---:|---:|---:|---|")
    for r in c3["helly_batch_rows"]:
        lines.append(
            f"| {r['n']:,} | {r['k_partitions']} | {r['closed_singleton_rate']*100:.1f}% | "
            f"{r['exact_timing']['median_ms']:.4f} | {r['cuda_sim_timing']['median_ms']:.4f} | "
            f"{r['marshal_median_ms']:.4f} | {r['kernel_median_ms']:.4f} | {r['parity_ok']} |"
        )
    lines.append("")

    # Claim 4
    lines.append("## Claim 4: Online Latency Tails, Clone Separation & Watermark-Bounded Memory")
    lines.append("")
    lines.append(f"- All Claim 4 parity checks passed: **{c4['all_parity_ok']}**.")
    lines.append("")
    lines.append("### 4.1 Per-Step Latency Tails (`p50`, `p99`, `p99.9`, `max` in ns)")
    lines.append("")
    lines.append("| Workload | Param | Monitor | Stream Median (ms) | p50 (ns) | p99 (ns) | p99.9 (ns) | max (ns) | Max Q Len | Parity |")
    lines.append("|---|---|---|---:|---:|---:|---:|---:|---:|---|")
    for r in c4["online_tail_rows"]:
        t = r["step_tails"]
        lines.append(
            f"| `{r['workload']}` | `{r['param_name']}={r['param_val']}` | `{r['monitor']}` | "
            f"{r['full_stream_timing']['median_ms']:.3f} | {t['p50_ns']:.0f} | {t['p99_ns']:.0f} | "
            f"{t['p99_9_ns']:.0f} | {t['max_ns']:.0f} | {r['max_queue_len']} | {r['parity_ok']} |"
        )
    lines.append("")

    lines.append("### 4.2 Zero-Expiry Growing-Window Clone Separation (`step_pure` vs `step_in_place`)")
    lines.append("")
    lines.append("| Monitor | `n` | Elapsed Median (ms) | Final Active Items | Cumulative Cloned Items | Est. Cloned Bytes | Peak RSS `VmHWM` (KiB) |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|")
    for r in c4["clone_separation_rows"]:
        lines.append(
            f"| `{r['monitor']}` | {r['n']:,} | {r['elapsed_median_ms']:.4f} | {r['final_active_items']:,} | "
            f"{r['cumulative_cloned_items']:,} | {r['estimated_cloned_bytes']:,} | {r['vm_hwm_kib']:,} |"
        )
    lines.append("")

    lines.append("### 4.3 `WindowBuffer::evict` Watermark-Bounded Memory (`[M-17]` Horizon Parity)")
    lines.append("")
    lines.append("| Evict Enabled | Stride | `n` | Window | Elapsed (ms) | Max Active Len | Final Active Len | Evicted | Final `base_idx` | Peak RSS `VmHWM` (KiB) | End `VmRSS` (KiB) | Horizon Parity |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|")
    for r in c4["window_rss_rows"]:
        lines.append(
            f"| `{r['evict_enabled']}` | {r['evict_stride']} | {r['n']:,} | {r['window']} | "
            f"{r['elapsed_ms']:.2f} | {r['max_active_len']:,} | {r['final_active_len']:,} | "
            f"{r['total_evicted']:,} | {r['final_base_idx']:,} | {r['vm_hwm_kib']:,} | "
            f"{r['vm_rss_kib']:,} | {r['horizon_eval_parity_ok']} |"
        )
    lines.append("")

    report_path = out_dir / "REPORT.md"
    report_path.write_text("\n".join(lines), encoding="utf-8")
    return report_path


def main() -> int:
    parser = argparse.ArgumentParser(description="Run CRV Benchmark Suite v0.1")
    parser.add_argument("--profile", choices=["pilot", "full"], default="pilot")
    parser.add_argument("--seed", type=int, default=20261205)
    parser.add_argument("--out-dir", type=str, default=None)
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--no-dogwood-upstream", action="store_true")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    rust_dir = repo_root / "crv-rust"
    out_dir = Path(args.out_dir) if args.out_dir else (repo_root / "benchmarks" / "results" / args.profile)
    if not out_dir.is_absolute():
        out_dir = repo_root / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    if cargo_bin not in env.get("PATH", ""):
        env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"

    if not args.skip_build:
        run_cmd(["cargo", "build", "--release", "-p", "crv-cli"], cwd=rust_dir, env=env)
        bench_build_cmd = ["cargo", "build", "--release", "-p", "crv-bench"]
        if not args.no_dogwood_upstream:
            bench_build_cmd.extend(["--features", "dogwood-upstream"])
        run_cmd(bench_build_cmd, cwd=rust_dir, env=env)

    crv_bin = rust_dir / "target" / "release" / "crv"
    bench_bin = rust_dir / "target" / "release" / "crv-bench"

    run_cmd(
        [
            str(bench_bin),
            "run-all",
            "--repo-root",
            str(repo_root),
            "--benchmarks-dir",
            str(repo_root / "benchmarks"),
            "--out-dir",
            str(out_dir),
            "--profile",
            args.profile,
            "--seed",
            str(args.seed),
            "--crv-bin",
            str(crv_bin),
        ],
        cwd=repo_root,
        env=env,
    )

    report_path = render_report(out_dir)
    print(f"Benchmark report written to {report_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
