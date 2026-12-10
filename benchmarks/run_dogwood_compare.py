#!/usr/bin/env python3
"""Reproducible Dogwood Local Engine vs CRV comparison runner and Markdown report generator."""

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

_BENCH_DIR = str(Path(__file__).resolve().parent)
if _BENCH_DIR not in sys.path:
    sys.path.insert(0, _BENCH_DIR)
from cargo_paths import json_loads_unique, resolve_cargo_target_dir


def run_cmd(cmd, cwd: Path, env=None) -> None:
    print(f"+ {' '.join(cmd)}", flush=True)
    subprocess.run(cmd, cwd=str(cwd), env=env, check=True)


def render_report(out_dir: Path) -> Path:
    data = json_loads_unique((out_dir / "dogwood_compare.json").read_text(encoding="utf-8"))
    prov = data["provenance"]

    lines = []
    lines.append("# Dogwood Local Engine Comparison Report")
    lines.append("")
    lines.append("## Provenance & Engine Versions")
    lines.append("")
    lines.append("| Field | Value |")
    lines.append("|---|---|")
    lines.append(f"| Timestamp (UTC) | `{prov['timestamp_utc']}` |")
    lines.append(f"| Repository Commit | `{prov['git_commit']}` (dirty: `{prov['git_dirty']}`) |")
    if prov.get("source_tree_sha256"):
        src_cnt = prov.get("source_file_count")
        if src_cnt is None:
            src_cnt = prov.get("source_tree_file_count", "?")
        lines.append(f"| Source Tree SHA-256 | `{prov['source_tree_sha256']}` (`{src_cnt}` files) |")
    lines.append(f"| `dogwood-language` | `{data['dogwood_language_version']}` |")
    lines.append(
        f"| `dogwood-local-engine` | `{data['dogwood_local_engine_version']}` (`{data['dogwood_local_engine_git_rev']}`) |"
    )
    lines.append(f"| Rust Toolchain | `{prov['rustc_version']}` |")
    lines.append(f"| CPU | `{prov['cpu_model']}` ({prov['cpu_logical_cores']} logical cores) |")
    lines.append(f"| Host RAM | `{prov['host_ram_kib'] / (1024 * 1024):.2f} GiB` |")
    lines.append(f"| PRNG Seed | `{prov['prng_seed']}` |")
    lines.append(f"| Overall Verdict Parity | `{data['all_passed']}` |")
    lines.append("")
    for cmd in prov["cli_invocations"]:
        lines.append(f"- Invocation: `{cmd}`")
    lines.append("")

    # Suite A: Parity
    lines.append("## Suite A: 3-Way Correctness & Differential Parity (`InMemory` vs `Local` vs `CRV-Dogwood`)")
    lines.append("")
    lines.append("| Case ID | Partitioned | Steps | `InMemory == Local` | `InMemory == CRV` | Local Incremental Leaves | Passed |")
    lines.append("|---|---|---:|---:|---:|---:|---|")
    for r in data["parity_rows"]:
        lines.append(
            f"| `{r['id']}` | `{r['partition_enabled']}` | {r['steps_checked']} | "
            f"{r['in_memory_vs_local_matched']}/{r['steps_checked']} | "
            f"{r['in_memory_vs_crv_matched']}/{r['steps_checked']} | "
            f"{r['local_incremental_leaves']} | `{r['all_matched']}` |"
        )
    lines.append("")

    # Suite B1: Streaming TemporalEngine & CRV comparison
    lines.append("## Suite B1: Streaming Temporal Fragment Performance (`formerly` & `since`)")
    lines.append("")
    lines.append(
        "> Every `(workload, K, n)` row verifies `0 < true_count < decision_count` and bitwise verdict identity across all engines. "
        "`in_memory_engine` and `crv_dogwood_engine` are omitted at `n = 50,000` when `K < 256` due to $\\Theta(n^2/K)$ scan complexity."
    )
    lines.append("")
    lines.append(
        "| Workload | `K` | `n` | Engine | Layer | Obs (ms) | Eval (ms) | Total Median (ms) | IQR (ms) | Throughput (ev/s) | p50 (us) | p99 (us) | max (us) | Parity |"
    )
    lines.append(
        "|---|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|"
    )
    for r in data["streaming_rows"]:
        lines.append(
            f"| `{r['workload']}` | {r['k_partitions']} | {r['n']:,} | `{r['engine']}` | `{r['layer']}` | "
            f"{r['observe_median_ms']:.3f} | {r['evaluate_median_ms']:.3f} | "
            f"{r['median_ms']:.3f} | {r['iqr_ms']:.3f} | {r['events_per_sec']:,.0f} | "
            f"{r['p50_us']:.2f} | {r['p99_us']:.2f} | {r['max_us']:.2f} | `{r['parity_ok']}` |"
        )
    lines.append("")

    # Speedup summary table from Suite B1
    stream_map = {
        (r["workload"], r["k_partitions"], r["n"], r["engine"]): r
        for r in data["streaming_rows"]
    }
    lines.append("### Suite B1 Speedup Summary")
    lines.append("")
    lines.append("| Workload | `K` | `n` | `InMemory / Local` | `Local / CRV-SingleAnchor(Event)` | `Local / CRV-Parallel-16T` |")
    lines.append("|---|---:|---:|---:|---:|---:|")
    seen_pts = sorted({(r["workload"], r["k_partitions"], r["n"]) for r in data["streaming_rows"]})
    for w, k, n in seen_pts:
        rm = stream_map.get((w, k, n, "in_memory_engine"))
        rl = stream_map.get((w, k, n, "local_engine"))
        rc_ev = stream_map.get((w, k, n, "crv_single_anchor_on_events"))
        rc_par = stream_map.get((w, k, n, "crv_parallel_since_16t"))
        if not rl:
            continue
        sp_ml = f"{rm['median_ms'] / rl['median_ms']:.2f}x" if rm and rl["median_ms"] > 0 else "-"
        sp_lc = f"{rl['median_ms'] / rc_ev['median_ms']:.2f}x" if rc_ev and rc_ev["median_ms"] > 0 else "-"
        sp_lp = f"{rl['median_ms'] / rc_par['median_ms']:.2f}x" if rc_par and rc_par["median_ms"] > 0 else "-"
        lines.append(f"| `{w}` | {k} | {n:,} | {sp_ml} | {sp_lc} | {sp_lp} |")
    lines.append("")

    # Suite B2: End-to-End Authorizer::submit overhead
    lines.append("## Suite B2: End-to-End `Authorizer::submit` Overhead (`n = 5,000`)")
    lines.append("")
    lines.append("| Workload | `K` | `n` | Engine | Median (ms) | IQR (ms) | Throughput (ev/s) | p50 (us) | p99 (us) | max (us) | Parity |")
    lines.append("|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---|")
    for r in data["authorizer_rows"]:
        lines.append(
            f"| `{r['workload']}` | {r['k_partitions']} | {r['n']:,} | `{r['engine']}` | "
            f"{r['median_ms']:.3f} | {r['iqr_ms']:.3f} | {r['events_per_sec']:,.0f} | "
            f"{r['p50_us']:.2f} | {r['p99_us']:.2f} | {r['max_us']:.2f} | `{r['parity_ok']}` |"
        )
    lines.append("")

    # Suite C: Correlated & Aggregate
    lines.append("## Suite C: Correlated & Aggregate Dogwood Workloads (`K = 64` keys)")
    lines.append("")
    lines.append(
        "| Workload | `K` | `n` | Engine | Obs (ms) | Eval (ms) | Total Median (ms) | IQR (ms) | Throughput (ev/s) | p99 (us) | Memo Hits / Misses | Parity |"
    )
    lines.append(
        "|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---|---|"
    )
    for r in data["correlated_rows"]:
        memo_str = "-"
        if r["agg_memo_hits"] is not None and r["agg_memo_misses"] is not None:
            memo_str = f"{r['agg_memo_hits']} / {r['agg_memo_misses']}"
        lines.append(
            f"| `{r['workload']}` | {r['k_keys']} | {r['n']:,} | `{r['engine']}` | "
            f"{r['observe_median_ms']:.3f} | {r['evaluate_median_ms']:.3f} | "
            f"{r['median_ms']:.3f} | {r['iqr_ms']:.3f} | {r['events_per_sec']:,.0f} | "
            f"{r['p99_us']:.2f} | {memo_str} | `{r['parity_ok']}` |"
        )
    lines.append("")

    # Suite D: Durable persistence overhead
    lines.append("## Suite D: `DurableTemporalEngine` (`redb`) Durability Overhead (`formerly_unpinned`)")
    lines.append("")
    lines.append("| Workload | `n` | Engine | Mode | Median (ms) | IQR (ms) | Throughput (ev/s) | p50 (us) | p99 (us) | max (us) | Parity |")
    lines.append("|---|---:|---|---|---:|---:|---:|---:|---:|---:|---|")
    for r in data["durable_rows"]:
        lines.append(
            f"| `{r['workload']}` | {r['n']:,} | `{r['engine']}` | `{r['durability_mode']}` | "
            f"{r['median_ms']:.3f} | {r['iqr_ms']:.3f} | {r['events_per_sec']:,.1f} | "
            f"{r['p50_us']:.2f} | {r['p99_us']:.2f} | {r['max_us']:.2f} | `{r['parity_ok']}` |"
        )
    lines.append("")

    # Suite E: Isolated RSS
    lines.append("## Suite E: Isolated Peak RSS (`VmHWM`) Comparison (`n = 20,000, W = 100s`, 128B Payload)")
    lines.append("")
    lines.append("| Engine | `n` | `W` | Elapsed (ms) | Decisions (`true`/`total`) | `VmRSS` (KiB) | `VmHWM` (KiB) | Parity |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---|")
    for r in data["rss_rows"]:
        lines.append(
            f"| `{r['engine']}` | {r['n']:,} | {r['window']} | {r['elapsed_ms']:.2f} | "
            f"{r['true_count']}/{r['decision_count']} | {r['vm_rss_kib']:,} | {r['vm_hwm_kib']:,} | `{r['parity_ok']}` |"
        )
    lines.append("")

    lines.append("## Architectural & Fairness Notes")
    lines.append("")
    lines.append(
        "- `crv_dogwood::DogwoodTemporalEngine` currently wraps `TemporalAdapter`'s verified reverse-scan reference semantics evaluator; "
        "its quadratic cost reflects the non-incremental semantics bridge prior to wiring `crv-parallel`."
    )
    lines.append(
        "- `crv_single_anchor_on_events`, `crv_since_queue_core`, `crv_single_anchor_core`, and `crv_parallel_since_16t` "
        "evaluate the exact shared bounded-window temporal fragment (`formerly` / `since`) without full Cedar request authorization or relational joins/aggregates."
    )
    lines.append(
        "- `LocalTemporalEngine` (`dogwood-local-engine v1.2.0`) compiles Dogwood leaves into incremental monitors with per-pin sharding, stale-shard sweeps, "
        "decision leaf slicing, and aggregate memoization, and can pair with `DurableTemporalEngine` (`redb`) for crash-consistent persistence."
    )
    lines.append("")

    report_path = out_dir / "REPORT.md"
    report_path.write_text("\n".join(lines), encoding="utf-8")
    return report_path


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Dogwood Local Engine vs CRV comparison experiment.")
    parser.add_argument("--seed", type=int, default=20261205, help="Deterministic PRNG seed")
    parser.add_argument("--out-dir", type=Path, default=None, help="Output directory")
    parser.add_argument("--skip-build", action="store_true", help="Skip cargo release build")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    crv_rust = repo_root / "crv-rust"
    out_dir = args.out_dir if args.out_dir is not None else (repo_root / "benchmarks" / "results" / "dogwood_compare")
    out_dir.mkdir(parents=True, exist_ok=True)

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"

    if not args.skip_build:
        run_cmd(
            ["cargo", "build", "--release", "-p", "crv-bench", "--features", "dogwood-local"],
            cwd=crv_rust,
            env=env,
        )

    bench_bin = resolve_cargo_target_dir(crv_rust, env) / "release" / "crv-bench"
    run_cmd(
        [
            str(bench_bin),
            "dogwood-compare",
            "--repo-root",
            str(repo_root),
            "--out-dir",
            str(out_dir),
            "--seed",
            str(args.seed),
        ],
        cwd=repo_root,
        env=env,
    )

    report = render_report(out_dir)
    print(f"Wrote report to {report}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
