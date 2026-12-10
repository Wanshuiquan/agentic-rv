#!/usr/bin/env -S python3 -sB
"""Round 21 regressions for benchmark datasets, evaluation runner, plotting, and provenance."""

import csv
import io
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict, List, Optional
from unittest import mock

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

_BENCH_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _BENCH_DIR.parent
if str(_BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(_BENCH_DIR))

import cargo_paths
import plot_cpu16t_vs_t4
import plot_paper_figures
import prepare_datasets
import run_benchmarks
import run_paper_eval


def _write_minimal_source_tree(root: Path) -> None:
    (root / "crv-rust" / "crates" / "crv-demo" / "src").mkdir(parents=True, exist_ok=True)
    (root / "crv-rust" / "crates" / "crv-demo" / "Cargo.toml").write_text("[package]\nname='demo'\n", encoding="utf-8")
    (root / "crv-rust" / "crates" / "crv-demo" / "src" / "lib.rs").write_text("pub fn demo() -> i32 { 1 }\n", encoding="utf-8")
    (root / "crv-rust" / "crates" / "crv-demo" / "src" / "kernel.cu").write_text("// cu\n", encoding="utf-8")
    (root / "crv-rust" / "crates" / "crv-demo" / "src" / "abi.h").write_text("// h\n", encoding="utf-8")
    (root / "crv-rust" / "Cargo.toml").write_text("[workspace]\nmembers=[]\n", encoding="utf-8")
    (root / "crv-rust" / "crates" / "crv-demo" / "target" / "debug").mkdir(parents=True, exist_ok=True)
    (root / "crv-rust" / "crates" / "crv-demo" / "target" / "debug" / "ignored.rs").write_text("// skip\n", encoding="utf-8")
    (root / "benchmarks" / "nested").mkdir(parents=True, exist_ok=True)
    (root / "benchmarks" / "helper.py").write_text("x = 1\n", encoding="utf-8")
    (root / "benchmarks" / "nested" / "ignored.py").write_text("y = 2\n", encoding="utf-8")


def _write_csr_and_suite2_grid(
    colab_dir: Path,
    local_dir: Path,
    *,
    drop_csr_key: Optional[tuple] = None,
    drop_csr_alg: Optional[str] = None,
    tamper_csr_meps: bool = False,
    tamper_suite2_meps: bool = False,
    violate_suite2_additivity: bool = False,
    violate_h2d_warm_additivity: bool = False,
    drop_suite2_row: bool = False,
) -> None:
    c_claim3 = colab_dir / "claim3_pilot"
    c_s2 = colab_dir / "suite2_gpu"
    c_claim3.mkdir(parents=True, exist_ok=True)
    c_s2.mkdir(parents=True, exist_ok=True)
    local_dir.mkdir(parents=True, exist_ok=True)

    c_prov = json.dumps({
        "timestamp_utc": "2026-12-10T07:00:00Z",
        "git_commit": "abc12345",
        "cpu_model": "Intel(R) Xeon(R) CPU @ 2.00GHz",
        "gpu_device": "Tesla T4",
        "source_tree_sha256": "11" * 32,
    }, separators=(",", ":"))
    l_prov = json.dumps({
        "timestamp_utc": "2026-12-10T07:00:00Z",
        "git_commit": "abc12345",
        "cpu_model": "AMD Ryzen 9 5950X 16-Core Processor",
        "gpu_device": "none (CpuSimBackend)",
        "source_tree_sha256": "11" * 32,
    }, separators=(",", ":"))

    csr_header = [
        "n", "k_partitions", "skew", "backend", "execution_target",
        "median_ms", "iqr_ms", "marshal_median_ms", "dispatch_median_ms",
        "h2d_ms", "kernel_median_ms", "d2h_ms", "fallback_triggered",
        "fallback_reason", "throughput_meps", "parity_ok",
    ]
    c_rows: List[List[Any]] = []
    l_rows: List[List[Any]] = []
    for (n, k) in sorted(plot_cpu16t_vs_t4.EXPECTED_CSR_KEYS):
        if drop_csr_key == (n, k):
            continue
        for backend in plot_cpu16t_vs_t4.EXPECTED_CSR_ALGORITHMS:
            if backend.startswith("cpu_"):
                med = 5.0
                meps = n / (med * 1000.0)
                if tamper_csr_meps and backend == "cpu_rayon16_bsearch" and k == 1:
                    meps = 123456.0
                row = [n, k, "uniform", backend, "CPU-Rayon-16T", med, 0.1, 0.0, 0.0, "null", "null", "null", "false", "none", f"{meps:.4f}", "true"]
                l_rows.append(row)
                if not (drop_csr_alg == backend and k == 1):
                    c_rows.append(row)
            else:
                if drop_csr_alg == backend and k == 1:
                    continue
                marshal = 4.0
                h2d, kern, d2h = 0.3, 0.2, 0.05
                dispatch = 1.5
                med = 7.0
                meps = 123456.0 if (tamper_csr_meps and backend == "cuda_hw_bsearch" and k == 1) else (n / (med * 1000.0))
                c_rows.append([n, k, "uniform", backend, "CudaHardware(Tesla T4)", med, 0.1, marshal, dispatch, h2d, kern, d2h, "false", "none", f"{meps:.4f}", "true"])

    with (c_claim3 / "claim3_partitioned_csr.csv").open("w", encoding="utf-8", newline="") as f:
        f.write(f"# provenance: {c_prov}\n")
        w = csv.writer(f)
        w.writerow(csr_header)
        w.writerows(c_rows)

    (local_dir / "claim3_partitioned_csr.csv").write_text("", encoding="utf-8")
    with (local_dir / "claim3_partitioned_csr.csv").open("w", encoding="utf-8", newline="") as f:
        f.write(f"# provenance: {l_prov}\n")
        w = csv.writer(f)
        w.writerow(csr_header)
        w.writerows(l_rows)

    s2_header = [
        "workload", "n", "k_segments", "window_size", "cpu_model", "rayon_threads", "gpu_device",
        "cpu_1t_ms", "cpu_rayon_ms", "gpu_marshal_ms", "gpu_ffi_e2e_ms", "gpu_total_e2e_ms",
        "gpu_h2d_ms", "gpu_kernel_ms", "gpu_d2h_ms", "gpu_stream_warm_ms",
        "cpu_1t_meps", "cpu_rayon_meps", "gpu_ffi_meps", "gpu_total_meps", "gpu_stream_warm_meps",
        "speedup_gpu_ffi_vs_1t", "speedup_gpu_ffi_vs_rayon", "speedup_gpu_total_vs_1t", "speedup_gpu_total_vs_rayon",
        "fallback_triggered", "parity_mismatch",
    ]
    t4_s2_rows: List[List[Any]] = []
    ryzen_s2_rows: List[List[Any]] = []
    sorted_s2 = sorted(plot_cpu16t_vs_t4.EXPECTED_SUITE2_KEYS)
    for idx, (workload, n, k, wsize) in enumerate(sorted_s2):
        if drop_suite2_row and idx == 0:
            continue
        c1 = 10.0
        c16 = 2.0
        c1_meps = n / (c1 * 1000.0)
        c16_meps = n / (c16 * 1000.0)

        l_mar, l_tot = 1.0, 3.0
        l_tot_meps = n / (l_tot * 1000.0)
        ryzen_s2_rows.append([
            workload, n, k, wsize, "AMD Ryzen 9 5950X 16-Core Processor", 16, "none (CpuSimBackend)",
            c1, c16, l_mar, "NA", l_tot, "NA", "NA", "NA", "NA",
            f"{c1_meps:.4f}", f"{c16_meps:.4f}", "NA", f"{l_tot_meps:.4f}", "NA",
            "NA", "NA", f"{c1 / l_tot:.4f}", f"{c16 / l_tot:.4f}", "false", 0,
        ])

        mar = 2.0
        h2d, kern, d2h = (1.5, 0.2, 0.1) if (violate_h2d_warm_additivity and idx == 0) else (0.3, 0.2, 0.1)
        warm = 0.6
        ffi = 1.2
        tot = 2.5 if (violate_suite2_additivity and idx == 0) else 3.8
        ffi_meps = 123456.0 if (tamper_suite2_meps and idx == 0) else (n / (ffi * 1000.0))
        tot_meps = n / (tot * 1000.0)
        warm_meps = n / (warm * 1000.0)
        t4_s2_rows.append([
            workload, n, k, wsize, "Intel(R) Xeon(R) CPU @ 2.00GHz", 2, "Tesla T4",
            c1, c16, mar, ffi, tot, h2d, kern, d2h, warm,
            f"{c1_meps:.4f}", f"{c16_meps:.4f}", f"{ffi_meps:.4f}", f"{tot_meps:.4f}", f"{warm_meps:.4f}",
            f"{c1 / ffi:.4f}", f"{c16 / ffi:.4f}", f"{c1 / tot:.4f}", f"{c16 / tot:.4f}", "false", 0,
        ])

    with (c_s2 / "suite2_gpu_vs_cpu.csv").open("w", encoding="utf-8", newline="") as f:
        f.write(f"# provenance: {c_prov}\n")
        w = csv.writer(f)
        w.writerow(s2_header)
        w.writerows(t4_s2_rows)

    with (local_dir / "suite2_gpu_vs_cpu.csv").open("w", encoding="utf-8", newline="") as f:
        f.write(f"# provenance: {l_prov}\n")
        w = csv.writer(f)
        w.writerow(s2_header)
        w.writerows(ryzen_s2_rows)


class Round21RegressionTests(unittest.TestCase):
    def test_shared_csv_provenance_and_source_tree_sha256(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_minimal_source_tree(root)

            sha1, cnt1 = cargo_paths.compute_source_tree_sha256(root)
            self.assertEqual(len(sha1), 64)
            # 4 files under crates/crv-demo + 1 direct child benchmarks/helper.py = 5
            self.assertEqual(cnt1, 5)

            # Top-level crv-rust/Cargo.toml and nested benchmarks/*.py must NOT alter digest.
            (root / "crv-rust" / "Cargo.toml").write_text("[workspace]\nmembers=['changed']\n", encoding="utf-8")
            (root / "benchmarks" / "nested" / "ignored.py").write_text("y = 999\n", encoding="utf-8")
            sha2, cnt2 = cargo_paths.compute_source_tree_sha256(root)
            self.assertEqual((sha2, cnt2), (sha1, cnt1))

            # Modifying a crate Rust source changes digest.
            (root / "crv-rust" / "crates" / "crv-demo" / "src" / "lib.rs").write_text("pub fn demo() -> i32 { 2 }\n", encoding="utf-8")
            sha3, cnt3 = cargo_paths.compute_source_tree_sha256(root)
            self.assertNotEqual(sha3, sha1)
            self.assertEqual(cnt3, cnt1)

            # Modifying top-level benchmarks/*.py changes digest.
            (root / "benchmarks" / "helper.py").write_text("x = 2\n", encoding="utf-8")
            sha4, _ = cargo_paths.compute_source_tree_sha256(root)
            self.assertNotEqual(sha4, sha3)

            # Shared CSV provenance parser extracts JSON and filters # comments.
            csv_p = root / "sample.csv"
            csv_p.write_text(
                '# provenance: {"gpu_device":"Tesla T4","source_tree_sha256":"abcd"}\n'
                "# another comment\n"
                "a,b\n"
                "1,2\n",
                encoding="utf-8",
            )
            rows, prov = cargo_paths.read_csv_with_provenance(csv_p)
            self.assertEqual(prov, {"gpu_device": "Tesla T4", "source_tree_sha256": "abcd"})
            self.assertEqual(rows, [{"a": "1", "b": "2"}])
            self.assertEqual(list(cargo_paths.iter_csv_rows(csv_p)), [{"a": "1", "b": "2"}])

    def test_prepare_datasets_rejects_swapped_ids_and_generator_tamper(self) -> None:
        manifest_src = _REPO_ROOT / "benchmarks" / "traces" / "DATASET_MANIFEST.json"
        with tempfile.TemporaryDirectory() as td:
            fake_root = Path(td)
            (fake_root / "benchmarks" / "traces").mkdir(parents=True)
            (fake_root / "benchmarks" / "policies").symlink_to(_REPO_ROOT / "benchmarks" / "policies")
            for sub in ("micro", "suite1", "suite2", "suite2_scale", "rq4"):
                (fake_root / "benchmarks" / "traces" / sub).symlink_to(_REPO_ROOT / "benchmarks" / "traces" / sub)

            manifest = json.loads(manifest_src.read_text(encoding="utf-8"))
            # Swap IDs between P1.1-10k and P1.2-10k while leaving sha256/trace_file untouched.
            by_id = {d["id"]: d for d in manifest["datasets"]}
            by_id["P1.1-10k"]["id"], by_id["P1.2-10k"]["id"] = "P1.2-10k", "P1.1-10k"
            (fake_root / "benchmarks" / "traces" / "DATASET_MANIFEST.json").write_text(
                json.dumps(manifest, indent=2), encoding="utf-8"
            )
            with mock.patch("sys.stderr", new=io.StringIO()):
                self.assertEqual(prepare_datasets.verify_manifest(fake_root), 1)

            # Also swap two static micro entries entirely (their ids vs trace_file) -> caught by expected_by_id!
            manifest2 = json.loads(manifest_src.read_text(encoding="utf-8"))
            m_items = [d for d in manifest2["datasets"] if d["id"].startswith("micro/")]
            self.assertGreaterEqual(len(m_items), 2)
            m_items[0]["id"], m_items[1]["id"] = m_items[1]["id"], m_items[0]["id"]
            (fake_root / "benchmarks" / "traces" / "DATASET_MANIFEST.json").write_text(
                json.dumps(manifest2, indent=2), encoding="utf-8"
            )
            with mock.patch("sys.stderr", new=io.StringIO()):
                self.assertEqual(prepare_datasets.verify_manifest(fake_root), 1)

    def test_run_paper_eval_rq0_gate_validates_cached_json(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            gate_path = out_dir / "rq0_sanity_gate.json"
            target_dir = Path(td) / "target"

            bad_cases = [
                {"micro_parity": {"cases": 30, "points": 64, "parity_mismatch": 1}, "suite2_parity": {"cases": 4, "points": 25, "parity_mismatch": 0}},
                {"micro_parity": {"cases": 0, "points": 64, "parity_mismatch": 0}, "suite2_parity": {"cases": 4, "points": 25, "parity_mismatch": 0}},
                {"micro_parity": {"cases": 30, "points": 64, "parity_mismatch": 0, "passed": False}, "suite2_parity": {"cases": 4, "points": 25, "parity_mismatch": 0}},
                {"micro_parity": {"cases": 30, "points": 64, "parity_mismatch": 0}},
            ]
            for payload in bad_cases:
                gate_path.write_text(json.dumps(payload), encoding="utf-8")
                with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": str(target_dir)}), \
                     mock.patch.object(sys, "argv", ["run_paper_eval.py", "--rq", "0", "--skip-existing", "--skip-build", "--no-plot", "--out-dir", str(out_dir)]):
                    with self.assertRaises(RuntimeError):
                        run_paper_eval.main()

            good = {
                "micro_parity": {"cases": 30, "points": 64, "parity_mismatch": 0, "passed": True},
                "suite2_parity": {"cases": 4, "points": 25, "parity_mismatch": 0, "passed": True},
            }
            gate_path.write_text(json.dumps(good), encoding="utf-8")
            with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": str(target_dir)}), \
                 mock.patch.object(sys, "argv", ["run_paper_eval.py", "--rq", "0", "--skip-existing", "--skip-build", "--no-plot", "--out-dir", str(out_dir)]):
                self.assertEqual(run_paper_eval.main(), 0)

    def test_run_paper_eval_preserves_t4_provenance_and_records_rq1_source(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "t4_run"
            out_dir.mkdir(parents=True)
            target_dir = Path(td) / "target"

            orig_prov = {
                "timestamp_utc": "2026-12-10T06:18:00Z",
                "git_commit": "f73f73ce67fd897fee4fe167c7a2e434a2396e46",
                "git_dirty": False,
                "source_tree_sha256": "aa" * 32,
                "source_tree_file_count": 42,
                "cpu_model": "Intel(R) Xeon(R) CPU @ 2.00GHz",
                "cpu_logical_cores": 2,
                "host_ram_kib": 13286932,
                "host_ram_gib": 12.67,
                "gpu_device": "Tesla T4 (cuda_mode=hw)",
                "rustc_version": "rustc 1.100.1",
                "z3_version": "unavailable",
                "lean_toolchain": "unknown",
                "python_version": "3.12.0",
                "profile": "pilot",
                "rq": "3",
                "cuda_mode": "hw",
                "commands": ["/content/crv-smt-baseline bench-rq3 --cuda-mode hw"],
                "artifacts": {},
            }
            (out_dir / "provenance.json").write_text(json.dumps(orig_prov), encoding="utf-8")
            (out_dir / "rq3_throughput.csv").write_text(
                "benchmark,backend,tenants,observed_tenants,total_events,elapsed_ms,kernel_ms,h2d_ms,d2h_ms,throughput_m_ev_s,kernel_throughput_m_ev_s,verdict_parity,gpu_device\n"
                "multitenant_since,cuda-hw,100,100,1000,10.0,2.0,0.5,0.1,0.1000,0.5000,ok,Tesla T4\n",
                encoding="utf-8",
            )
            (out_dir / "rq3_memory.csv").write_text(
                "engine,tenants,observed_tenants,events_per_tenant,process_peak_hwm_mib,verdict_parity,status\n"
                "agentic-rv-csr,100,100,10,12.5,ok,ok\n",
                encoding="utf-8",
            )

            with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": str(target_dir)}), \
                 mock.patch.object(sys, "argv", ["run_paper_eval.py", "--rq", "3", "--cuda-mode", "hw", "--skip-existing", "--skip-build", "--no-plot", "--out-dir", str(out_dir)]):
                self.assertEqual(run_paper_eval.main(), 0)

            updated = json.loads((out_dir / "provenance.json").read_text(encoding="utf-8"))
            self.assertEqual(updated["gpu_device"], "Tesla T4 (cuda_mode=hw)")
            self.assertEqual(updated["cpu_model"], "Intel(R) Xeon(R) CPU @ 2.00GHz")
            self.assertEqual(updated["source_tree_sha256"], "aa" * 32)
            self.assertEqual(updated["commands"], ["/content/crv-smt-baseline bench-rq3 --cuda-mode hw"])
            self.assertEqual(updated["reused_rqs"], ["3"])
            self.assertEqual(updated["executed_rqs"], [])
            self.assertEqual(len(updated["reuse_checks"]), 1)
            self.assertEqual(updated["last_reused_by"]["rq"], "3")
            self.assertEqual(updated["artifacts"]["rq3_throughput.csv"]["producer"]["gpu_device"], "Tesla T4 (cuda_mode=hw)")

            # Test run_rq1 reusing cached dogwood_compare preserves provenance & source_tree_sha256.
            dw_root = Path(td) / "dw_repo"
            _write_minimal_source_tree(dw_root)
            dw_dir = dw_root / "benchmarks" / "results" / "dogwood_compare"
            dw_dir.mkdir(parents=True)
            dw_commit = "d" * 40
            dw_prov = {
                "git_commit": dw_commit,
                "cpu_model": "Ryzen-DW",
                "source_tree_sha256": "bb" * 32,
                "source_file_count": 5,
            }
            (dw_dir / "dogwood_streaming.csv").write_text(
                f"# provenance: {json.dumps(dw_prov)}\n"
                "workload,k_partitions,n,engine,layer,observe_median_ms,evaluate_median_ms,median_ms,iqr_ms,events_per_sec,decision_count,true_count,p50_us,p99_us,max_us,incremental_leaves,parity_ok\n"
                "formerly_unpinned,1,1000,local_engine,temporal_engine,0.5,0.5,1.0,0.01,1000000.0,950,500,1.0,2.0,3.0,1,true\n",
                encoding="utf-8",
            )
            (dw_dir / "dogwood_correlated.csv").write_text(
                f"# provenance: {json.dumps(dw_prov)}\n"
                "workload,k_keys,n,engine,observe_median_ms,evaluate_median_ms,median_ms,iqr_ms,events_per_sec,decision_count,true_count,p50_us,p99_us,max_us,incremental_leaves,agg_memo_hits,agg_memo_misses,parity_ok\n"
                "formerly_ctx_correlated,64,1000,local_engine,0.5,0.5,1.0,0.01,1000000.0,666,231,1.0,2.0,3.0,1,0,0,true\n",
                encoding="utf-8",
            )
            (dw_dir / "dogwood_durable.csv").write_text(
                f"# provenance: {json.dumps(dw_prov)}\n"
                "workload,n,engine,durability_mode,median_ms,iqr_ms,events_per_sec,decision_count,true_count,p50_us,p99_us,max_us,parity_ok\n"
                "formerly_unpinned,200,local_authorizer_mem,InMemory,6.0,0.1,33333.3,190,127,30.0,40.0,45.0,true\n",
                encoding="utf-8",
            )
            (dw_dir / "dogwood_rss.csv").write_text(
                f"# provenance: {json.dumps(dw_prov)}\n"
                "engine,n,window,elapsed_ms,decision_count,true_count,vm_rss_kib,vm_hwm_kib,parity_ok\n"
                "in-memory,20000,100,140.0,17844,13820,90000,98000,true\n"
                "local,20000,100,44.0,17844,13820,13000,13836,true\n"
                "crv-dogwood,20000,100,26.0,17844,13820,19000,21732,true\n"
                "crv-window-evict,20000,100,10.0,17844,13820,8000,8192,true\n",
                encoding="utf-8",
            )
            (dw_dir / "dogwood_parity.csv").write_text(
                f"# provenance: {json.dumps(dw_prov)}\n"
                "id,partition_enabled,steps_checked,in_memory_vs_local_matched,in_memory_vs_crv_matched,local_incremental_leaves,all_matched\n"
                "P1.1-pinned,true,3,3,3,2,true\n",
                encoding="utf-8",
            )
            (dw_dir / "dogwood_compare.json").write_text(
                json.dumps({
                    "provenance": dw_prov,
                    "all_passed": True,
                    "parity_rows": [{"id": "P1.1-pinned", "all_matched": True}],
                    "streaming_rows": [{"workload": "formerly_unpinned", "parity_ok": True}],
                    "authorizer_rows": [{"workload": "formerly_unpinned", "parity_ok": True}],
                    "correlated_rows": [{"workload": "formerly_ctx_correlated", "parity_ok": True}],
                    "durable_rows": [{"workload": "formerly_unpinned", "parity_ok": True}],
                    "rss_rows": [{"engine": "crv-window-evict", "parity_ok": True}],
                }),
                encoding="utf-8",
            )
            rq1_out = Path(td) / "rq1_out"
            rq1_out.mkdir()
            rq1_meta = run_paper_eval.run_rq1(dw_root, rq1_out, {}, True, [])
            self.assertTrue(rq1_meta["reused_dogwood_compare"])
            self.assertEqual(rq1_meta["dogwood_compare_provenance"]["git_commit"], dw_commit)
            _, rq1_inline = cargo_paths.read_csv_with_provenance(rq1_out / "rq1_dogwood_suite1.csv")
            self.assertIsNotNone(rq1_inline)
            self.assertEqual(rq1_inline["git_commit"], dw_commit)
            self.assertEqual(rq1_inline["source_tree_sha256"], "bb" * 32)
            self.assertIn("runner_source_tree_sha256", rq1_inline)

    def test_plot_cpu16t_vs_t4_validations_panel_d_and_outputs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)

            # 1. Missing CSR key row rejected under strict default mode
            c1, l1 = base / "bad_grid_c", base / "bad_grid_l"
            _write_csr_and_suite2_grid(c1, l1, drop_csr_key=(50_000, 1024))
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4.build_merged_csr(c1, l1, allow_custom_grid=False)
            # Explicit --allow-custom-grid opt-in permits valid subset
            df_sub, _ = plot_cpu16t_vs_t4.build_merged_csr(c1, l1, allow_custom_grid=True)
            self.assertEqual(len(df_sub), 3)

            # 2. Missing CSR algorithm rejected
            c2, l2 = base / "bad_alg_c", base / "bad_alg_l"
            _write_csr_and_suite2_grid(c2, l2, drop_csr_alg="cuda_hw_merge")
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4.build_merged_csr(c2, l2, allow_custom_grid=False)

            # 3. Tampered throughput 123456 rejected (CSR and Suite II)
            c3, l3 = base / "tamper_csr_c", base / "tamper_csr_l"
            _write_csr_and_suite2_grid(c3, l3, tamper_csr_meps=True)
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4.build_merged_csr(c3, l3)

            c4, l4 = base / "tamper_s2_c", base / "tamper_s2_l"
            _write_csr_and_suite2_grid(c4, l4, tamper_suite2_meps=True)
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4.build_merged_suite2(c4, l4)

            # 4. Additivity violations rejected
            c5, l5 = base / "add_s2_c", base / "add_s2_l"
            _write_csr_and_suite2_grid(c5, l5, violate_suite2_additivity=True)
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4.build_merged_suite2(c5, l5)

            c6, l6 = base / "warm_s2_c", base / "warm_s2_l"
            _write_csr_and_suite2_grid(c6, l6, violate_h2d_warm_additivity=True)
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4.build_merged_suite2(c6, l6)

            # 5. Full valid run: Panel (d) 6-component conservation, PDF no CreationDate, SUMMARY no /home or /tmp paths
            vc, vl, vo = base / "valid_c", base / "valid_l", base / "valid_out"
            _write_csr_and_suite2_grid(vc, vl)
            vo.mkdir()
            csr_df, csr_meta = plot_cpu16t_vs_t4.build_merged_csr(vc, vl)
            s2_df, s2_meta = plot_cpu16t_vs_t4.build_merged_suite2(vc, vl)

            parts_s2, tot_s2 = plot_cpu16t_vs_t4.compute_panel_d_breakdown(s2_df.iloc[-1].to_dict())
            self.assertEqual([lbl for lbl, _ in parts_s2], [lbl for lbl, _ in plot_cpu16t_vs_t4.PANEL_D_SEGMENTS])
            self.assertAlmostEqual(sum(val for _, val in parts_s2), tot_s2, places=9)

            parts_csr, tot_csr = plot_cpu16t_vs_t4.compute_panel_d_breakdown(csr_df.iloc[-1].to_dict())
            self.assertAlmostEqual(sum(val for _, val in parts_csr), tot_csr, places=9)

            plot_cpu16t_vs_t4.plot_comparison(csr_df, s2_df, vo)
            plot_cpu16t_vs_t4.write_summary(csr_df, s2_df, vo, meta={**csr_meta, **s2_meta}, repo_root=base)
            # Also verify with repo_root different from base to simulate repo vs out_dir relative paths
            plot_cpu16t_vs_t4.write_summary(csr_df, s2_df, vo, meta={**csr_meta, **s2_meta}, repo_root=_REPO_ROOT)

            pdf_bytes = (vo / "fig_ryzen16t_vs_t4_comparison.pdf").read_bytes()
            self.assertNotIn(b"/CreationDate", pdf_bytes)

            summary_txt = (vo / "SUMMARY.md").read_text(encoding="utf-8")
            self.assertNotIn("/home/", summary_txt)
            self.assertNotIn("/tmp/", summary_txt)
            self.assertIn("../valid_c/claim3_pilot/claim3_partitioned_csr.csv", summary_txt)

    def test_plot_paper_figures_rq3_strict_and_rq4_vm_rss_mib(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)

            # 1. Missing verdict_parity rejected
            (d / "rq3_throughput.csv").write_text(
                "benchmark,backend,tenants,observed_tenants,total_events,elapsed_ms,throughput_m_ev_s\n"
                "multitenant_since,cpu-1t,100,100,1000,1.0,1.0000\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq3(d, d)

            # 2. Contradictory cuda-hw row rejected
            (d / "rq3_throughput.csv").write_text(
                "benchmark,backend,tenants,observed_tenants,total_events,elapsed_ms,kernel_ms,h2d_ms,d2h_ms,throughput_m_ev_s,kernel_throughput_m_ev_s,verdict_parity\n"
                "multitenant_since,cuda-hw,100,100,1000,1.0,2.0,0.5,0.1,1.0,0.5,ok\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq3(d, d)

            # 3. Missing vm_rss_mib in rq4_rss_curve.csv must fail even if post_rss_mib exists
            (d / "rq3_throughput.csv").unlink()
            (d / "rq4_rss_curve.csv").write_text(
                "variant,event_idx,post_rss_mib\n"
                "no_evict_baseline,1000,999.0\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq4(d, d)

            # 4. RQ4 must plot checkpoint vm_rss_mib [10,20,30,40], NOT constant post_rss_mib=999.0
            (d / "rq4_rss_curve.csv").write_text(
                "variant,event_idx,vm_rss_mib,post_rss_mib\n"
                "no_evict_baseline,1000,10.0,999.0\n"
                "no_evict_baseline,2000,20.0,999.0\n"
                "no_evict_baseline,3000,30.0,999.0\n"
                "no_evict_baseline,4000,40.0,999.0\n",
                encoding="utf-8",
            )
            captured_y: List[List[float]] = []
            orig_save = plot_paper_figures.save_fig

            def _capture_save(fig: plt.Figure, out_dir: Path, stem: str) -> None:
                if stem == "fig4_rq4_ablation_rss":
                    for line in fig.axes[1].get_lines():
                        captured_y.append([float(v) for v in line.get_ydata()])
                orig_save(fig, out_dir, stem)

            with mock.patch.object(plot_paper_figures, "save_fig", side_effect=_capture_save):
                plot_paper_figures.plot_rq4(d, d)

            self.assertEqual(captured_y, [[10.0, 20.0, 30.0, 40.0]])
            pdf_bytes = (d / "fig4_rq4_ablation_rss.pdf").read_bytes()
            self.assertNotIn(b"/CreationDate", pdf_bytes)

    def test_run_benchmarks_standalone_claim3_only_render(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            c3_dir = Path(td)
            summary = {
                "provenance": {
                    "timestamp_utc": "2026-12-10T07:00:00Z",
                    "git_commit": "f73f73ce67fd897fee4fe167c7a2e434a2396e46",
                    "git_dirty": False,
                    "source_tree_sha256": "cc" * 32,
                    "source_tree_file_count": 77,
                    "rustc_version": "rustc 1.100.1",
                    "verus_version": "not-found",
                    "lean_toolchain": "unknown",
                    "z3_version": "unavailable",
                    "cpu_model": "Intel(R) Xeon(R) CPU @ 2.00GHz",
                    "cpu_logical_cores": 2,
                    "host_ram_kib": 13286932,
                    "gpu_device": "Tesla T4, 580.82.07",
                    "prng_seed": 20261205,
                    "profile": "pilot",
                    "cli_invocations": ["crv-bench claim3 --profile pilot"],
                },
                "all_parity_ok": True,
                "single_trace_rows": [],
                "bitwidth_rows": [],
                "partitioned_csr_rows": [
                    {
                        "n": 50000,
                        "k_partitions": 1,
                        "skew": "uniform",
                        "backend": "cuda_hw_bsearch",
                        "execution_target": "CudaHardware(Tesla T4)",
                        "timing": {"median_ms": 10.0},
                        "marshal_median_ms": 6.0,
                        "dispatch_median_ms": 2.0,
                        "kernel_median_ms": 0.2,
                        "throughput_meps": 5.0,
                        "parity_ok": True,
                    }
                ],
                "helly_batch_rows": [],
            }
            (c3_dir / "claim3_summary.json").write_text(json.dumps(summary), encoding="utf-8")
            report = run_benchmarks.render_report(c3_dir)
            txt = report.read_text(encoding="utf-8")
            self.assertIn("Claim 3", txt)
            self.assertIn("cc" * 32, txt)
            self.assertNotIn("Claim 1:", txt)
            self.assertNotIn("Claim 4:", txt)


if __name__ == "__main__":
    unittest.main()
