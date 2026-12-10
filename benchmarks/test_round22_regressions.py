#!/usr/bin/env -S python3 -sB
"""Round 22 regressions covering Wave 24 M02-M14 and m02-m09 hardening."""

import csv
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict
from unittest import mock

import matplotlib
matplotlib.use("Agg")

_BENCH_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _BENCH_DIR.parent
if str(_BENCH_DIR) not in sys.path:
    sys.path.insert(0, str(_BENCH_DIR))

import cargo_paths
import plot_cpu16t_vs_t4
import plot_paper_figures
import prepare_datasets
import run_paper_eval
from test_round21_regressions import _write_csr_and_suite2_grid, _write_minimal_source_tree


def _write_complete_dogwood_compare(
    dw_dir: Path,
    *,
    commit: str = "e" * 40,
    sha: str = "cc" * 32,
    file_count: int = 12,
    parity_ok: str = "true",
    json_all_passed: bool = True,
    authorizer_ok: bool = True,
    corrupt_parity_file: bool = False,
) -> None:
    dw_dir.mkdir(parents=True, exist_ok=True)
    prov = {
        "git_commit": commit,
        "source_tree_sha256": sha,
        "source_file_count": file_count,
        "cpu_model": "Ryzen-9-5950X",
        "rustc_version": "rustc 1.100.1",
        "cli_invocations": ["crv-bench dogwood-compare"],
    }
    p_hdr = f"# provenance: {json.dumps(prov)}\n"

    (dw_dir / "dogwood_streaming.csv").write_text(
        p_hdr
        + "workload,k_partitions,n,engine,layer,observe_median_ms,evaluate_median_ms,median_ms,iqr_ms,events_per_sec,decision_count,true_count,p50_us,p99_us,max_us,incremental_leaves,parity_ok\n"
        + f"formerly_unpinned,1,1000,local_engine,temporal_engine,0.4,0.4,1.0,0.01,1000000.0,950,500,1.0,2.0,3.0,1,{parity_ok}\n",
        encoding="utf-8",
    )
    (dw_dir / "dogwood_correlated.csv").write_text(
        p_hdr
        + "workload,k_keys,n,engine,observe_median_ms,evaluate_median_ms,median_ms,iqr_ms,events_per_sec,decision_count,true_count,p50_us,p99_us,max_us,incremental_leaves,agg_memo_hits,agg_memo_misses,parity_ok\n"
        + f"formerly_ctx_correlated,64,1000,local_engine,0.4,0.4,1.0,0.01,1000000.0,666,231,1.0,2.0,3.0,1,0,0,{parity_ok}\n",
        encoding="utf-8",
    )
    (dw_dir / "dogwood_durable.csv").write_text(
        p_hdr
        + "workload,n,engine,durability_mode,median_ms,iqr_ms,events_per_sec,decision_count,true_count,p50_us,p99_us,max_us,parity_ok\n"
        + f"formerly_unpinned,200,local_authorizer_mem,InMemory,5.0,0.1,40000.0,190,127,25.0,35.0,40.0,{parity_ok}\n",
        encoding="utf-8",
    )
    (dw_dir / "dogwood_rss.csv").write_text(
        p_hdr
        + "engine,n,window,elapsed_ms,decision_count,true_count,vm_rss_kib,vm_hwm_kib,parity_ok\n"
        + f"in-memory,20000,100,140.0,17844,13820,90000,98000,{parity_ok}\n"
        + f"local,20000,100,44.0,17844,13820,13000,13836,{parity_ok}\n"
        + f"crv-dogwood,20000,100,26.0,17844,13820,19000,21732,{parity_ok}\n"
        + f"crv-window-evict,20000,100,10.0,17844,13820,8000,8192,{parity_ok}\n",
        encoding="utf-8",
    )
    all_matched = "false" if corrupt_parity_file else "true"
    (dw_dir / "dogwood_parity.csv").write_text(
        p_hdr
        + "id,partition_enabled,steps_checked,in_memory_vs_local_matched,in_memory_vs_crv_matched,local_incremental_leaves,all_matched\n"
        + f"P1.1-pinned,true,3,3,3,2,{all_matched}\n",
        encoding="utf-8",
    )
    (dw_dir / "dogwood_compare.json").write_text(
        json.dumps({
            "provenance": prov,
            "all_passed": json_all_passed,
            "parity_rows": [{"id": "P1.1-pinned", "all_matched": not corrupt_parity_file}],
            "streaming_rows": [{"workload": "formerly_unpinned", "parity_ok": parity_ok == "true"}],
            "authorizer_rows": [{"workload": "formerly_unpinned", "parity_ok": authorizer_ok}],
            "correlated_rows": [{"workload": "formerly_ctx_correlated", "parity_ok": parity_ok == "true"}],
            "durable_rows": [{"workload": "formerly_unpinned", "parity_ok": parity_ok == "true"}],
            "rss_rows": [{"engine": "crv-window-evict", "parity_ok": parity_ok == "true"}],
        }),
        encoding="utf-8",
    )


class Round22RegressionTests(unittest.TestCase):
    def test_m02_unique_json_and_rq0_strict_whitelist(self) -> None:
        with self.assertRaises(ValueError):
            cargo_paths.json_loads_unique('{"a": 1, "a": 2}')
        with self.assertRaises(ValueError):
            cargo_paths.json_loads_unique('{"outer": {"k": 1, "k": 2}}')

        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            csv_dup = d / "dup_prov.csv"
            csv_dup.write_text('# provenance: {"git_commit":"a","git_commit":"b"}\nx\n1\n', encoding="utf-8")
            with self.assertRaises(ValueError):
                cargo_paths.read_csv_with_provenance(csv_dup)

            # Strict RQ0 whitelist rejects duplicate keys, extra sections, extra keys, and bool values.
            gate_path = d / "rq0_sanity_gate.json"
            bad_payloads = [
                '{"micro_parity":{"cases":35,"points":64,"parity_mismatch":0,"cases":36},"suite2_parity":{"cases":8,"points":25,"parity_mismatch":0}}',
                '{"micro_parity":{"cases":35,"points":64,"parity_mismatch":0},"suite2_parity":{"cases":8,"points":25,"parity_mismatch":0},"extra":{}}',
                '{"micro_parity":{"cases":35,"points":64,"parity_mismatch":0,"bypass":true},"suite2_parity":{"cases":8,"points":25,"parity_mismatch":0}}',
                '{"micro_parity":{"cases":true,"points":64,"parity_mismatch":0},"suite2_parity":{"cases":8,"points":25,"parity_mismatch":0}}',
            ]
            for raw in bad_payloads:
                gate_path.write_text(raw, encoding="utf-8")
                with self.assertRaises(RuntimeError):
                    run_paper_eval.validate_rq0_gate_file(gate_path)

            gate_path.write_text(
                '{"micro_parity":{"cases":35,"points":64,"parity_mismatch":0},"suite2_parity":{"cases":8,"points":25,"parity_mismatch":0}}',
                encoding="utf-8",
            )
            gate = run_paper_eval.validate_rq0_gate_file(gate_path)
            self.assertEqual(gate["micro_parity"]["cases"], 35)

            with self.assertRaises(ValueError):
                run_paper_eval.parse_json_from_stdout('{"cases":1,"cases":2,"points":3,"parity_mismatch":0}')

    def test_m02_csv_reader_preserves_multiline_quoted_hashes_and_crlf(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "multiline.csv"
            content = (
                '# provenance: {"gpu_device":"Tesla T4"}\r\n'
                "# leading comment\r\n"
                "\r\n"
                "a,b\r\n"
                '1,"b\n#keep\n\nlast"\r\n'
                '2,"c\r\n#crlf_keep\r\n\r\nend"\r\n'
            )
            with p.open("w", encoding="utf-8", newline="") as f:
                f.write(content)

            prov, body = cargo_paths.extract_csv_provenance_body(p)
            self.assertEqual(prov, {"gpu_device": "Tesla T4"})
            self.assertTrue(body.startswith("a,b\r\n"))

            rows, prov2 = cargo_paths.read_csv_with_provenance(p)
            self.assertEqual(prov2, {"gpu_device": "Tesla T4"})
            self.assertEqual(len(rows), 2)
            self.assertEqual(rows[0]["b"], "b\n#keep\n\nlast")
            self.assertEqual(rows[1]["b"], "c\r\n#crlf_keep\r\n\r\nend")
            self.assertEqual(list(cargo_paths.iter_csv_rows(p)), rows)

            df_c, _ = plot_cpu16t_vs_t4._read_csv_and_provenance(p)
            df_p = plot_paper_figures.load_csv(p)
            assert df_p is not None
            self.assertEqual(len(df_c), 2)
            self.assertEqual(len(df_p), 2)
            self.assertIn("#keep", df_c["b"].iloc[0])
            self.assertIn("#crlf_keep", df_p["b"].iloc[1])

    def test_m03_prepare_datasets_static_lock_and_policy_validation(self) -> None:
        manifest_src = _REPO_ROOT / "benchmarks" / "traces" / "DATASET_MANIFEST.json"
        pol_src = _REPO_ROOT / "benchmarks" / "policies" / "manifest.json"
        s2_src = _REPO_ROOT / "benchmarks" / "policies" / "suite2" / "manifest.json"

        with tempfile.TemporaryDirectory() as td:
            fake_root = Path(td)
            (fake_root / "benchmarks" / "traces").mkdir(parents=True)
            (fake_root / "benchmarks" / "policies" / "suite2").mkdir(parents=True)
            for pol_p in (_REPO_ROOT / "benchmarks" / "policies").glob("*.json"):
                if pol_p.name != "manifest.json":
                    (fake_root / "benchmarks" / "policies" / pol_p.name).symlink_to(pol_p)
            for s2_p in (_REPO_ROOT / "benchmarks" / "policies" / "suite2").glob("*.json"):
                if s2_p.name != "manifest.json":
                    (fake_root / "benchmarks" / "policies" / "suite2" / s2_p.name).symlink_to(s2_p)
            for sub in ("micro", "suite1", "suite2", "suite2_scale", "rq4"):
                (fake_root / "benchmarks" / "traces" / sub).symlink_to(_REPO_ROOT / "benchmarks" / "traces" / sub)

            (fake_root / "benchmarks" / "traces" / "DATASET_MANIFEST.json").write_text(
                manifest_src.read_text(encoding="utf-8"), encoding="utf-8"
            )
            (fake_root / "benchmarks" / "policies" / "manifest.json").write_text(
                pol_src.read_text(encoding="utf-8"), encoding="utf-8"
            )
            (fake_root / "benchmarks" / "policies" / "suite2" / "manifest.json").write_text(
                s2_src.read_text(encoding="utf-8"), encoding="utf-8"
            )

            # Baseline valid fake root passes.
            with mock.patch("sys.stdout", new=io.StringIO()):
                self.assertEqual(prepare_datasets.verify_manifest(fake_root), 0)

            # 1. Corrupting suite2/manifest.json (dropping 1 policy) fails unconditionally.
            s2_doc = json.loads(s2_src.read_text(encoding="utf-8"))
            s2_doc["policies"] = s2_doc["policies"][:-1]
            (fake_root / "benchmarks" / "policies" / "suite2" / "manifest.json").write_text(
                json.dumps(s2_doc), encoding="utf-8"
            )
            with mock.patch("sys.stderr", new=io.StringIO()):
                self.assertEqual(prepare_datasets.verify_manifest(fake_root), 1)
            (fake_root / "benchmarks" / "policies" / "suite2" / "manifest.json").write_text(
                s2_src.read_text(encoding="utf-8"), encoding="utf-8"
            )

            # 2. Missing policies/manifest.json fails unconditionally.
            (fake_root / "benchmarks" / "policies" / "manifest.json").unlink()
            with mock.patch("sys.stderr", new=io.StringIO()):
                self.assertEqual(prepare_datasets.verify_manifest(fake_root), 1)
            (fake_root / "benchmarks" / "policies" / "manifest.json").write_text(
                pol_src.read_text(encoding="utf-8"), encoding="utf-8"
            )

            # 3. Replacing a referenced policy_file with invalid/empty JSON fails before passing hashes.
            target_pol = fake_root / "benchmarks" / "policies" / "suite2" / "q_fx_slippage.json"
            target_pol.unlink()
            target_pol.write_text('{"k":1,"k":2}', encoding="utf-8")
            with mock.patch("sys.stderr", new=io.StringIO()):
                self.assertEqual(prepare_datasets.verify_manifest(fake_root), 1)
            target_pol.unlink()
            target_pol.symlink_to(_REPO_ROOT / "benchmarks" / "policies" / "suite2" / "q_fx_slippage.json")

            # 4. Dropping a dataset from DATASET_MANIFEST.json caught by static 57-entry lock.
            dm_doc = json.loads(manifest_src.read_text(encoding="utf-8"))
            dm_doc["datasets"] = dm_doc["datasets"][:-1]
            dm_doc["total_files"] = len(dm_doc["datasets"])
            (fake_root / "benchmarks" / "traces" / "DATASET_MANIFEST.json").write_text(
                json.dumps(dm_doc), encoding="utf-8"
            )
            with mock.patch("sys.stderr", new=io.StringIO()):
                self.assertEqual(prepare_datasets.verify_manifest(fake_root), 1)

    def test_m12_run_rq1_checks_all_6_files_provenance_and_parity(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)

            # 1. Missing any of the 6 files rejected.
            r1 = base / "missing_json"
            _write_minimal_source_tree(r1)
            dw1 = r1 / "benchmarks" / "results" / "dogwood_compare"
            _write_complete_dogwood_compare(dw1)
            (dw1 / "dogwood_compare.json").unlink()
            (r1 / "out").mkdir()
            with self.assertRaises(RuntimeError):
                run_paper_eval.run_rq1(r1, r1 / "out", {}, True, [])

            # 2. Failed dogwood_parity.csv rejected.
            r2 = base / "bad_parity"
            _write_minimal_source_tree(r2)
            _write_complete_dogwood_compare(r2 / "benchmarks" / "results" / "dogwood_compare", corrupt_parity_file=True)
            (r2 / "out").mkdir()
            with self.assertRaises(RuntimeError):
                run_paper_eval.run_rq1(r2, r2 / "out", {}, True, [])

            # 3. Failed authorizer_rows in dogwood_compare.json rejected.
            r3 = base / "bad_auth"
            _write_minimal_source_tree(r3)
            _write_complete_dogwood_compare(r3 / "benchmarks" / "results" / "dogwood_compare", authorizer_ok=False)
            (r3 / "out").mkdir()
            with self.assertRaises(RuntimeError):
                run_paper_eval.run_rq1(r3, r3 / "out", {}, True, [])

            # 4. All-zero SHA-256 or short commit rejected.
            r4 = base / "zero_sha"
            _write_minimal_source_tree(r4)
            _write_complete_dogwood_compare(r4 / "benchmarks" / "results" / "dogwood_compare", sha="0" * 64)
            (r4 / "out").mkdir()
            with self.assertRaises(RuntimeError):
                run_paper_eval.run_rq1(r4, r4 / "out", {}, True, [])

            # 5. Cross-file provenance mismatch between dogwood_durable.csv and others rejected.
            r5 = base / "cross_mismatch"
            _write_minimal_source_tree(r5)
            dw5 = r5 / "benchmarks" / "results" / "dogwood_compare"
            _write_complete_dogwood_compare(dw5)
            old_dur = (dw5 / "dogwood_durable.csv").read_text(encoding="utf-8")
            (dw5 / "dogwood_durable.csv").write_text(
                old_dur.replace("e" * 40, "f" * 40), encoding="utf-8"
            )
            (r5 / "out").mkdir()
            with self.assertRaises(RuntimeError):
                run_paper_eval.run_rq1(r5, r5 / "out", {}, True, [])

    def test_m14_m04_and_m04minor_skip_existing_and_unavailable_provenance(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            target_dir = base / "target"

            # 1. Reusing foreign RQ2 CSVs without ANY provenance -> explicit "unavailable" (never current_env!).
            out_no_prov = base / "foreign_rq2"
            out_no_prov.mkdir()
            (out_no_prov / "rq2_window_scaling.csv").write_text(
                "workload,engine,window_size,events,amortized_us,throughput_ev_s\n"
                "Q-FX,agentic-rv,10,600,0.25,4000000.0\n",
                encoding="utf-8",
            )
            (out_no_prov / "rq2_tail_trace.csv").write_text(
                "workload,engine,window_size,event_idx,latency_us,verdict\n"
                "Q-FX,agentic-rv,10,0,1.0,Sat\n",
                encoding="utf-8",
            )
            with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": str(target_dir)}), \
                 mock.patch.object(sys, "argv", ["run_paper_eval.py", "--rq", "2", "--skip-existing", "--skip-build", "--no-plot", "--out-dir", str(out_no_prov)]):
                self.assertEqual(run_paper_eval.main(), 0)
            p_doc = json.loads((out_no_prov / "provenance.json").read_text(encoding="utf-8"))
            self.assertEqual(p_doc.get("producer_status"), "unavailable")
            self.assertEqual(p_doc.get("gpu_device"), "unavailable (missing producer provenance)")
            self.assertEqual(p_doc.get("cpu_model"), "unavailable")
            self.assertEqual(p_doc.get("commands"), [])
            self.assertIn("reuse_host", p_doc)
            self.assertEqual(p_doc["artifacts"]["rq2_window_scaling.csv"]["producer"]["producer_status"], "unavailable")

            # 2. --skip-existing --cuda-mode hw WITHOUT valid hardware producer proof fails.
            out_hw_noproof = base / "hw_noproof"
            out_hw_noproof.mkdir()
            (out_hw_noproof / "rq3_throughput.csv").write_text(
                "benchmark,backend,tenants,observed_tenants,total_events,elapsed_ms,kernel_ms,h2d_ms,d2h_ms,throughput_m_ev_s,kernel_throughput_m_ev_s,verdict_parity,gpu_device\n"
                "multitenant_since,cuda-hw,100,100,1000,10.0,2.0,0.5,0.1,0.1000,0.5000,ok,Tesla T4\n",
                encoding="utf-8",
            )
            (out_hw_noproof / "rq3_memory.csv").write_text(
                "engine,tenants,observed_tenants,events_per_tenant,process_peak_hwm_mib,verdict_parity,status\n"
                "agentic-rv-csr,100,100,10,12.5,ok,ok\n",
                encoding="utf-8",
            )
            with mock.patch.dict(os.environ, {"CARGO_TARGET_DIR": str(target_dir)}), \
                 mock.patch.object(sys, "argv", ["run_paper_eval.py", "--rq", "3", "--cuda-mode", "hw", "--skip-existing", "--skip-build", "--no-plot", "--out-dir", str(out_hw_noproof)]):
                with self.assertRaises(RuntimeError):
                    run_paper_eval.main()

            # 3. Conflicting prev_art_prod vs inline_prov rejects tampering; non-conflicting preserves rich commands.
            rich_prov = {
                "timestamp_utc": "2026-12-10T06:00:00Z",
                "git_commit": "a" * 40,
                "git_dirty": False,
                "source_tree_sha256": "b" * 64,
                "source_tree_file_count": 111,
                "cpu_model": "Intel Xeon",
                "gpu_device": "Tesla T4",
                "commands": ["crv-smt-baseline bench-rq3 --cuda-mode hw"],
            }
            inline_agree = {
                "git_commit": "a" * 40,
                "source_tree_sha256": "b" * 64,
                "cpu_model": "Intel Xeon",
                "gpu_device": "Tesla T4",
            }
            merged = run_paper_eval._merge_reused_producer("rq3_throughput.csv", rich_prov, inline_agree, None)
            assert merged is not None
            self.assertEqual(merged["commands"], ["crv-smt-baseline bench-rq3 --cuda-mode hw"])
            inline_conflict = dict(inline_agree, git_commit="c" * 40)
            with self.assertRaises(RuntimeError):
                run_paper_eval._merge_reused_producer("rq3_throughput.csv", rich_prov, inline_conflict, None)

            # 4. detect_hardware sets git_dirty=None when .git absent, and respects CRV_GIT_DIRTY.
            no_git_root = base / "no_git"
            _write_minimal_source_tree(no_git_root)
            hw_none = run_paper_eval.detect_hardware(no_git_root, {}, "sim")
            self.assertIsNone(hw_none["git_dirty"])
            hw_true = run_paper_eval.detect_hardware(no_git_root, {"CRV_GIT_DIRTY": "1"}, "sim")
            self.assertIs(hw_true["git_dirty"], True)
            hw_false = run_paper_eval.detect_hardware(no_git_root, {"CRV_GIT_DIRTY": "0"}, "sim")
            self.assertIs(hw_false["git_dirty"], False)

            # 5. plot_paper_figures --require-rqs fails nonzero on missing or header-only CSV.
            empty_out = base / "empty_plots"
            empty_out.mkdir()
            (empty_out / "rq1_dogwood_suite1.csv").write_text("suite,workload,k_partitions,n,window,engine,layer,median_ms,amortized_us,events_per_sec,p50_us,p99_us,max_us,peak_rss_mib,parity_ok\n", encoding="utf-8")
            res = subprocess.run(
                [sys.executable, "-sB", str(_BENCH_DIR / "plot_paper_figures.py"), "--results-dir", str(empty_out), "--require-rqs", "1"],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(res.returncode, 0)

    def test_m07_m08_m09_m09minor_plot_cpu16t_vs_t4(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)

            # 1. M07: Colab CSR CSV WITHOUT CPU rows must still fail allow_custom_grid=False.
            c1, l1 = base / "m07_nocpu_c", base / "m07_nocpu_l"
            _write_csr_and_suite2_grid(c1, l1)
            csr_p = c1 / "claim3_pilot" / "claim3_partitioned_csr.csv"
            lines = csr_p.read_text(encoding="utf-8").splitlines()
            hdr = lines[0] + "\n" + lines[1] + "\n"
            gpu_only = [ln for ln in lines[2:] if ",cpu_rayon16_" not in ln]
            csr_p.write_text(hdr + "\n".join(gpu_only) + "\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4.build_merged_csr(c1, l1, allow_custom_grid=False)

            # 2. M07: allow_custom_grid=True with local_cpu_csr lacking bsearch (-1.0) fails paired check.
            c2, l2 = base / "m07_pair_c", base / "m07_pair_l"
            _write_csr_and_suite2_grid(c2, l2)
            (l2 / "claim3_partitioned_csr.csv").unlink()
            (l2 / "local_cpu_csr.csv").write_text(
                '# provenance: {"cpu_model":"AMD Ryzen 9 5950X 16-Core Processor","gpu_device":"cpu"}\n'
                "n,k_segments,cpu_model,rayon_threads,cpu_1t_sq_ms,cpu_1t_merge_ms,cpu_rayon_sq_ms,cpu_rayon_merge_ms,cpu_rayon_bsearch_ms,cpu_1t_sq_meps,cpu_rayon_sq_meps,cpu_rayon_merge_meps,mismatches\n"
                "50000,1,AMD Ryzen 9 5950X 16-Core Processor,16,1.0,5.0,0.2,1.0,-1.0,50.0000,250.0000,50.0000,0\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4.build_merged_csr(c2, l2, allow_custom_grid=True)

            # 3. M08: GPU mismatch between CSR (T4) and Suite II (A100) + bogus gpu_device rejected.
            vc, vl = base / "id_c", base / "id_l"
            _write_csr_and_suite2_grid(vc, vl)
            csr_df, csr_meta = plot_cpu16t_vs_t4.build_merged_csr(vc, vl)
            s2_df, s2_meta = plot_cpu16t_vs_t4.build_merged_suite2(vc, vl)
            s2_meta_bad = {"colab_suite2": {**s2_meta["colab_suite2"], "gpu_device": "NVIDIA A100"}, "local_suite2": s2_meta["local_suite2"]}
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4._validate_host_identities(csr_meta, s2_meta_bad, allow_custom_grid=False)

            # 4. M09: 0.005 Meps drift rejected (tighter than old 0.02); negative residual in Panel (d) rejected without hiding.
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4._check_meps_series(
                    plot_cpu16t_vs_t4.pd.Series([10000]),
                    plot_cpu16t_vs_t4.pd.Series([2.0]),
                    plot_cpu16t_vs_t4.pd.Series([5.0050]),
                    "test_meps",
                    Path("dummy.csv"),
                    decimals_ms=4,
                    decimals_meps=4,
                )
            with self.assertRaises(ValueError):
                plot_cpu16t_vs_t4.compute_panel_d_breakdown({
                    "gpu_total_e2e_ms": 2.0,
                    "gpu_marshal_ms": 1.5,
                    "gpu_ffi_e2e_ms": 1.0,
                    "gpu_h2d_ms": 0.2,
                    "gpu_kernel_ms": 0.1,
                    "gpu_d2h_ms": 0.05,
                })

            # 5. m09: Custom subset with ONLY Q-FX (no Q-CALIB) plots cleanly without hardcoded crash.
            qfx_only = s2_df[s2_df["workload"] == "Q-FX"].copy()
            sub_out = base / "qfx_only_out"
            plot_cpu16t_vs_t4.plot_comparison(csr_df, qfx_only, sub_out)
            self.assertTrue((sub_out / "fig_ryzen16t_vs_t4_comparison.pdf").is_file())

            # 6. m09: Failing Panel (d) inside main() writes ZERO artifacts / does not create out_dir.
            fail_c, fail_l, atomic_out = base / "atomic_c", base / "atomic_l", base / "atomic_out_should_not_exist"
            _write_csr_and_suite2_grid(fail_c, fail_l)
            # Corrupt last Q-CALIB row by -0.00015 ms (passes Suite II 2.5e-4 check, fails strict >= 0 Panel d check!)
            s2_t4_p = fail_c / "suite2_gpu" / "suite2_gpu_vs_cpu.csv"
            s2_lines = s2_t4_p.read_text(encoding="utf-8").splitlines()
            # In synthetic fixture: mar=2.0, ffi=1.2, tot=3.8; set last Q-FX/Q-CALIB row tot=3.1998 (marshal+ffi = 3.2 > tot by 0.0002 <= 2.5e-4)
            parts = s2_lines[-1].split(",")
            parts[11] = "3.1998"  # gpu_total_e2e_ms
            tot_meps_new = float(parts[1]) / (3.1998 * 1000.0)
            parts[19] = f"{tot_meps_new:.4f}"
            s2_lines[-1] = ",".join(parts)
            s2_t4_p.write_text("\n".join(s2_lines) + "\n", encoding="utf-8")

            with mock.patch.object(sys, "argv", [
                "plot_cpu16t_vs_t4.py",
                "--colab-dir", str(fail_c),
                "--local-dir", str(fail_l),
                "--out-dir", str(atomic_out),
            ]):
                with self.assertRaises(ValueError):
                    plot_cpu16t_vs_t4.main()
            self.assertFalse(atomic_out.exists(), "Failed validation must not create out_dir or partial files")

    def test_m10_and_m13_plot_paper_figures_strict_rq3_and_rq1_rss(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)

            # M10: missing total_events, observed_tenants != tenants, tight 3-decimal Meps & 0.002 hw bound.
            (d / "rq3_throughput.csv").write_text(
                "benchmark,backend,tenants,observed_tenants,elapsed_ms,throughput_m_ev_s,verdict_parity\n"
                "multitenant_since,cpu-1t,100,100,1.000,1.0000,ok\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq3(d, d)

            (d / "rq3_throughput.csv").write_text(
                "benchmark,backend,tenants,observed_tenants,total_events,elapsed_ms,throughput_m_ev_s,verdict_parity\n"
                "multitenant_since,cpu-1t,100,50,1000,1.000,1.0000,ok\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq3(d, d)

            # Subtle drift (1.005 vs 1.0000 at 1000 events / 1.000 ms) rejected by rounding interval check.
            (d / "rq3_throughput.csv").write_text(
                "benchmark,backend,tenants,observed_tenants,total_events,elapsed_ms,throughput_m_ev_s,verdict_parity\n"
                "multitenant_since,cpu-1t,100,100,1000,1.000,1.0050,ok\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq3(d, d)

            # cuda-hw phase sum exceeding elapsed_ms by 0.01 (< old 0.05, > new 0.002) rejected.
            (d / "rq3_throughput.csv").write_text(
                "benchmark,backend,tenants,observed_tenants,total_events,elapsed_ms,kernel_ms,h2d_ms,d2h_ms,throughput_m_ev_s,kernel_throughput_m_ev_s,verdict_parity\n"
                "multitenant_since,cuda-hw,100,100,1000,10.000,5.000,3.000,2.010,0.1000,0.2000,ok\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq3(d, d)
            (d / "rq3_throughput.csv").unlink()

            # M13: duplicate engine, missing engine, or mixed (n, window) in isolated_rss rejected.
            base_stream = (
                "suite,workload,k_partitions,n,window,engine,layer,median_ms,amortized_us,events_per_sec,p50_us,p99_us,max_us,peak_rss_mib,parity_ok\n"
                "streaming,formerly_unpinned,1,1000,,crv_dogwood_engine,temporal_engine,1.0,1.0,1000000,0.5,0.8,1.0,,true\n"
            )
            # Duplicate engine bar
            (d / "rq1_dogwood_suite1.csv").write_text(
                base_stream
                + "isolated_rss,isolated_rss_w100,1,20000,100,in_memory_engine,isolated_rss,10,1,1000,,,,50.0,true\n"
                + "isolated_rss,isolated_rss_w100,1,20000,100,in_memory_engine,isolated_rss,10,1,1000,,,,55.0,true\n"
                + "isolated_rss,isolated_rss_w100,1,20000,100,local_engine,isolated_rss,10,1,1000,,,,15.0,true\n"
                + "isolated_rss,isolated_rss_w100,1,20000,100,crv_dogwood,isolated_rss,10,1,1000,,,,20.0,true\n"
                + "isolated_rss,isolated_rss_w100,1,20000,100,crv_window_evict,isolated_rss,10,1,1000,,,,12.0,true\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq1(d, d)

            # Missing 4th engine bar
            (d / "rq1_dogwood_suite1.csv").write_text(
                base_stream
                + "isolated_rss,isolated_rss_w100,1,20000,100,in_memory_engine,isolated_rss,10,1,1000,,,,50.0,true\n"
                + "isolated_rss,isolated_rss_w100,1,20000,100,local_engine,isolated_rss,10,1,1000,,,,15.0,true\n"
                + "isolated_rss,isolated_rss_w100,1,20000,100,crv_window_evict,isolated_rss,10,1,1000,,,,12.0,true\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq1(d, d)

            # Mixed (n, window) across bars
            (d / "rq1_dogwood_suite1.csv").write_text(
                base_stream
                + "isolated_rss,isolated_rss_w100,1,20000,100,in_memory_engine,isolated_rss,10,1,1000,,,,50.0,true\n"
                + "isolated_rss,isolated_rss_w100,1,20000,100,local_engine,isolated_rss,10,1,1000,,,,15.0,true\n"
                + "isolated_rss,isolated_rss_w200,1,20000,200,crv_dogwood,isolated_rss,10,1,1000,,,,20.0,true\n"
                + "isolated_rss,isolated_rss_w100,1,20000,100,crv_window_evict,isolated_rss,10,1,1000,,,,12.0,true\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                plot_paper_figures.plot_rq1(d, d)


if __name__ == "__main__":
    unittest.main()
