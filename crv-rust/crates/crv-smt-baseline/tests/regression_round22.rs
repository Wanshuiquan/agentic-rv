#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crv_smt_baseline::paper_eval::{
    Rq2Config, Rq3Config, Rq4Config, run_bench_rq2_with_bin, run_bench_rq3_with_bin,
    run_bench_rq4_with_bin, run_rq2_mem_cell, run_rq3_mem_cell, run_rq4_rss_cell,
};
use crv_smt_baseline::suite2::{cmd_gen_dataset, run_suite2_parity};

fn make_temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "crv_round22_{tag}_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn round22_minor1_empty_manifests_rejected_in_library_and_cli() {
    let base = make_temp_dir("empty_manifests");
    let empty_manifest = base.join("empty_manifest.json");
    fs::write(&empty_manifest, r#"{"policies":[]}"#).unwrap();

    // Library suite2-parity rejects empty policies
    assert!(
        run_suite2_parity(&empty_manifest).is_err(),
        "run_suite2_parity must reject empty manifest"
    );

    let bin = env!("CARGO_BIN_EXE_crv-smt-baseline");
    for subcmd in ["parity", "suite2-parity"] {
        let out = Command::new(bin)
            .args([subcmd, "--manifest"])
            .arg(&empty_manifest)
            .output()
            .expect("spawn crv-smt-baseline");
        assert!(
            !out.status.success(),
            "`{subcmd}` must fail cleanly on empty manifest"
        );
    }

    // Policy with empty traces list must also be rejected
    let empty_traces_manifest = base.join("empty_traces.json");
    fs::write(
        &empty_traces_manifest,
        r#"{"policies":[{"id":"p0","logic":"LRA","policy_path":"p.json","traces":[]}]}"#,
    )
    .unwrap();
    assert!(
        run_suite2_parity(&empty_traces_manifest).is_err(),
        "run_suite2_parity must reject policy with 0 traces"
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn round22_minor3_cli_and_library_reject_zero_params() {
    let base = make_temp_dir("zero_params");
    assert!(cmd_gen_dataset(&base.join("gen_zero"), 42, 0).is_err());

    assert!(run_rq2_mem_cell("Q-FX", "agentic-rv", 0, 10, 100, 2).is_err());
    assert!(run_rq2_mem_cell("Q-FX", "agentic-rv", 4, 0, 100, 2).is_err());
    assert!(run_rq2_mem_cell("Q-FX", "agentic-rv", 4, 10, 0, 2).is_err());
    assert!(run_rq2_mem_cell("Q-FX", "agentic-rv", 4, 10, 100, 0).is_err());

    assert!(run_rq3_mem_cell("agentic-rv-csr", 0, 4).is_err());
    assert!(run_rq3_mem_cell("agentic-rv-csr", 2, 0).is_err());

    assert!(run_rq4_rss_cell("window_buffer_evict", 0, 2).is_err());
    assert!(run_rq4_rss_cell("window_buffer_evict", 10, 0).is_err());

    let bin = env!("CARGO_BIN_EXE_crv-smt-baseline");
    let gen_cli_dir = base.join("gen_cli_zero");
    let gen_cli_str = gen_cli_dir.to_string_lossy().into_owned();
    let bad_cli: &[&[&str]] = &[
        &["bench-window", "--window", "0"],
        &["bench-window", "--events", "0"],
        &["bench-window", "--rebuild-factor", "0"],
        &["bench-window", "--timeout-ms", "0"],
        &["bench-multitenant", "--tenants", "0"],
        &["bench-multitenant", "--events", "0"],
        &["bench-multitenant", "--window", "0"],
        &["bench-multitenant", "--rebuild-factor", "0"],
        &["bench-multitenant", "--timeout-ms", "0"],
        &["gen-dataset", "--out-dir", gen_cli_str.as_str(), "--n", "0"],
        &[
            "rq2-mem-cell",
            "--workload",
            "Q-FX",
            "--engine",
            "agentic-rv",
            "--window",
            "0",
            "--events",
            "10",
        ],
        &[
            "rq2-mem-cell",
            "--workload",
            "Q-FX",
            "--engine",
            "agentic-rv",
            "--window",
            "4",
            "--events",
            "0",
        ],
        &[
            "rq4-rss-cell",
            "--variant",
            "window_buffer_evict",
            "--rss-events",
            "0",
            "--rss-checkpoints",
            "2",
        ],
        &[
            "rq4-rss-cell",
            "--variant",
            "window_buffer_evict",
            "--rss-events",
            "10",
            "--rss-checkpoints",
            "0",
        ],
    ];
    for args in bad_cli {
        let out = Command::new(bin)
            .args(*args)
            .output()
            .expect("spawn crv-smt-baseline");
        assert!(
            !out.status.success(),
            "expected error exit for `{}`",
            args.join(" ")
        );
    }

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn round22_major5_and_minor11_rq2_rq3_rq4_mib_and_isolated_hwm_invariants() {
    let base = make_temp_dir("rq2_rq3_rq4_mib");
    let worker = Path::new(env!("CARGO_BIN_EXE_crv-smt-baseline"));

    // 1. RQ2 subprocess isolation (`z3_peak_hwm_mib` populated on Z3 rows, `NA` on agentic-rv, MiB column)
    run_bench_rq2_with_bin(
        &Rq2Config {
            windows: vec![5, 10],
            events: 30,
            tail_events: 20,
            timeout_ms: 200,
            rebuild_factor: 2,
        },
        &base,
        Some(worker),
    )
    .expect("run_bench_rq2_with_bin");
    let rq2_csv = fs::read_to_string(base.join("rq2_window_scaling.csv")).unwrap();
    let rq2_lines: Vec<&str> = rq2_csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert!(rq2_lines.len() > 1);
    let rq2_hdr: Vec<&str> = rq2_lines[0].split(',').collect();
    let r2_idx = |c: &str| rq2_hdr.iter().position(|&h| h == c).unwrap();
    assert!(rq2_hdr.contains(&"peak_rss_mib"));
    assert!(rq2_hdr.contains(&"z3_peak_hwm_mib"));
    for row in &rq2_lines[1..] {
        let cols: Vec<&str> = row.split(',').collect();
        let rss_mib: f64 = cols[r2_idx("peak_rss_mib")].parse().unwrap();
        assert!(rss_mib > 0.0 && rss_mib.is_finite());
        if cols[r2_idx("engine")].starts_with("Z3-") {
            let z3_hwm: f64 = cols[r2_idx("z3_peak_hwm_mib")].parse().unwrap();
            assert!(z3_hwm > 0.0 && z3_hwm.is_finite());
        } else {
            assert_eq!(cols[r2_idx("z3_peak_hwm_mib")], "NA");
        }
        assert_eq!(cols[r2_idx("parity_mismatch")], "0");
    }

    // 2. RQ3 `observed_tenants == tenants` (1:1 active partition coverage) and `*_mib` headers
    run_bench_rq3_with_bin(
        &Rq3Config {
            tenants: vec![3, 7],
            events_per_tenant: 2,
            z3_max_tenants: 3,
            long_n: 40,
            cuda_hw: false,
        },
        &base,
        Some(worker),
    )
    .expect("run_bench_rq3_with_bin");

    let rq3_tp = fs::read_to_string(base.join("rq3_throughput.csv")).unwrap();
    let tp_lines: Vec<&str> = rq3_tp
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    let tp_hdr: Vec<&str> = tp_lines[0].split(',').collect();
    let tp_idx = |c: &str| tp_hdr.iter().position(|&h| h == c).unwrap();
    for row in &tp_lines[1..] {
        let cols: Vec<&str> = row.split(',').collect();
        assert_eq!(
            cols[tp_idx("observed_tenants")],
            cols[tp_idx("tenants")],
            "expected observed_tenants == tenants in `{row}`"
        );
        assert_eq!(cols[tp_idx("verdict_parity")], "ok");
    }

    let rq3_mem = fs::read_to_string(base.join("rq3_memory.csv")).unwrap();
    let mem_lines: Vec<&str> = rq3_mem
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    let mem_hdr: Vec<&str> = mem_lines[0].split(',').collect();
    let m_idx = |c: &str| mem_hdr.iter().position(|&h| h == c).unwrap();
    for col in [
        "observed_tenants",
        "process_peak_hwm_mib",
        "baseline_rss_mib",
        "post_rss_mib",
        "hwm_delta_mib",
        "rss_delta_mib",
    ] {
        assert!(mem_hdr.contains(&col), "missing `{col}` in rq3_memory.csv");
    }
    for row in &mem_lines[1..] {
        let cols: Vec<&str> = row.split(',').collect();
        if cols[m_idx("status")] == "ok" {
            assert_eq!(cols[m_idx("observed_tenants")], cols[m_idx("tenants")]);
        } else {
            assert_eq!(cols[m_idx("status")], "skipped_above_cap");
            assert_eq!(cols[m_idx("observed_tenants")], "NA");
        }
    }

    // 3. RQ4 subprocess RSS curve (`process_peak_hwm_mib`, `post_rss_mib`, `hwm_delta_mib`) & finite bitwidth ablation
    run_bench_rq4_with_bin(
        &Rq4Config {
            events: 50,
            rss_events: 100,
            rss_checkpoints: 4,
        },
        &base,
        Some(worker),
    )
    .expect("run_bench_rq4_with_bin");

    let bw_csv = fs::read_to_string(base.join("rq4_bitwidth_ablation.csv")).unwrap();
    let bw_lines: Vec<&str> = bw_csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(bw_lines.len(), 4); // header + 3 variants (i64_unsafe, i128_exact, big_rational)
    let bw_hdr: Vec<&str> = bw_lines[0].split(',').collect();
    let bw_idx = |c: &str| bw_hdr.iter().position(|&h| h == c).unwrap();
    for row in &bw_lines[1..] {
        let cols: Vec<&str> = row.split(',').collect();
        for metric in ["elapsed_ms", "ns_per_event", "rel_overhead_vs_i64"] {
            let v: f64 = cols[bw_idx(metric)].parse().unwrap();
            assert!(v.is_finite(), "non-finite {metric} in `{row}`");
        }
    }

    let rss_csv = fs::read_to_string(base.join("rq4_rss_curve.csv")).unwrap();
    let rss_lines: Vec<&str> = rss_csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(rss_lines.len(), 11); // header + 2 variants * 5 checkpoints (i = 0, 25, 50, 75, 99)
    let rss_hdr: Vec<&str> = rss_lines[0].split(',').collect();
    let r4_idx = |c: &str| rss_hdr.iter().position(|&h| h == c).unwrap();
    for col in [
        "vm_rss_mib",
        "vm_hwm_mib",
        "process_peak_hwm_mib",
        "post_rss_mib",
        "hwm_delta_mib",
    ] {
        assert!(rss_hdr.contains(&col), "missing `{col}` in rq4_rss_curve.csv");
    }
    for row in &rss_lines[1..] {
        let cols: Vec<&str> = row.split(',').collect();
        let peak_hwm: f64 = cols[r4_idx("process_peak_hwm_mib")].parse().unwrap();
        let vm_hwm: f64 = cols[r4_idx("vm_hwm_mib")].parse().unwrap();
        let post_rss: f64 = cols[r4_idx("post_rss_mib")].parse().unwrap();
        assert!(peak_hwm > 0.0 && peak_hwm.is_finite());
        assert!(vm_hwm > 0.0 && vm_hwm.is_finite());
        assert!(post_rss > 0.0 && post_rss.is_finite());
    }

    let _ = fs::remove_dir_all(&base);
}
