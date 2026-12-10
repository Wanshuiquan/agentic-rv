#![forbid(unsafe_code)]

use std::cell::Cell;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crv_core::{ExactRat, rqc::LowerBound, rqc::UpperBound};
use crv_cuda::{
    AdaptiveDispatcher, CpuSimBackend, CudaFallbackReason, CudaPhaseTimings, CsrTraceBatch,
    ExecutionTarget, GpuBoundsMode, GpuTemporalBackend, HellyEventInput, HellyWindowQuery,
    IntervalGpu, MarshaledHellyBatch,
};
use crv_smt_baseline::gpu_cpu_eval::{
    CsrCpuConfig, Suite2GpuConfig, Suite2GpuMode, run_bench_csr_cpu, run_bench_suite2_gpu,
    run_bench_suite2_gpu_with_backend,
};
use crv_smt_baseline::paper_eval::{
    Rq2Config, Rq3Config, Rq4Config, run_bench_rq2, run_bench_rq3_with_bin, run_bench_rq4,
};
use crv_smt_baseline::suite2::IntFormulaSpec;

static TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "crv_round21_{tag}_{}_{}_{}",
            std::process::id(),
            id,
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn parse_csv_row_rfc4180(line: &str) -> Vec<String> {
    let mut fields = Vec::new();
    let mut cur = String::new();
    let mut chars = line.chars().peekable();
    let mut in_quotes = false;
    while let Some(c) = chars.next() {
        if in_quotes {
            if c == '"' {
                if chars.peek() == Some(&'"') {
                    chars.next();
                    cur.push('"');
                } else {
                    in_quotes = false;
                }
            } else {
                cur.push(c);
            }
        } else if c == '"' && cur.is_empty() {
            in_quotes = true;
        } else if c == ',' {
            fields.push(std::mem::take(&mut cur));
        } else {
            cur.push(c);
        }
    }
    fields.push(cur);
    fields
}

#[test]
fn round21_minor2_int_formula_spec_deep_32768_partial_eq_on_2mib_stack() {
    std::thread::Builder::new()
        .name("r21_minor2_eq_2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const DEEP: usize = 32_768;
            let build_chain = |leaf_var: usize| -> IntFormulaSpec {
                let mut f = IntFormulaSpec::Tp { var: leaf_var };
                for _ in 0..DEEP {
                    f = IntFormulaSpec::Neg { sub: Box::new(f) };
                }
                f
            };
            let a = build_chain(0);
            let b = build_chain(0);
            let c = build_chain(1);
            assert_eq!(a, b);
            assert_ne!(a, c);
        })
        .expect("spawn 2 MiB thread")
        .join()
        .expect("2 MiB thread panicked");
}

#[test]
fn round21_minor3_zero_params_rejected_cleanly_in_cli_and_library() {
    let base = std::env::temp_dir().join(format!(
        "crv_round21_minor3_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(&base).unwrap();

    // Library validation rejections without writing any CSV files
    assert!(
        run_bench_rq2(
            &Rq2Config {
                windows: vec![],
                events: 10,
                tail_events: 10,
                timeout_ms: 100,
                rebuild_factor: 2,
            },
            &base.join("rq2_empty_win")
        )
        .is_err()
    );
    assert!(
        run_bench_rq2(
            &Rq2Config {
                windows: vec![5, 0],
                events: 10,
                tail_events: 10,
                timeout_ms: 100,
                rebuild_factor: 2,
            },
            &base.join("rq2_zero_win")
        )
        .is_err()
    );
    assert!(
        run_bench_rq3_with_bin(
            &Rq3Config {
                tenants: vec![2],
                events_per_tenant: 0,
                z3_max_tenants: 2,
                long_n: 10,
                cuda_hw: false,
            },
            &base.join("rq3_zero_ev"),
            Some(Path::new(env!("CARGO_BIN_EXE_crv-smt-baseline"))),
        )
        .is_err()
    );
    let rq4_out = base.join("rq4_zero");
    assert!(
        run_bench_rq4(
            &Rq4Config {
                events: 0,
                rss_events: 0,
                rss_checkpoints: 1,
            },
            &rq4_out
        )
        .is_err()
    );
    assert!(!rq4_out.join("rq4_bitwidth_ablation.csv").exists());
    assert!(
        run_bench_suite2_gpu(
            &Suite2GpuConfig {
                mode: Suite2GpuMode::CpuSim,
                threads: 0,
                configs: vec![(10, 2, 4)],
            },
            &base.join("s2_zero_t")
        )
        .is_err()
    );
    assert!(
        run_bench_suite2_gpu(
            &Suite2GpuConfig {
                mode: Suite2GpuMode::CpuSim,
                threads: 1,
                configs: vec![(10, 0, 4)],
            },
            &base.join("s2_zero_k")
        )
        .is_err()
    );
    assert!(
        run_bench_csr_cpu(
            &CsrCpuConfig {
                threads: 1,
                configs: vec![(0, 2)],
            },
            &base.join("csr_zero_n")
        )
        .is_err()
    );

    // CLI rejections
    let bin = env!("CARGO_BIN_EXE_crv-smt-baseline");
    for (args, out_subdir) in [
        (
            vec!["bench-rq4", "--events", "0", "--rss-events", "0", "--out-dir"],
            "cli_rq4_zero",
        ),
        (
            vec!["bench-rq3", "--tenants", "0", "--events-per-tenant", "4", "--out-dir"],
            "cli_rq3_zero",
        ),
        (
            vec!["bench-rq2", "--windows", "0", "--events", "10", "--out-dir"],
            "cli_rq2_zero",
        ),
        (
            vec!["bench-suite2-gpu", "--threads", "0", "--configs", "10:2:4", "--out-dir"],
            "cli_s2_zero",
        ),
        (
            vec!["bench-csr-cpu", "--threads", "1", "--configs", "10:0", "--out-dir"],
            "cli_csr_zero",
        ),
    ] {
        let dir = base.join(out_subdir);
        let mut full_args = args;
        full_args.push(dir.to_str().unwrap());
        let out = Command::new(bin)
            .args(&full_args)
            .output()
            .expect("spawn zero-param CLI");
        assert!(
            !out.status.success(),
            "expected CLI to reject `{full_args:?}`"
        );
        assert!(!dir.join("rq4_bitwidth_ablation.csv").exists());
    }

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn round21_major4_5_6_rq3_same_workload_parity_na_timings_and_subprocess_hwm() {
    let base = std::env::temp_dir().join(format!(
        "crv_round21_rq3_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(&base).unwrap();

    run_bench_rq3_with_bin(
        &Rq3Config {
            tenants: vec![2],
            events_per_tenant: 5,
            z3_max_tenants: 2,
            long_n: 30,
            cuda_hw: false,
        },
        &base,
        Some(Path::new(env!("CARGO_BIN_EXE_crv-smt-baseline"))),
    )
    .expect("run_bench_rq3_with_bin 2-tenant");

    // Verify rq3_throughput.csv (skipping leading `# provenance:` comment)
    let tp_csv = fs::read_to_string(base.join("rq3_throughput.csv")).expect("read rq3_throughput");
    assert!(tp_csv.lines().next().is_some_and(|l| l.starts_with("# provenance: ")));
    let tp_lines: Vec<&str> = tp_csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    let tp_hdr = parse_csv_row_rfc4180(tp_lines[0]);
    let idx = |name: &str| tp_hdr.iter().position(|c| c == name).unwrap();
    assert!(tp_hdr.iter().any(|c| c == "observed_tenants"));

    let mut seen_backends = BTreeMap::new();
    for line in &tp_lines[1..] {
        let cols = parse_csv_row_rfc4180(line);
        assert_eq!(cols.len(), tp_hdr.len());
        let bench = cols[idx("benchmark")].as_str();
        let backend = cols[idx("backend")].as_str();
        assert_eq!(cols[idx("verdict_parity")], "ok");
        // Non-true-GPU rows (cpu-1t, cpu-rayon, cuda-sim, z3-rayon-pool) must report "NA" for GPU-only phase timings
        assert_eq!(cols[idx("kernel_ms")], "NA", "line={line}");
        assert_eq!(cols[idx("h2d_ms")], "NA", "line={line}");
        assert_eq!(cols[idx("d2h_ms")], "NA", "line={line}");
        assert_eq!(cols[idx("kernel_throughput_m_ev_s")], "NA", "line={line}");
        if bench == "multitenant_since" {
            assert_eq!(cols[idx("observed_tenants")], "2");
            seen_backends.insert(backend.to_string(), true);
        } else {
            assert_eq!(bench, "q_calib_long_stream");
            assert_eq!(cols[idx("observed_tenants")], "1");
        }
    }
    for req_b in ["cpu-1t", "cpu-rayon", "cuda-sim", "z3-rayon-pool"] {
        assert!(
            seen_backends.contains_key(req_b),
            "missing `{req_b}` on multitenant_since in rq3_throughput.csv"
        );
    }

    // Verify rq3_memory.csv subprocess isolation + separate VmHWM & VmRSS columns (MiB)
    let mem_csv = fs::read_to_string(base.join("rq3_memory.csv")).expect("read rq3_memory");
    assert!(mem_csv.lines().next().is_some_and(|l| l.starts_with("# provenance: ")));
    let mem_lines: Vec<&str> = mem_csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(mem_lines.len(), 3); // header + agentic-rv-csr + z3-since
    let mem_hdr = parse_csv_row_rfc4180(mem_lines[0]);
    let midx = |name: &str| mem_hdr.iter().position(|c| c == name).unwrap();
    for expected_col in [
        "observed_tenants",
        "process_peak_hwm_mib",
        "baseline_rss_mib",
        "post_rss_mib",
        "hwm_delta_mib",
        "rss_delta_mib",
        "bytes_per_tenant_hwm_delta",
        "verdict_parity",
        "status",
    ] {
        assert!(mem_hdr.iter().any(|c| c == expected_col), "missing {expected_col}");
    }
    let mut engines = Vec::new();
    for line in &mem_lines[1..] {
        let cols = parse_csv_row_rfc4180(line);
        assert_eq!(cols.len(), mem_hdr.len());
        engines.push(cols[midx("engine")].clone());
        assert_eq!(cols[midx("observed_tenants")], "2");
        let hwm: f64 = cols[midx("process_peak_hwm_mib")].parse().expect("hwm f64");
        let base_rss: f64 = cols[midx("baseline_rss_mib")].parse().expect("base rss f64");
        let post_rss: f64 = cols[midx("post_rss_mib")].parse().expect("post rss f64");
        let _rss_delta: f64 = cols[midx("rss_delta_mib")].parse().expect("rss delta f64");
        assert!(hwm > 0.0, "expected non-zero process_peak_hwm_mib, got {hwm}");
        assert!(base_rss > 0.0 && post_rss > 0.0);
        assert_eq!(cols[midx("verdict_parity")], "ok");
        assert_eq!(cols[midx("status")], "ok");
    }
    assert_eq!(engines, vec!["agentic-rv-csr", "z3-since"]);

    let _ = fs::remove_dir_all(&base);
}

#[test]
fn round21_residual_b_suite2_gpu_csv_separates_ffi_e2e_and_cuda_event_warm_stream() {
    let base = TempDirGuard::new("residual_b");

    run_bench_suite2_gpu(
        &Suite2GpuConfig {
            mode: Suite2GpuMode::CpuSim,
            threads: 2,
            configs: vec![(64, 4, 8)],
        },
        base.path(),
    )
    .expect("run_bench_suite2_gpu");

    let csv = fs::read_to_string(base.path().join("suite2_gpu_vs_cpu.csv")).expect("read suite2 csv");
    assert!(csv.lines().next().is_some_and(|l| l.starts_with("# provenance: ")));
    let lines: Vec<&str> = csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(lines.len(), 3); // header + Q-FX + Q-CALIB
    let hdr = parse_csv_row_rfc4180(lines[0]);
    assert_eq!(hdr.len(), 27, "expected 27 Option A columns in {}", lines[0]);
    let cidx = |name: &str| hdr.iter().position(|c| c == name).unwrap();

    for req_col in [
        "workload",
        "n",
        "k_segments",
        "window_size",
        "cpu_model",
        "rayon_threads",
        "gpu_device",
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
        "speedup_gpu_ffi_vs_1t",
        "speedup_gpu_ffi_vs_rayon",
        "speedup_gpu_total_vs_1t",
        "speedup_gpu_total_vs_rayon",
        "fallback_triggered",
        "parity_mismatch",
    ] {
        assert!(hdr.iter().any(|c| c == req_col), "missing header `{req_col}`");
    }

    for row in &lines[1..] {
        let cols = parse_csv_row_rfc4180(row);
        assert_eq!(cols.len(), hdr.len());
        assert_eq!(cols[cidx("rayon_threads")], "2");
        assert_eq!(cols[cidx("gpu_ffi_e2e_ms")], "NA");
        assert_eq!(cols[cidx("gpu_ffi_meps")], "NA");
        assert_eq!(cols[cidx("gpu_h2d_ms")], "NA");
        assert_eq!(cols[cidx("gpu_kernel_ms")], "NA");
        assert_eq!(cols[cidx("gpu_d2h_ms")], "NA");
        assert_eq!(cols[cidx("gpu_stream_warm_ms")], "NA");
        assert_eq!(cols[cidx("gpu_stream_warm_meps")], "NA");
        let tot_ms: f64 = cols[cidx("gpu_total_e2e_ms")]
            .parse()
            .expect("gpu_total_e2e_ms f64");
        assert!(tot_ms >= 0.0 && tot_ms.is_finite());
        assert_eq!(cols[cidx("fallback_triggered")], "false");
        assert_eq!(cols[cidx("parity_mismatch")], "0");
    }
}

#[derive(Clone)]
struct MockSuite2Backend {
    corrupt_call_zero: bool,
    hw_timings: Option<(CudaPhaseTimings, u64)>,
    calls: std::rc::Rc<Cell<usize>>,
    sim: CpuSimBackend,
}

impl GpuTemporalBackend for MockSuite2Backend {
    fn backend_name(&self) -> &'static str {
        if self.hw_timings.is_some() {
            "mock-hw-suite2"
        } else {
            "mock-corrupt-first"
        }
    }
    fn execution_target(&self) -> ExecutionTarget {
        if self.hw_timings.is_some() {
            ExecutionTarget::CudaHardware
        } else {
            ExecutionTarget::CpuSim
        }
    }
    fn is_hardware_available(&self) -> bool {
        true
    }
    fn launch_segmented_since(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason> {
        self.sim.launch_segmented_since(batch, interval)
    }
    fn launch_segmented_until(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<Vec<bool>, CudaFallbackReason> {
        self.sim.launch_segmented_until(batch, interval)
    }
    fn launch_helly_queries(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<Vec<(bool, bool)>, CudaFallbackReason> {
        self.sim.launch_helly_queries(batch)
    }
    fn launch_helly_queries_timed(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<(Vec<(bool, bool)>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        let n = self.calls.get();
        self.calls.set(n + 1);
        if let Some((pt, delay_us)) = self.hw_timings {
            if delay_us > 0 {
                std::thread::sleep(std::time::Duration::from_micros(delay_us));
            }
            let out = self.sim.launch_helly_queries(batch)?;
            return Ok((out, Some(pt)));
        }
        let mut out = self.sim.launch_helly_queries(batch)?;
        if self.corrupt_call_zero && n == 0 && !out.is_empty() {
            out[0].0 = !out[0].0;
        }
        Ok((out, None))
    }
}

#[test]
fn round23_major1_u64_max_window_24_1_zero_mismatch_and_csv_provenance() {
    let dir = TempDirGuard::new("r23_big_win");
    let big_w = usize::try_from(u64::MAX).unwrap_or(usize::MAX);
    run_bench_suite2_gpu(
        &Suite2GpuConfig {
            mode: Suite2GpuMode::CpuSim,
            threads: 2,
            configs: vec![(24, 1, big_w)],
        },
        dir.path(),
    )
    .expect("24:1:u64::MAX must complete with 0 parity mismatches");

    let csv = fs::read_to_string(dir.path().join("suite2_gpu_vs_cpu.csv")).unwrap();
    let mut lines_iter = csv.lines();
    let first = lines_iter.next().unwrap();
    assert!(first.starts_with("# provenance: "), "got `{first}`");
    let prov_json = crv_core::iter_json::IterJsonValue::parse_unique(
        first.strip_prefix("# provenance: ").unwrap(),
        "csv_provenance",
    )
    .unwrap();
    for key in [
        "git_commit",
        "git_dirty",
        "source_tree_sha256",
        "source_file_count",
        "cpu_model",
        "gpu_device",
    ] {
        assert!(prov_json.get(key).is_some(), "missing provenance field {key}");
    }
    let data_lines: Vec<&str> = lines_iter
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert_eq!(data_lines.len(), 3);
    let hdr = parse_csv_row_rfc4180(data_lines[0]);
    let w_idx = hdr.iter().position(|c| c == "window_size").unwrap();
    let mm_idx = hdr.iter().position(|c| c == "parity_mismatch").unwrap();
    for r in &data_lines[1..] {
        let cols = parse_csv_row_rfc4180(r);
        assert_eq!(cols.len(), 27);
        assert_eq!(cols[w_idx], big_w.to_string());
        assert_eq!(cols[mm_idx], "0");
    }
}

#[test]
fn round23_major2_first_iter_error_caught_not_overwritten_by_last_out() {
    let dir = TempDirGuard::new("r23_first_err");
    let backend = MockSuite2Backend {
        corrupt_call_zero: true,
        hw_timings: None,
        calls: std::rc::Rc::new(Cell::new(0)),
        sim: CpuSimBackend::new(256, GpuBoundsMode::BinarySearch),
    };
    let res = run_bench_suite2_gpu_with_backend(
        &Suite2GpuConfig {
            mode: Suite2GpuMode::CpuSim,
            threads: 2,
            configs: vec![(32, 2, 8)],
        },
        dir.path(),
        &backend,
        false,
    );
    assert!(
        res.is_err(),
        "corrupted warmup/first iteration verdict must fail suite2-gpu rather than being overwritten by last_out"
    );
    let csv = fs::read_to_string(dir.path().join("suite2_gpu_vs_cpu.csv")).unwrap();
    let lines: Vec<&str> = csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert!(lines.len() >= 2);
    let hdr = parse_csv_row_rfc4180(lines[0]);
    let mm_idx = hdr.iter().position(|c| c == "parity_mismatch").unwrap();
    let row0 = parse_csv_row_rfc4180(lines[1]);
    let mm: usize = row0[mm_idx].parse().unwrap();
    assert!(mm >= 1, "expected recorded parity_mismatch >= 1 in CSV, got {mm}");
}

#[test]
fn round23_major7_single_call_profile_additivity_and_hw_invariants() {
    let evs = vec![
        HellyEventInput {
            guard_ok: true,
            lowers: vec![LowerBound::Finite {
                val: ExactRat::from_i64(0),
                strict: false,
            }],
            uppers: vec![UpperBound::Finite {
                val: ExactRat::from_i64(10),
                strict: false,
            }],
            excluded: vec![ExactRat::from_i64(5)],
        };
        8
    ];
    let qs: Vec<HellyWindowQuery> = (0..8)
        .map(|i| HellyWindowQuery {
            seg_id: 0,
            lo_idx: 0,
            stop_idx: i + 1,
            query_guard_ok: true,
        })
        .collect();
    let disp = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
    let (_v, prof) = disp
        .eval_helly_windows_profiled(&[0, 8], &evs, &qs)
        .expect("eval_helly_windows_profiled");
    assert_eq!(
        prof.marshal_ns + prof.ffi_ns + prof.unpack_ns,
        prof.total_ns
    );

    let dir = TempDirGuard::new("r23_hw_prof");
    let hw_backend = MockSuite2Backend {
        corrupt_call_zero: false,
        hw_timings: Some((
            CudaPhaseTimings {
                h2d_ms: 0.10,
                kernel_ms: 0.20,
                d2h_ms: 0.05,
            },
            700, // 0.7ms sleep -> guarantees ffi_e2e_ms > stream_warm_ms = 0.35ms
        )),
        calls: std::rc::Rc::new(Cell::new(0)),
        sim: CpuSimBackend::new(256, GpuBoundsMode::BinarySearch),
    };
    run_bench_suite2_gpu_with_backend(
        &Suite2GpuConfig {
            mode: Suite2GpuMode::CudaHw,
            threads: 2,
            configs: vec![(32, 2, 8)],
        },
        dir.path(),
        &hw_backend,
        true,
    )
    .expect("hw suite2-gpu run");

    let csv = fs::read_to_string(dir.path().join("suite2_gpu_vs_cpu.csv")).unwrap();
    let lines: Vec<&str> = csv
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    let hdr = parse_csv_row_rfc4180(lines[0]);
    let cidx = |name: &str| hdr.iter().position(|c| c == name).unwrap();
    for r in &lines[1..] {
        let cols = parse_csv_row_rfc4180(r);
        let marshal: f64 = cols[cidx("gpu_marshal_ms")].parse().unwrap();
        let ffi: f64 = cols[cidx("gpu_ffi_e2e_ms")].parse().unwrap();
        let total: f64 = cols[cidx("gpu_total_e2e_ms")].parse().unwrap();
        let h2d: f64 = cols[cidx("gpu_h2d_ms")].parse().unwrap();
        let kernel: f64 = cols[cidx("gpu_kernel_ms")].parse().unwrap();
        let d2h: f64 = cols[cidx("gpu_d2h_ms")].parse().unwrap();
        let warm: f64 = cols[cidx("gpu_stream_warm_ms")].parse().unwrap();
        assert!(
            marshal + ffi <= total + 2e-4,
            "marshal ({marshal}) + ffi ({ffi}) exceeded total ({total})"
        );
        assert!(
            (h2d + kernel + d2h - warm).abs() <= 2e-4,
            "phase sum ({}) != warm ({warm})",
            h2d + kernel + d2h
        );
        assert!(
            warm <= ffi + 2e-4,
            "warm ({warm}) exceeded ffi ({ffi})"
        );
    }
}

#[test]
fn round23_minor1_u64_max_dimensions_return_err_not_panic_101() {
    let dir = TempDirGuard::new("r23_u64_max");
    let ds_out = dir.path().join("ds_u64_max");
    let s2_out = dir.path().join("s2_u64_max");
    let csr_out = dir.path().join("csr_u64_max");
    let rq3_out = dir.path().join("rq3_u64_max");

    let bin = env!("CARGO_BIN_EXE_crv-smt-baseline");
    let invocations: Vec<Vec<String>> = vec![
        vec![
            "bench-multitenant".into(),
            "--tenants".into(),
            "18446744073709551615".into(),
            "--events".into(),
            "2".into(),
        ],
        vec![
            "bench-window".into(),
            "--events".into(),
            "18446744073709551615".into(),
        ],
        vec![
            "bench-suite2-gpu".into(),
            "--configs".into(),
            "3:18446744073709551615:1".into(),
            "--out-dir".into(),
            s2_out.to_string_lossy().into_owned(),
        ],
        vec![
            "bench-csr-cpu".into(),
            "--configs".into(),
            "18446744073709551615:1".into(),
            "--out-dir".into(),
            csr_out.to_string_lossy().into_owned(),
        ],
        vec![
            "bench-rq3".into(),
            "--tenants".into(),
            "18446744073709551615".into(),
            "--events-per-tenant".into(),
            "2".into(),
            "--out-dir".into(),
            rq3_out.to_string_lossy().into_owned(),
        ],
        vec![
            "gen-dataset".into(),
            "--out-dir".into(),
            ds_out.to_string_lossy().into_owned(),
            "--n".into(),
            "18446744073709551615".into(),
        ],
    ];

    for args in invocations {
        let out = Command::new(bin)
            .args(&args)
            .output()
            .expect("spawn crv-smt-baseline");
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected clean exit(1) (no Rust panic exit 101) for `{args:?}`, stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn round23_minor8_custom_tmpdir_honored_without_hardcoded_tmp() {
    let custom_tmp = TempDirGuard::new("r23_custom_tmpdir");
    let bin = env!("CARGO_BIN_EXE_crv-smt-baseline");
    let ds_dir = custom_tmp.path().join("ds");
    let out = Command::new(bin)
        .env("TMPDIR", custom_tmp.path())
        .args(["gen-dataset", "--out-dir"])
        .arg(&ds_dir)
        .args(["--n", "5"])
        .output()
        .expect("spawn crv-smt-baseline with custom TMPDIR");
    assert!(
        out.status.success(),
        "gen-dataset failed with custom TMPDIR: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(ds_dir.join("q_fx.jsonl").is_file());
}
