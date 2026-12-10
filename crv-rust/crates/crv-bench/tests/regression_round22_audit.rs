#![forbid(unsafe_code)]

use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use crv_bench::claim12::{parse_manifest_file_iter, run_claim12};
use crv_bench::claim3::{
    measure_cuda_helly_backend, measure_cuda_partitioned_backend, measure_cuda_single_bitwidth,
    measure_fn_verified,
};
use crv_bench::generators::{
    BitWidthKind, SkewKind, gen_helly_batch, gen_partitioned_trace, gen_temporal_trace,
};
use crv_bench::provenance::{
    assemble_core_provenance_with, build_cargo_lock_sha256, build_profile_name,
    build_source_tree_sha256, build_target_triple, collect_csv_provenance_comment,
    collect_provenance, compute_source_tree_sha256, compute_timing_stats,
    discover_workspace_root, resolve_git_dirty_with,
};
use crv_core::iter_json::IterJsonValue;
use crv_core::{ExactRat, Interval};
use crv_cuda::{
    CpuSimBackend, CsrTraceBatch, CudaFallbackReason, CudaPhaseTimings, ExecutionTarget,
    GpuBoundsMode, GpuTemporalBackend, IntervalGpu, MarshaledHellyBatch,
    eval_helly_queries_exact,
};
use crv_parallel::{ScanMode, parallel_partitioned_temporal, parallel_since_with_mode};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct AuditTempDir(PathBuf);

impl AuditTempDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "crv_r22_audit_{tag}_{}_{}_{}",
            std::process::id(),
            seq,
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

impl Drop for AuditTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Clone)]
struct AdversarialMockBackend {
    sim: CpuSimBackend,
    calls: Rc<Cell<usize>>,
    corrupt_call_idx: Option<usize>,
    schedule: Rc<RefCell<VecDeque<(Option<CudaPhaseTimings>, u64)>>>,
}

impl AdversarialMockBackend {
    fn with_corrupt_call(corrupt_call_idx: Option<usize>) -> Self {
        Self {
            sim: CpuSimBackend::new(256, GpuBoundsMode::BinarySearch),
            calls: Rc::new(Cell::new(0)),
            corrupt_call_idx,
            schedule: Rc::new(RefCell::new(VecDeque::new())),
        }
    }

    fn with_schedule(items: Vec<(Option<CudaPhaseTimings>, u64)>) -> Self {
        Self {
            sim: CpuSimBackend::new(256, GpuBoundsMode::BinarySearch),
            calls: Rc::new(Cell::new(0)),
            corrupt_call_idx: None,
            schedule: Rc::new(RefCell::new(VecDeque::from(items))),
        }
    }

    fn next_step(&self) -> (usize, Option<CudaPhaseTimings>) {
        let idx = self.calls.get();
        self.calls.set(idx + 1);
        let entry = self.schedule.borrow_mut().pop_front();
        if let Some((pt, delay_us)) = entry {
            if delay_us > 0 {
                std::thread::sleep(std::time::Duration::from_micros(delay_us));
            }
            (idx, pt)
        } else {
            (
                idx,
                Some(CudaPhaseTimings {
                    h2d_ms: 0.2,
                    kernel_ms: 0.4,
                    d2h_ms: 0.1,
                }),
            )
        }
    }
}

impl GpuTemporalBackend for AdversarialMockBackend {
    fn backend_name(&self) -> &'static str {
        "adversarial-mock-hw"
    }

    fn execution_target(&self) -> ExecutionTarget {
        ExecutionTarget::CudaHardware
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

    fn launch_segmented_since_timed(
        &self,
        batch: &CsrTraceBatch,
        interval: IntervalGpu,
    ) -> Result<(Vec<bool>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        let (idx, pt) = self.next_step();
        let mut v = self.sim.launch_segmented_since(batch, interval)?;
        if Some(idx) == self.corrupt_call_idx && !v.is_empty() {
            v[0] = !v[0];
        }
        Ok((v, pt))
    }

    fn launch_helly_queries_timed(
        &self,
        batch: &MarshaledHellyBatch,
    ) -> Result<(Vec<(bool, bool)>, Option<CudaPhaseTimings>), CudaFallbackReason> {
        let (idx, pt) = self.next_step();
        let mut v = self.sim.launch_helly_queries(batch)?;
        if Some(idx) == self.corrupt_call_idx && !v.is_empty() {
            v[0].0 = !v[0].0;
        }
        Ok((v, pt))
    }
}

#[test]
fn round22_m01_manifest_rejects_empty_negative_rejections_and_reports_coverage_counters() {
    // Missing or empty negative_trace_rejections must be rejected by parse_manifest_file_iter.
    let empty_neg = serde_json::json!({
        "suite_version": "0.1.0",
        "date": "2026-12-10",
        "policies": [{
            "id": "P_TEST",
            "family": "P1",
            "engine": "core",
            "policy_path": "policies/p.json",
            "description": "test",
            "expected_static_check": {},
            "required_event_schema": "none",
            "pinned_oracle_classification": "core",
            "counterexample_refs": []
        }],
        "negative_trace_rejections": []
    })
    .to_string();
    assert!(
        parse_manifest_file_iter(&empty_neg).is_err(),
        "empty negative_trace_rejections must be rejected"
    );

    // Live repository manifest must still parse cleanly with non-empty policies & negative checks.
    let repo_root = discover_workspace_root();
    let live_manifest = fs::read_to_string(repo_root.join("benchmarks/policies/manifest.json"))
        .expect("read live manifest.json");
    let parsed_live = parse_manifest_file_iter(&live_manifest).expect("live manifest must parse");
    assert!(!parsed_live.policies.is_empty());
    assert!(!parsed_live.negative_trace_rejections.is_empty());

    // Minimal manifest with zero `core` policies (only `dogwood` + one `negative_trace_rejections`)
    // must fail run_claim12 coverage gate AND emit the explicit coverage fields in claim1_2_summary.json.
    let tmp = AuditTempDir::new("m01_gate");
    let bdir = tmp.path().join("benchmarks");
    let pdir = bdir.join("policies");
    let tdir = bdir.join("traces/micro");
    let odir = tmp.path().join("out");
    fs::create_dir_all(&pdir).unwrap();
    fs::create_dir_all(&tdir).unwrap();
    fs::write(tdir.join("empty_core.json"), "[]").unwrap();
    fs::write(tdir.join("p2_1_temporal_ties.jsonl"), "{\"ts\":\"0\",\"theta\":true,\"eta\":true}\n").unwrap();
    fs::write(
        pdir.join("manifest.json"),
        serde_json::json!({
            "suite_version": "0.1.0",
            "date": "2026-12-10",
            "policies": [{
                "id": "DOG_PLACEHOLDER",
                "family": "P1",
                "engine": "dogwood",
                "policy_path": "policies/missing.json",
                "description": "no micro_traces so dogwood_policies stays 0",
                "expected_static_check": {},
                "required_event_schema": "none",
                "pinned_oracle_classification": "dogwood",
                "counterexample_refs": [],
                "micro_traces": []
            }],
            "negative_trace_rejections": [{
                "engine": "core",
                "trace_path": "traces/micro/empty_core.json",
                "expected_error_substr": "non-empty"
            }]
        })
        .to_string(),
    )
    .unwrap();

    let prov = collect_provenance(tmp.path(), "pilot", 42, vec![]);
    let res = run_claim12(tmp.path(), &bdir, &odir, Path::new("/bin/false"), &prov, 42);
    assert!(
        res.is_err(),
        "run_claim12 coverage gate must fail when core/dogwood/error coverage is incomplete"
    );

    let summary_raw =
        fs::read_to_string(odir.join("claim1_2_summary.json")).expect("summary written on fail");
    let summary = IterJsonValue::parse_unique(&summary_raw, "claim1_2_summary").unwrap();
    assert_eq!(
        summary
            .get("core_compile_once_policies")
            .and_then(|v| v.as_i64()),
        Some(0)
    );
    assert_eq!(
        summary.get("dogwood_policies").and_then(|v| v.as_i64()),
        Some(0)
    );
    assert_eq!(
        summary
            .get("policy_error_rejection_checks")
            .and_then(|v| v.as_i64()),
        Some(0)
    );
    assert_eq!(
        summary
            .get("negative_trace_rejection_checks")
            .and_then(|v| v.as_i64()),
        Some(1)
    );
    assert_eq!(
        summary.get("coverage_ok").and_then(|v| v.as_bool()),
        Some(false)
    );
}

#[test]
fn round22_m05_m06_claim3_single_profiled_calls_and_all_iteration_parity() {
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let ptrace = gen_partitioned_trace(101, 64, 4, SkewKind::Uniform);
    let ref_part = parallel_partitioned_temporal(&ptrace, &iv, false, ScanMode::MergeRank);

    // [M05] Single-call invocation count == warmup + timed (not warmup + 3*timed)
    let sched_backend = AdversarialMockBackend::with_schedule(vec![
        (
            Some(CudaPhaseTimings {
                h2d_ms: 900.0,
                kernel_ms: 500.0,
                d2h_ms: 100.0,
            }),
            0,
        ), // warmup 0
        (
            Some(CudaPhaseTimings {
                h2d_ms: 2.0,
                kernel_ms: 99.0,
                d2h_ms: 1.0,
            }),
            8_000,
        ), // timed 0 -> slowest
        (
            Some(CudaPhaseTimings {
                h2d_ms: 0.5,
                kernel_ms: 1.0,
                d2h_ms: 0.25,
            }),
            0,
        ), // timed 1 -> fastest
        (
            Some(CudaPhaseTimings {
                h2d_ms: 1.0,
                kernel_ms: 2.0,
                d2h_ms: 0.5,
            }),
            3_000,
        ), // timed 2 -> median by total_ns
    ]);
    let row_sched = measure_cuda_partitioned_backend(
        "m05_single_call",
        Some("CudaHardware(Mock)"),
        true,
        &sched_backend,
        &ptrace,
        &iv,
        &ref_part,
        64,
        4,
        "uniform",
        1,
        3,
    )
    .expect("scheduled part row");
    assert_eq!(sched_backend.calls.get(), 4, "must issue 1+3=4 total calls");
    assert!(row_sched.parity_ok);
    assert_eq!(row_sched.kernel_median_ms, Some(2.0));
    assert!(row_sched.marshal_median_ms + row_sched.dispatch_median_ms <= row_sched.timing.median_ms);

    // [M06] Warmup mismatch OR timed-0 mismatch must set parity_ok=false even when last run passes.
    for &corrupt_idx in &[0usize, 1usize] {
        let bad_part = AdversarialMockBackend::with_corrupt_call(Some(corrupt_idx));
        let r_part = measure_cuda_partitioned_backend(
            "m06_part",
            Some("CudaHardware(Mock)"),
            true,
            &bad_part,
            &ptrace,
            &iv,
            &ref_part,
            64,
            4,
            "uniform",
            1,
            3,
        )
        .expect("bad_part row");
        assert!(
            !r_part.parity_ok,
            "partitioned call {corrupt_idx} corruption must not be masked by final iteration"
        );
    }

    let (seg_offsets, events, queries) = gen_helly_batch(202, 64, 4, 8);
    let exact_out = eval_helly_queries_exact(&seg_offsets, &events, &queries).unwrap();
    let closed_cnt = exact_out.iter().filter(|&&(_, sc)| sc).count();
    let exact_stats = compute_timing_stats(1, &[1_000]);
    for &corrupt_idx in &[0usize, 1usize] {
        let bad_helly = AdversarialMockBackend::with_corrupt_call(Some(corrupt_idx));
        let r_helly = measure_cuda_helly_backend(
            Some("CudaHardware(Mock)"),
            true,
            &bad_helly,
            &seg_offsets,
            &events,
            &queries,
            &exact_out,
            &exact_stats,
            closed_cnt,
            64,
            4,
            1,
            3,
        )
        .expect("bad_helly row");
        assert!(
            !r_helly.parity_ok,
            "helly call {corrupt_idx} corruption must not be masked by final iteration"
        );
    }

    let (ts, theta, eta) =
        gen_temporal_trace(303, 64, SkewKind::Uniform, BitWidthKind::SmallI128);
    let ref_single = parallel_since_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank);
    for &corrupt_idx in &[0usize, 1usize] {
        let bad_bw = AdversarialMockBackend::with_corrupt_call(Some(corrupt_idx));
        let r_bw = measure_cuda_single_bitwidth(
            "m06_bw",
            &bad_bw,
            BitWidthKind::SmallI128.label(),
            &ts,
            &theta,
            &eta,
            &iv,
            &ref_single,
            64,
            1,
            3,
        )
        .expect("bad_bw row");
        assert!(
            !r_bw.parity_ok,
            "bitwidth call {corrupt_idx} corruption must not be masked by final iteration"
        );
    }

    // [M06] measure_fn_verified catches both warmup-0 and timed-0 mismatch
    let mut seq_w = 0usize;
    let (_, _, ok_w) = measure_fn_verified(
        2,
        2,
        || {
            seq_w += 1;
            seq_w != 1
        },
        |&b| b,
    )
    .unwrap();
    assert!(!ok_w, "warmup-0 failure must set parity false");

    let mut seq_t0 = 0usize;
    let (_, _, ok_t0) = measure_fn_verified(
        1,
        3,
        || {
            seq_t0 += 1;
            seq_t0 != 2
        },
        |&b| b,
    )
    .unwrap();
    assert!(!ok_t0, "timed-0 failure must set parity false");
}

#[test]
fn round22_m11_m04_build_anchored_provenance_and_git_dirty_consistency() {
    let (build_sha, build_cnt) =
        build_source_tree_sha256().expect("build.rs must inject CRV_BUILD_SOURCE_TREE_SHA256");
    assert_eq!(build_sha.len(), 64);
    assert!(build_cnt > 0);
    assert_ne!(build_cargo_lock_sha256(), "unknown");
    assert_eq!(build_cargo_lock_sha256().len(), 64);
    assert_ne!(build_profile_name(), "unknown");
    assert_ne!(build_target_triple(), "unknown");

    // On real workspace root, runtime checkout diagnostic runs and matches or clearly reports drift.
    let repo_root = discover_workspace_root();
    let prov = collect_provenance(&repo_root, "pilot", 7, vec![]);
    assert_eq!(prov.source_tree_sha256, build_sha);
    assert_eq!(prov.source_file_count, build_cnt);
    assert_eq!(prov.cargo_lock_sha256, build_cargo_lock_sha256());
    assert!(prov.runtime_checkout_sha256.is_some());

    let csv_comment =
        collect_csv_provenance_comment(&repo_root, "cpu".to_string(), "gpu".to_string()).unwrap();
    let csv_json = csv_comment.strip_prefix("# provenance: ").unwrap();
    let meta = IterJsonValue::parse_unique(csv_json, "csv_meta").unwrap();
    assert_eq!(
        meta.get("source_tree_sha256").and_then(|v| v.as_str()),
        Some(build_sha)
    );
    assert_eq!(
        meta.get("cargo_lock_sha256").and_then(|v| v.as_str()),
        Some(build_cargo_lock_sha256())
    );
    assert!(meta.get("build_profile").is_some());
    assert!(meta.get("build_target").is_some());

    // JSON serialization check on Provenance including all build-anchored & diagnostic fields
    let prov_json_raw = serde_json::to_string(&prov).unwrap();
    let prov_parsed = IterJsonValue::parse_unique(&prov_json_raw, "Provenance").unwrap();
    assert_eq!(
        prov_parsed.get("source_tree_sha256").and_then(|v| v.as_str()),
        Some(build_sha)
    );
    assert_eq!(
        prov_parsed.get("cargo_lock_sha256").and_then(|v| v.as_str()),
        Some(build_cargo_lock_sha256())
    );
    assert_eq!(
        prov_parsed.get("build_profile").and_then(|v| v.as_str()),
        Some(build_profile_name())
    );
    assert_eq!(
        prov_parsed.get("build_target").and_then(|v| v.as_str()),
        Some(build_target_triple())
    );
    assert!(prov_parsed.get("runtime_matches_build_source").is_some());

    // Mutated live checkout keeps `source_tree_sha256` anchored to build hash while flagging drift & git_dirty!
    let tmp = AuditTempDir::new("m11_mutated");
    fs::create_dir_all(tmp.path().join("crv-rust/crates/demo/src")).unwrap();
    fs::write(
        tmp.path().join("crv-rust/crates/demo/src/lib.rs"),
        "pub fn modified() {}\n",
    )
    .unwrap();
    let (live_sha, live_cnt) = compute_source_tree_sha256(tmp.path());
    let fake_build_sha = "deadbeef".repeat(8);
    let (_, dirty, anchored_sha, anchored_cnt, _, _, _, rt_sha, rt_cnt, rt_matches) =
        assemble_core_provenance_with(
            tmp.path(),
            Some((fake_build_sha.as_str(), 999)),
            "locksha",
            "release",
            "x86_64-unknown-linux-gnu",
            None,
            Some(false),
            Some(false),
        );
    assert_eq!(anchored_sha, fake_build_sha);
    assert_eq!(anchored_cnt, 999);
    assert_eq!(rt_sha.as_deref(), Some(live_sha.as_str()));
    assert_eq!(rt_cnt, Some(live_cnt));
    assert_eq!(rt_matches, Some(false));
    assert!(
        dirty,
        "runtime checkout mismatch against build source must mark git_dirty=true"
    );

    // Consistency of resolve_git_dirty_with
    assert!(!resolve_git_dirty_with(None, Some(false), Some(false), Some(true)));
    assert!(resolve_git_dirty_with(None, Some(false), Some(true), Some(true)));
    assert!(resolve_git_dirty_with(None, Some(true), Some(false), Some(true)));
    assert!(resolve_git_dirty_with(None, None, Some(false), None));
    assert!(!resolve_git_dirty_with(Some("false"), None, Some(true), Some(false)));
    assert!(resolve_git_dirty_with(Some("true"), Some(false), Some(false), Some(true)));
}
