use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crv_bench::generators::SplitMix64;
use crv_bench::provenance::{
    ProcMemKib, collect_csv_provenance_comment, compute_latency_tails, discover_workspace_root,
    read_host_cpu_model, read_proc_status_kib, try_alloc_vec, write_csv_with_comment,
};
use crv_core::rqc::{LowerBound, UpperBound, helly_decide};
use crv_core::{
    CoreFormula, ExactRat, Interval, RightBound, Snapshot, compile_lia, compile_lra,
    try_eval_lia_plan, try_eval_plan,
};
use crv_cuda::{
    AdaptiveDispatcher, CpuSimBackend, ExecutionTarget, GpuBoundsMode, GpuTemporalBackend,
    HellyEventInput, marshal_partitioned_trace,
};
use crv_cuda_ffi::{CudaHardwareBackend, cuda_device_name, cuda_hardware_available};
use crv_parallel::{
    HellyContribution, HellyDeque, PartitionTuple, PartitionedTrace, ScanMode, SinceQueue,
    WindowBuffer, compile_online_lia, compile_online_lra, parallel_partitioned_temporal,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use rayon::prelude::*;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::config::{Z3BaselineConfig, Z3Logic, Z3Mode};
use crate::monitor::{IncrementalZ3Monitor, StepVerdict};
use crate::suite2::{
    try_gen_q_calib_helly, try_gen_q_cross_since, try_gen_q_fx_helly, try_gen_q_split_lia,
};

fn write_csv(
    path: &Path,
    prov_comment: &str,
    header: &[&str],
    rows: &[Vec<String>],
) -> Result<(), String> {
    write_csv_with_comment(path, Some(prov_comment), header, rows)
}

fn provenance_comment(gpu_label: &str) -> Result<String, String> {
    collect_csv_provenance_comment(
        &discover_workspace_root(),
        read_host_cpu_model(),
        gpu_label.to_string(),
    )
}

fn kib_to_mib(kib: u64) -> f64 {
    (kib as f64) / 1024.0
}

struct ProcMemSummary {
    process_peak_hwm_mib: f64,
    baseline_rss_mib: f64,
    post_rss_mib: f64,
    hwm_delta_kib: u64,
    hwm_delta_mib: f64,
    rss_delta_mib: f64,
}

fn summarize_proc_mem(mem0: &ProcMemKib, mem1: &ProcMemKib) -> ProcMemSummary {
    let hwm1 = mem1.vm_hwm_kib.max(mem1.vm_rss_kib);
    let hwm_delta_kib = hwm1.saturating_sub(mem0.vm_hwm_kib);
    let rss_delta_kib = mem1.vm_rss_kib.saturating_sub(mem0.vm_rss_kib);
    ProcMemSummary {
        process_peak_hwm_mib: kib_to_mib(hwm1),
        baseline_rss_mib: kib_to_mib(mem0.vm_rss_kib),
        post_rss_mib: kib_to_mib(mem1.vm_rss_kib),
        hwm_delta_kib,
        hwm_delta_mib: kib_to_mib(hwm_delta_kib),
        rss_delta_mib: kib_to_mib(rss_delta_kib),
    }
}

fn invoke_json_cell<T: DeserializeOwned>(
    worker_bin: &Path,
    subcmd: &str,
    desc: &str,
    args: &[&str],
) -> Result<T, String> {
    let out = Command::new(worker_bin)
        .arg(subcmd)
        .args(args)
        .output()
        .map_err(|e| format!("spawn {subcmd} `{}` ({desc}): {e}", worker_bin.display()))?;
    if !out.status.success() {
        return Err(format!(
            "{subcmd} ({desc}) failed (exit={:?}): {}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let stdout_s = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str::<T>(stdout_s.trim())
        .map_err(|e| format!("parse {subcmd} ({desc}) JSON: {e}"))
}

fn format_tail_cols_and_tput(lats_ns: &[u128]) -> ([String; 5], f64) {
    let tails = compute_latency_tails(lats_ns);
    let total_ns: u128 = lats_ns.iter().sum();
    let n = lats_ns.len();
    let amortized_us = if n > 0 {
        (total_ns as f64) / (n as f64) / 1000.0
    } else {
        0.0
    };
    let tput = if total_ns > 0 {
        (n as f64) * 1e9 / (total_ns as f64)
    } else {
        0.0
    };
    let cols = [
        format!("{:.3}", tails.p50_ns / 1000.0),
        format!("{:.3}", tails.p99_ns / 1000.0),
        format!("{:.3}", tails.p99_9_ns / 1000.0),
        format!("{:.3}", tails.max_ns / 1000.0),
        format!("{tput:.3}"),
    ];
    (cols, amortized_us)
}

// ============================================================================
// RQ2: Window Scaling (Fig 2a) & Per-Event Tail Trajectory (Fig 2b)
// ============================================================================

pub struct Rq2Config {
    pub windows: Vec<usize>,
    pub events: usize,
    pub tail_events: usize,
    pub timeout_ms: u32,
    pub rebuild_factor: usize,
}

fn window_span_rat(window_size: usize) -> ExactRat {
    ExactRat::from_i128(window_size.saturating_sub(1) as i128)
}

fn helly_horizon(window_size: usize) -> Interval {
    Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(window_span_rat(window_size)),
        left_open: false,
        right_open: false,
    }
}

/// Counts boolean verdict disagreements between a candidate monitor stream and a reference
/// stream, requiring matching lengths.
pub fn count_bool_parity_mismatches(candidate: &[bool], reference: &[bool]) -> usize {
    assert_eq!(
        candidate.len(),
        reference.len(),
        "candidate verdict length ({}) must match reference verdict length ({})",
        candidate.len(),
        reference.len()
    );
    candidate
        .iter()
        .zip(reference.iter())
        .filter(|(a, b)| a != b)
        .count()
}

/// Counts solved Z3 `StepVerdict` disagreements against a boolean reference stream.
/// When `z3_complete == true` (non-truncated full run), `z3_verdicts.len()` must match
/// `reference.len()` and any missing verdicts (`reference.len().abs_diff(z3_verdicts.len())`)
/// are counted as mismatches; when `z3_complete == false` (explicitly timed-out prefix run),
/// only the solved prefix `0..z3_verdicts.len()` is compared (`z3_verdicts.len() <= reference.len()`).
pub fn count_z3_parity_mismatches(
    z3_verdicts: &[StepVerdict],
    reference: &[bool],
    z3_complete: bool,
) -> usize {
    assert!(
        z3_verdicts.len() <= reference.len(),
        "z3 verdict count ({}) must not exceed reference verdict length ({})",
        z3_verdicts.len(),
        reference.len()
    );
    let prefix_mismatches = z3_verdicts
        .iter()
        .zip(reference.iter())
        .filter(|(zv, ref_b)| zv.as_bool().is_some_and(|zb| zb != **ref_b))
        .count();
    if z3_complete {
        prefix_mismatches + reference.len().abs_diff(z3_verdicts.len())
    } else {
        prefix_mismatches
    }
}

/// Counts per-step disagreements of a boolean candidate against a matching-length reference oracle
/// and Z3 verdicts (`z3_verdicts.len() <= reference.len()`). When `z3_complete == true`, any step
/// lacking a Z3 verdict (`i >= z3_verdicts.len()`) is also counted as a mismatch.
pub fn count_online_vs_ref_and_z3(
    candidate: &[bool],
    reference: &[bool],
    z3_verdicts: &[StepVerdict],
    z3_complete: bool,
) -> usize {
    assert_eq!(
        candidate.len(),
        reference.len(),
        "candidate verdict length ({}) must match reference verdict length ({})",
        candidate.len(),
        reference.len()
    );
    assert!(
        z3_verdicts.len() <= reference.len(),
        "z3 verdict count ({}) must not exceed reference verdict length ({})",
        z3_verdicts.len(),
        reference.len()
    );
    let n = candidate.len();
    let mut mismatches = 0usize;
    for i in 0..n {
        let ref_mismatch = candidate[i] != reference[i];
        let z3_mismatch = match z3_verdicts.get(i) {
            Some(zv) => zv.as_bool().is_some_and(|zb| zb != candidate[i]),
            None => z3_complete,
        };
        if ref_mismatch || z3_mismatch {
            mismatches += 1;
        }
    }
    mismatches
}

fn fold_helly_bounds(ev: &HellyEventInput) -> (Option<LowerBound>, Option<UpperBound>) {
    let mut best_lo: Option<LowerBound> = None;
    for lb in &ev.lowers {
        if let LowerBound::Finite { .. } = lb {
            best_lo = Some(match best_lo {
                None => lb.clone(),
                Some(cur) => cur.max_bound(lb),
            });
        }
    }
    let mut best_ub: Option<UpperBound> = None;
    for ub in &ev.uppers {
        if let UpperBound::Finite { .. } = ub {
            best_ub = Some(match best_ub {
                None => ub.clone(),
                Some(cur) => cur.min_bound(ub),
            });
        }
    }
    (best_lo, best_ub)
}

fn dedup_excluded(excluded: &[ExactRat]) -> Vec<ExactRat> {
    let mut unique: Vec<ExactRat> = Vec::with_capacity(excluded.len());
    for ex in excluded {
        if !unique.iter().any(|existing| existing.eq_rat(ex)) {
            unique.push(ex.clone());
        }
    }
    unique
}

fn push_event_contribs(ts: &ExactRat, ev: &HellyEventInput, out: &mut Vec<HellyContribution>) {
    let (opt_lower, opt_upper) = fold_helly_bounds(ev);
    if !ev.guard_ok {
        out.push(HellyContribution {
            ts: ts.clone(),
            guard_ok: false,
            opt_lower,
            opt_upper,
            opt_excl: None,
        });
        return;
    }
    let unique_excl = dedup_excluded(&ev.excluded);
    if unique_excl.is_empty() {
        out.push(HellyContribution {
            ts: ts.clone(),
            guard_ok: true,
            opt_lower,
            opt_upper,
            opt_excl: None,
        });
        return;
    }
    let last_idx = unique_excl.len() - 1;
    for (idx, ex) in unique_excl.into_iter().enumerate() {
        if idx < last_idx {
            out.push(HellyContribution {
                ts: ts.clone(),
                guard_ok: true,
                opt_lower: None,
                opt_upper: None,
                opt_excl: Some(ex),
            });
        } else {
            out.push(HellyContribution {
                ts: ts.clone(),
                guard_ok: true,
                opt_lower: opt_lower.clone(),
                opt_upper: opt_upper.clone(),
                opt_excl: Some(ex),
            });
        }
    }
}

pub fn helly_stream_to_contribs(stream: &[(ExactRat, HellyEventInput)]) -> Vec<HellyContribution> {
    let mut out = Vec::with_capacity(stream.len());
    for (ts, ev) in stream {
        push_event_contribs(ts, ev, &mut out);
    }
    out
}

pub fn run_helly_agentic(
    stream: &[(ExactRat, HellyEventInput)],
    window_size: usize,
) -> (Vec<u128>, Vec<bool>) {
    let mut deque = HellyDeque::new(window_span_rat(window_size));
    let mut lats = Vec::with_capacity(stream.len());
    let mut verdicts = Vec::with_capacity(stream.len());
    let mut scratch = Vec::with_capacity(4);
    for (ts, ev) in stream {
        let t0 = Instant::now();
        scratch.clear();
        push_event_contribs(ts, ev, &mut scratch);
        let mut sat = true;
        for c in &scratch {
            sat = deque.step_in_place(c);
        }
        lats.push(t0.elapsed().as_nanos());
        verdicts.push(sat);
    }
    (lats, verdicts)
}

fn summarize_z3_row(
    workload: &str,
    mode: Z3Mode,
    window_size: usize,
    mon: &IncrementalZ3Monitor,
) -> Vec<String> {
    let m = mon.metrics_snapshot(workload, window_size);
    let actual_events = mon.recorder().total_events;
    let amortized_us = if actual_events > 0 {
        let total_ns: u128 = mon.recorder().event_latencies_ns.iter().sum();
        (total_ns as f64) / (actual_events as f64) / 1000.0
    } else {
        0.0
    };
    vec![
        workload.to_string(),
        mode.label().to_string(),
        window_size.to_string(),
        actual_events.to_string(),
        format!("{amortized_us:.3}"),
        format!("{:.3}", m.per_event_p50_us),
        format!("{:.3}", m.per_event_p99_us),
        format!("{:.3}", m.per_event_p999_us),
        format!("{:.3}", m.per_event_max_us),
        format!("{:.3}", m.throughput_events_per_sec),
        format!("{:.6}", m.timeout_rate),
        m.rebuild_count.to_string(),
        format!("{:.3}", m.peak_rss_mib),
        m.parity_mismatch.to_string(),
    ]
}

fn format_agentic_lat_row(
    workload: &str,
    window_size: usize,
    lats_ns: &[u128],
    peak_rss_mib: f64,
    z3_peak_hwm_mib: Option<f64>,
    parity_mismatch: usize,
) -> Vec<String> {
    let ([p50, p99, p999, max, tput], amortized_us) = format_tail_cols_and_tput(lats_ns);
    let z3_hwm_col = match z3_peak_hwm_mib {
        Some(v) => format!("{v:.3}"),
        None => "NA".to_string(),
    };
    vec![
        workload.to_string(),
        "agentic-rv".to_string(),
        window_size.to_string(),
        lats_ns.len().to_string(),
        format!("{amortized_us:.3}"),
        p50,
        p99,
        p999,
        max,
        tput,
        "0.000000".to_string(),
        "0".to_string(),
        format!("{peak_rss_mib:.3}"),
        z3_hwm_col,
        parity_mismatch.to_string(),
    ]
}

fn run_helly_z3(
    workload: &str,
    stream: &[(ExactRat, HellyEventInput)],
    window_size: usize,
    mode: Z3Mode,
    timeout_ms: u32,
    rebuild_factor: usize,
    record_tail: bool,
    ref_verdicts: &[bool],
) -> Result<(Vec<String>, Vec<StepVerdict>, Vec<Vec<String>>, bool), String> {
    let cfg = Z3BaselineConfig {
        mode,
        logic: if mode == Z3Mode::IncQf {
            Z3Logic::QfLra
        } else {
            Z3Logic::Lra
        },
        rebuild_factor,
        min_rebuild_cap: 64,
        timeout_ms,
    };
    cfg.validate(stream.len())?;
    let horizon = helly_horizon(window_size);
    let mut mon = IncrementalZ3Monitor::try_new(cfg)?;
    let mut tail_rows = Vec::new();
    let mut verdicts = Vec::with_capacity(stream.len());
    let mut prev_rebuilds = 0usize;
    let max_cell_ns: u128 = 8_000_000_000; // 8s safety cap per cell for runaway QE
    let cell_start = Instant::now();
    let mut timed_out = false;

    for (idx, (ts, ev)) in stream.iter().enumerate() {
        let t0 = Instant::now();
        let v = mon.step_helly_event(ts.clone(), &horizon, ev)?;
        let lat_ns = t0.elapsed().as_nanos();
        if let Some(zb) = v.as_bool() {
            if let Some(&ref_b) = ref_verdicts.get(idx) {
                if zb != ref_b {
                    mon.record_parity_mismatch();
                }
            }
        }
        verdicts.push(v);
        let cur_rebuilds = mon.rebuild_count();
        let rebuilt = cur_rebuilds > prev_rebuilds;
        prev_rebuilds = cur_rebuilds;

        if record_tail {
            let v_str = match v {
                StepVerdict::Sat => "Sat",
                StepVerdict::Unsat => "Unsat",
                StepVerdict::Timeout => "Timeout",
                StepVerdict::Unknown => "Unknown",
            };
            tail_rows.push(vec![
                workload.to_string(),
                mode.label().to_string(),
                window_size.to_string(),
                idx.to_string(),
                format!("{:.3}", (lat_ns as f64) / 1000.0),
                v_str.to_string(),
                rebuilt.to_string(),
            ]);
        }

        if mode == Z3Mode::IncQe
            && cell_start.elapsed().as_nanos() > max_cell_ns
            && idx >= 10
            && idx + 1 < stream.len()
        {
            timed_out = true;
            break;
        }
    }

    if !timed_out {
        for _ in 0..ref_verdicts.len().abs_diff(verdicts.len()) {
            mon.record_parity_mismatch();
        }
    }

    let summary_row = summarize_z3_row(workload, mode, window_size, &mon);
    Ok((summary_row, verdicts, tail_rows, timed_out))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Rq2MemCellResult {
    pub workload: String,
    pub engine: String,
    pub window_size: usize,
    pub events: usize,
    pub process_peak_hwm_mib: f64,
    pub z3_peak_hwm_mib: Option<f64>,
    pub baseline_rss_mib: f64,
    pub post_rss_mib: f64,
    pub timed_out: bool,
    pub metrics_prefix_cols: Vec<String>,
    pub verdicts: Vec<Option<bool>>,
}

impl Rq2MemCellResult {
    pub fn to_json_string(&self) -> String {
        serde_json::to_string(self).expect("serialize Rq2MemCellResult")
    }
}

fn step_verdict_to_opt(v: StepVerdict) -> Option<bool> {
    v.as_bool()
}

fn opt_to_step_verdict(v: Option<bool>) -> StepVerdict {
    match v {
        Some(true) => StepVerdict::Sat,
        Some(false) => StepVerdict::Unsat,
        None => StepVerdict::Timeout,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_rq2_mem_cell(
    workload: &str,
    engine: &str,
    window_size: usize,
    events: usize,
    mem0: &ProcMemKib,
    mem1: &ProcMemKib,
    is_z3: bool,
    timed_out: bool,
    row_cols: &[String],
    verdicts: Vec<Option<bool>>,
) -> Rq2MemCellResult {
    let mem = summarize_proc_mem(mem0, mem1);
    Rq2MemCellResult {
        workload: workload.to_string(),
        engine: engine.to_string(),
        window_size,
        events,
        process_peak_hwm_mib: mem.process_peak_hwm_mib,
        z3_peak_hwm_mib: is_z3.then_some(mem.process_peak_hwm_mib),
        baseline_rss_mib: mem.baseline_rss_mib,
        post_rss_mib: mem.post_rss_mib,
        timed_out,
        metrics_prefix_cols: row_cols[..12].to_vec(),
        verdicts,
    }
}

fn run_online_steps<F>(n: usize, mut step_fn: F) -> Result<(Vec<u128>, Vec<Option<bool>>), String>
where
    F: FnMut(usize) -> Result<bool, String>,
{
    let mut lats = Vec::with_capacity(n);
    let mut verdicts = Vec::with_capacity(n);
    for i in 0..n {
        let t0 = Instant::now();
        let ans = step_fn(i)?;
        lats.push(t0.elapsed().as_nanos());
        verdicts.push(Some(ans));
    }
    Ok((lats, verdicts))
}

pub fn run_rq2_mem_cell(
    workload: &str,
    engine: &str,
    window_size: usize,
    events: usize,
    timeout_ms: u32,
    rebuild_factor: usize,
) -> Result<Rq2MemCellResult, String> {
    if window_size == 0 || events == 0 || timeout_ms == 0 || rebuild_factor == 0 {
        return Err(
            "rq2-mem-cell --window, --events, --timeout-ms, and --rebuild-factor must all be > 0"
                .to_string(),
        );
    }
    Z3BaselineConfig {
        mode: Z3Mode::IncQf,
        logic: Z3Logic::QfLra,
        rebuild_factor,
        min_rebuild_cap: 64,
        timeout_ms,
    }
    .validate(events)?;

    let z3_mode_opt = match engine {
        "agentic-rv" => None,
        "Z3-Inc-QF" | "z3-inc-qf" => Some(Z3Mode::IncQf),
        "Z3-Inc-QE" | "z3-inc-qe" => Some(Z3Mode::IncQe),
        other => {
            return Err(format!(
                "unsupported rq2-mem-cell engine `{other}`; expected `agentic-rv`, `Z3-Inc-QF`, or `Z3-Inc-QE`"
            ));
        }
    };

    match (workload, z3_mode_opt) {
        ("Q-FX", None) | ("Q-CALIB", None) => {
            let stream = if workload == "Q-FX" {
                try_gen_q_fx_helly(101, events, window_size)?
            } else {
                try_gen_q_calib_helly(202, events, window_size)?
            };
            let mem0 = read_proc_status_kib();
            let (lats, verdicts) = run_helly_agentic(&stream, window_size);
            let mem1 = read_proc_status_kib();
            let row = format_agentic_lat_row(workload, window_size, &lats, 0.0, None, 0);
            Ok(build_rq2_mem_cell(
                workload,
                "agentic-rv",
                window_size,
                stream.len(),
                &mem0,
                &mem1,
                false,
                false,
                &row,
                verdicts.into_iter().map(Some).collect(),
            ))
        }
        ("Q-FX", Some(mode)) | ("Q-CALIB", Some(mode)) => {
            if workload == "Q-CALIB" && mode == Z3Mode::IncQe {
                return Err("Q-CALIB rq2-mem-cell expects Z3-Inc-QF".to_string());
            }
            let stream = if workload == "Q-FX" {
                let len = if mode == Z3Mode::IncQe {
                    events.min(120)
                } else {
                    events
                };
                try_gen_q_fx_helly(101, len, window_size)?
            } else {
                try_gen_q_calib_helly(202, events, window_size)?
            };
            let mem0 = read_proc_status_kib();
            let (sum_row, z3_vs, _, timed_out) = run_helly_z3(
                workload,
                &stream,
                window_size,
                mode,
                timeout_ms,
                rebuild_factor,
                false,
                &[],
            )?;
            let mem1 = read_proc_status_kib();
            Ok(build_rq2_mem_cell(
                workload,
                mode.label(),
                window_size,
                z3_vs.len(),
                &mem0,
                &mem1,
                true,
                timed_out,
                &sum_row,
                z3_vs.into_iter().map(step_verdict_to_opt).collect(),
            ))
        }
        ("Q-CROSS", None) => {
            let cross_n = events.min(300);
            let (iv, lhs, rhs, cross_trace) = try_gen_q_cross_since(303, cross_n, window_size)?;
            let full_cross = CoreFormula::ExR(Box::new(CoreFormula::Since(
                iv,
                Box::new(lhs),
                Box::new(rhs),
            )));
            let mem0 = read_proc_status_kib();
            let mut online_lra = compile_online_lra(&full_cross)
                .map_err(|e| format!("compile_online_lra Q-CROSS: {e:?}"))?;
            let (lats, verdicts) = run_online_steps(cross_n, |i| {
                online_lra
                    .step(cross_trace.ts()[i].clone(), cross_trace.snapshots()[i].clone())
                    .map_err(|e| format!("Q-CROSS online step {i}: {e:?}"))
            })?;
            let mem1 = read_proc_status_kib();
            let row = format_agentic_lat_row(workload, window_size, &lats, 0.0, None, 0);
            Ok(build_rq2_mem_cell(
                workload,
                "agentic-rv",
                window_size,
                cross_n,
                &mem0,
                &mem1,
                false,
                false,
                &row,
                verdicts,
            ))
        }
        ("Q-CROSS", Some(Z3Mode::IncQf)) => {
            let cross_n = events.min(300);
            let (iv, lhs, rhs, cross_trace) = try_gen_q_cross_since(303, cross_n, window_size)?;
            let adom = cross_trace.active_domain_values();
            let cross_z3_budget = cross_n.min(150);
            let mem0 = read_proc_status_kib();
            let cfg = Z3BaselineConfig {
                mode: Z3Mode::IncQf,
                logic: Z3Logic::QfLra,
                rebuild_factor,
                min_rebuild_cap: 64,
                timeout_ms,
            };
            cfg.validate(cross_z3_budget)?;
            let mut mon_cross = IncrementalZ3Monitor::try_new(cfg)?;
            let start_cross = Instant::now();
            let mut z3_vs = Vec::with_capacity(cross_z3_budget);
            let mut timed_out = false;
            for i in 0..cross_z3_budget {
                let zv = mon_cross.step_since_shared(
                    cross_trace.ts()[i].clone(),
                    &iv,
                    &lhs,
                    &rhs,
                    &cross_trace.snapshots()[i],
                    &adom,
                    &[],
                )?;
                z3_vs.push(zv);
                if start_cross.elapsed().as_secs() >= 5 && i + 1 < cross_z3_budget {
                    timed_out = true;
                    break;
                }
            }
            let mem1 = read_proc_status_kib();
            let sum_row = summarize_z3_row(workload, Z3Mode::IncQf, window_size, &mon_cross);
            Ok(build_rq2_mem_cell(
                workload,
                Z3Mode::IncQf.label(),
                window_size,
                z3_vs.len(),
                &mem0,
                &mem1,
                true,
                timed_out,
                &sum_row,
                z3_vs.into_iter().map(step_verdict_to_opt).collect(),
            ))
        }
        ("Q-CROSS", Some(Z3Mode::IncQe)) => {
            let cross_n = events.min(300);
            let (iv, lhs, rhs, cross_trace) = try_gen_q_cross_since(303, cross_n, window_size)?;
            let full_cross = CoreFormula::ExR(Box::new(CoreFormula::Since(
                iv,
                Box::new(lhs),
                Box::new(rhs),
            )));
            let cross_qe_budget = cross_n.min(80);
            let mem0 = read_proc_status_kib();
            let cfg = Z3BaselineConfig {
                mode: Z3Mode::IncQe,
                logic: Z3Logic::Lra,
                rebuild_factor,
                min_rebuild_cap: 64,
                timeout_ms,
            };
            cfg.validate(cross_qe_budget)?;
            let mut mon_cross = IncrementalZ3Monitor::try_new(cfg)?;
            let start_cross = Instant::now();
            let mut z3_vs = Vec::with_capacity(cross_qe_budget);
            let mut timed_out = false;
            for i in 0..cross_qe_budget {
                let zv = mon_cross.step_core_at(&full_cross, &cross_trace, i, &[]);
                z3_vs.push(zv);
                if start_cross.elapsed().as_secs() >= 5 && i >= 10 && i + 1 < cross_qe_budget {
                    timed_out = true;
                    break;
                }
            }
            let mem1 = read_proc_status_kib();
            let sum_row = summarize_z3_row(workload, Z3Mode::IncQe, window_size, &mon_cross);
            Ok(build_rq2_mem_cell(
                workload,
                Z3Mode::IncQe.label(),
                window_size,
                z3_vs.len(),
                &mem0,
                &mem1,
                true,
                timed_out,
                &sum_row,
                z3_vs.into_iter().map(step_verdict_to_opt).collect(),
            ))
        }
        ("Q-SPLIT", None) => {
            let split_n = events.min(200);
            let (lia_f, lia_trace) = try_gen_q_split_lia(404, split_n, window_size)?;
            let mem0 = read_proc_status_kib();
            let mut online_lia = compile_online_lia(&lia_f)
                .map_err(|e| format!("compile_online_lia Q-SPLIT: {e:?}"))?;
            let (lats, verdicts) = run_online_steps(split_n, |i| {
                online_lia
                    .step(lia_trace.ts()[i].clone(), lia_trace.snapshots()[i].clone())
                    .map_err(|e| format!("Q-SPLIT online step {i}: {e:?}"))
            })?;
            let mem1 = read_proc_status_kib();
            let row = format_agentic_lat_row(workload, window_size, &lats, 0.0, None, 0);
            Ok(build_rq2_mem_cell(
                workload,
                "agentic-rv",
                window_size,
                split_n,
                &mem0,
                &mem1,
                false,
                false,
                &row,
                verdicts,
            ))
        }
        ("Q-SPLIT", Some(Z3Mode::IncQe)) => {
            let split_n = events.min(200);
            let (lia_f, lia_trace) = try_gen_q_split_lia(404, split_n, window_size)?;
            let split_z3_budget = split_n.min(80);
            let mem0 = read_proc_status_kib();
            let cfg = Z3BaselineConfig {
                mode: Z3Mode::IncQe,
                logic: Z3Logic::Lia,
                rebuild_factor,
                min_rebuild_cap: 64,
                timeout_ms,
            };
            cfg.validate(split_z3_budget)?;
            let mut mon_lia = IncrementalZ3Monitor::try_new(cfg)?;
            let start_lia = Instant::now();
            let mut z3_vs = Vec::with_capacity(split_z3_budget);
            let mut timed_out = false;
            for i in 0..split_z3_budget {
                let zv = mon_lia.step_int_at(&lia_f, &lia_trace, i, &[]);
                z3_vs.push(zv);
                if start_lia.elapsed().as_secs() >= 5 && i >= 10 && i + 1 < split_z3_budget {
                    timed_out = true;
                    break;
                }
            }
            let mem1 = read_proc_status_kib();
            let sum_row = summarize_z3_row(workload, Z3Mode::IncQe, window_size, &mon_lia);
            Ok(build_rq2_mem_cell(
                workload,
                Z3Mode::IncQe.label(),
                window_size,
                z3_vs.len(),
                &mem0,
                &mem1,
                true,
                timed_out,
                &sum_row,
                z3_vs.into_iter().map(step_verdict_to_opt).collect(),
            ))
        }
        (w, eng) => Err(format!(
            "unsupported rq2-mem-cell combination workload=`{w}` engine=`{eng:?}`"
        )),
    }
}

fn invoke_rq2_mem_subprocess(
    worker_bin: &Path,
    workload: &str,
    engine: &str,
    window_size: usize,
    events: usize,
    timeout_ms: u32,
    rebuild_factor: usize,
) -> Result<Rq2MemCellResult, String> {
    let w_str = window_size.to_string();
    let ev_str = events.to_string();
    let to_str = timeout_ms.to_string();
    let rf_str = rebuild_factor.to_string();
    let res: Rq2MemCellResult = invoke_json_cell(
        worker_bin,
        "rq2-mem-cell",
        &format!("{workload}/{engine}, w={window_size}"),
        &[
            "--workload",
            workload,
            "--engine",
            engine,
            "--window",
            &w_str,
            "--events",
            &ev_str,
            "--timeout-ms",
            &to_str,
            "--rebuild-factor",
            &rf_str,
        ],
    )?;
    if res.metrics_prefix_cols.len() != 12 {
        return Err(format!(
            "expected 12 `metrics_prefix_cols`, got {}",
            res.metrics_prefix_cols.len()
        ));
    }
    Ok(res)
}

fn assemble_rq2_scaling_row(cell: &Rq2MemCellResult, parity_mismatch: usize) -> Vec<String> {
    let mut row = cell.metrics_prefix_cols.clone();
    row.push(format!("{:.3}", cell.process_peak_hwm_mib));
    row.push(match cell.z3_peak_hwm_mib {
        Some(v) => format!("{v:.3}"),
        None => "NA".to_string(),
    });
    row.push(parity_mismatch.to_string());
    row
}

fn eval_rq2_z3_cell(
    worker_bin: &Path,
    workload: &str,
    engine: &str,
    window_size: usize,
    cfg: &Rq2Config,
    ref_slice: &[bool],
) -> Result<(Vec<StepVerdict>, bool, Vec<String>), String> {
    let cell = invoke_rq2_mem_subprocess(
        worker_bin,
        workload,
        engine,
        window_size,
        cfg.events,
        cfg.timeout_ms,
        cfg.rebuild_factor,
    )?;
    let sv: Vec<StepVerdict> = cell.verdicts.iter().copied().map(opt_to_step_verdict).collect();
    let mm = count_z3_parity_mismatches(&sv, ref_slice, !cell.timed_out);
    let row = assemble_rq2_scaling_row(&cell, mm);
    Ok((sv, cell.timed_out, row))
}

fn run_rq2_workload_cells(
    worker_bin: &Path,
    workload: &str,
    window_size: usize,
    cfg: &Rq2Config,
    ref_verdicts: &[bool],
    primary_z3: Option<(&str, usize)>,
    scaling_rows: &mut Vec<Vec<String>>,
) -> Result<(), String> {
    let ag_cell = invoke_rq2_mem_subprocess(
        worker_bin,
        workload,
        "agentic-rv",
        window_size,
        cfg.events,
        cfg.timeout_ms,
        cfg.rebuild_factor,
    )?;
    let ag_verdicts: Vec<bool> = ag_cell
        .verdicts
        .iter()
        .map(|o| o.ok_or_else(|| format!("missing bool verdict from {workload} agentic-rv")))
        .collect::<Result<Vec<_>, _>>()?;

    if let Some((z3_engine, z3_budget)) = primary_z3 {
        let (z3_sv, z3_timed_out, z3_row) = eval_rq2_z3_cell(
            worker_bin,
            workload,
            z3_engine,
            window_size,
            cfg,
            &ref_verdicts[..z3_budget],
        )?;
        let ag_mm = count_online_vs_ref_and_z3(
            &ag_verdicts[..z3_budget],
            &ref_verdicts[..z3_budget],
            &z3_sv,
            !z3_timed_out,
        ) + count_bool_parity_mismatches(
            &ag_verdicts[z3_budget..],
            &ref_verdicts[z3_budget..],
        );
        scaling_rows.push(assemble_rq2_scaling_row(&ag_cell, ag_mm));
        scaling_rows.push(z3_row);
    } else {
        let ag_mm = count_bool_parity_mismatches(&ag_verdicts, ref_verdicts);
        scaling_rows.push(assemble_rq2_scaling_row(&ag_cell, ag_mm));
    }
    Ok(())
}

pub fn run_bench_rq2(cfg: &Rq2Config, out_dir: &Path) -> Result<(), String> {
    run_bench_rq2_with_bin(cfg, out_dir, None)
}

pub fn run_bench_rq2_with_bin(
    cfg: &Rq2Config,
    out_dir: &Path,
    worker_bin: Option<&Path>,
) -> Result<(), String> {
    if cfg.windows.is_empty() || cfg.windows.contains(&0) {
        return Err("Rq2Config.windows must be non-empty and all > 0".to_string());
    }
    if cfg.events == 0 {
        return Err("Rq2Config.events must be > 0".to_string());
    }
    if cfg.tail_events == 0 {
        return Err("Rq2Config.tail_events must be > 0".to_string());
    }
    if cfg.timeout_ms == 0 {
        return Err("Rq2Config.timeout_ms must be > 0".to_string());
    }
    if cfg.rebuild_factor == 0 {
        return Err("Rq2Config.rebuild_factor must be > 0".to_string());
    }
    Z3BaselineConfig {
        mode: Z3Mode::IncQf,
        logic: Z3Logic::QfLra,
        rebuild_factor: cfg.rebuild_factor,
        min_rebuild_cap: 64,
        timeout_ms: cfg.timeout_ms,
    }
    .validate(cfg.events.max(cfg.tail_events))?;
    let _ = try_alloc_vec::<(ExactRat, HellyEventInput)>(cfg.events, "Rq2Config.events")?;
    let _ = try_alloc_vec::<(ExactRat, HellyEventInput)>(cfg.tail_events, "Rq2Config.tail_events")?;

    let resolved_worker = resolve_worker_bin(worker_bin)?;
    let prov_comment = provenance_comment("cpu")?;
    let mut scaling_rows = Vec::new();
    let mut tail_rows = Vec::new();

    for &w in &cfg.windows {
        let fx_stream = try_gen_q_fx_helly(101, cfg.events, w)?;
        let fx_events: Vec<HellyEventInput> = fx_stream.iter().map(|(_, ev)| ev.clone()).collect();
        let fx_naive = eval_naive_event_stream_rescan(&fx_events, w);
        run_rq2_workload_cells(
            &resolved_worker,
            "Q-FX",
            w,
            cfg,
            &fx_naive,
            Some(("Z3-Inc-QF", fx_naive.len())),
            &mut scaling_rows,
        )?;
        if w <= 100 {
            let qe_len = cfg.events.min(120);
            let (_, _, qe_row) = eval_rq2_z3_cell(
                &resolved_worker,
                "Q-FX",
                "Z3-Inc-QE",
                w,
                cfg,
                &fx_naive[..qe_len],
            )?;
            scaling_rows.push(qe_row);
        }

        let cal_stream = try_gen_q_calib_helly(202, cfg.events, w)?;
        let cal_events: Vec<HellyEventInput> = cal_stream.iter().map(|(_, ev)| ev.clone()).collect();
        let cal_naive = eval_naive_event_stream_rescan(&cal_events, w);
        run_rq2_workload_cells(
            &resolved_worker,
            "Q-CALIB",
            w,
            cfg,
            &cal_naive,
            Some(("Z3-Inc-QF", cal_naive.len())),
            &mut scaling_rows,
        )?;

        let cross_n = cfg.events.min(300);
        let (iv, lhs, rhs, cross_trace) = try_gen_q_cross_since(303, cross_n, w)?;
        let past_h = window_span_rat(w);
        let full_cross = CoreFormula::ExR(Box::new(CoreFormula::Since(
            iv,
            Box::new(lhs),
            Box::new(rhs),
        )));
        let cross_plan = compile_lra(&full_cross).map_err(|e| format!("compile Q-CROSS: {e:?}"))?;
        let mut cross_ref_verdicts = Vec::with_capacity(cross_n);
        for i in 0..cross_n {
            let (sliced, anchor) = cross_trace.slice_trace(i, &past_h, &ExactRat::zero());
            let v = try_eval_plan(&cross_plan, &sliced, anchor, &[])
                .map_err(|e| format!("Q-CROSS try_eval_plan {i}: {e:?}"))?;
            cross_ref_verdicts.push(v);
        }
        run_rq2_workload_cells(
            &resolved_worker,
            "Q-CROSS",
            w,
            cfg,
            &cross_ref_verdicts,
            Some(("Z3-Inc-QF", cross_n.min(150))),
            &mut scaling_rows,
        )?;
        if w <= 100 {
            let qe_len = cross_n.min(80);
            let (_, _, qe_row) = eval_rq2_z3_cell(
                &resolved_worker,
                "Q-CROSS",
                "Z3-Inc-QE",
                w,
                cfg,
                &cross_ref_verdicts[..qe_len],
            )?;
            scaling_rows.push(qe_row);
        }

        let split_n = cfg.events.min(200);
        let (lia_f, lia_trace) = try_gen_q_split_lia(404, split_n, w)?;
        let lia_plan = compile_lia(&lia_f).map_err(|e| format!("compile Q-SPLIT: {e:?}"))?;
        let mut split_ref_verdicts = Vec::with_capacity(split_n);
        for i in 0..split_n {
            let (sliced, anchor) = lia_trace.slice_trace(i, &past_h, &ExactRat::zero());
            let v = try_eval_lia_plan(&lia_plan, &sliced, anchor, &[])
                .map_err(|e| format!("Q-SPLIT try_eval_lia_plan {i}: {e:?}"))?;
            split_ref_verdicts.push(v);
        }
        run_rq2_workload_cells(
            &resolved_worker,
            "Q-SPLIT",
            w,
            cfg,
            &split_ref_verdicts,
            (w <= 500).then_some(("Z3-Inc-QE", split_n.min(80))),
            &mut scaling_rows,
        )?;
    }

    // Fig 2(b) Per-Event Tail Trajectory over tail_events
    let tail_w = 100usize;
    let tail_stream = try_gen_q_fx_helly(777, cfg.tail_events, tail_w)?;
    let tail_events: Vec<HellyEventInput> = tail_stream.iter().map(|(_, ev)| ev.clone()).collect();
    let tail_naive = eval_naive_event_stream_rescan(&tail_events, tail_w);
    let mut dq = HellyDeque::new(window_span_rat(tail_w));
    let mut scratch = Vec::with_capacity(4);
    for (idx, (ts, ev)) in tail_stream.iter().enumerate() {
        let t0 = Instant::now();
        scratch.clear();
        push_event_contribs(ts, ev, &mut scratch);
        let mut sat = true;
        for c in &scratch {
            sat = dq.step_in_place(c);
        }
        let lat_ns = t0.elapsed().as_nanos();
        tail_rows.push(vec![
            "Q-FX".to_string(),
            "agentic-rv".to_string(),
            tail_w.to_string(),
            idx.to_string(),
            format!("{:.3}", (lat_ns as f64) / 1000.0),
            if sat { "Sat" } else { "Unsat" }.to_string(),
            "false".to_string(),
        ]);
    }
    let (_, _, z3_qf_tail, _) = run_helly_z3(
        "Q-FX",
        &tail_stream,
        tail_w,
        Z3Mode::IncQf,
        cfg.timeout_ms,
        cfg.rebuild_factor,
        true,
        &tail_naive,
    )?;
    tail_rows.extend(z3_qf_tail);

    let qe_tail_n = cfg.tail_events.min(120);
    let qe_tail_naive = eval_naive_event_stream_rescan(&tail_events[..qe_tail_n], 6);
    let (_, _, z3_qe_tail, _) = run_helly_z3(
        "Q-FX",
        &tail_stream[..qe_tail_n],
        6,
        Z3Mode::IncQe,
        cfg.timeout_ms,
        cfg.rebuild_factor,
        true,
        &qe_tail_naive,
    )?;
    tail_rows.extend(z3_qe_tail);

    write_csv(
        &out_dir.join("rq2_window_scaling.csv"),
        &prov_comment,
        &[
            "workload",
            "engine",
            "window_size",
            "events",
            "amortized_us",
            "p50_us",
            "p99_us",
            "p999_us",
            "max_us",
            "throughput_ev_s",
            "timeout_rate",
            "rebuild_count",
            "peak_rss_mib",
            "z3_peak_hwm_mib",
            "parity_mismatch",
        ],
        &scaling_rows,
    )?;

    write_csv(
        &out_dir.join("rq2_tail_trace.csv"),
        &prov_comment,
        &[
            "workload",
            "engine",
            "window_size",
            "event_idx",
            "latency_us",
            "verdict",
            "rebuilt",
        ],
        &tail_rows,
    )?;

    Ok(())
}

// ============================================================================
// RQ3: Multi-Tenant Throughput & Memory Scaling (Fig 3a, 3b)
// ============================================================================

pub struct Rq3Config {
    pub tenants: Vec<usize>,
    pub events_per_tenant: usize,
    pub z3_max_tenants: usize,
    pub long_n: usize,
    pub cuda_hw: bool,
}

fn build_partitioned_trace(
    tenants: usize,
    events_per_tenant: usize,
) -> Result<(PartitionedTrace, Interval, usize), String> {
    if tenants == 0 || events_per_tenant == 0 {
        return Err("tenants and events_per_tenant must both be > 0".to_string());
    }
    let total = tenants
        .checked_mul(events_per_tenant)
        .ok_or_else(|| format!("tenants ({tenants}) * events_per_tenant ({events_per_tenant}) overflows usize"))?;
    let iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(10)),
        left_open: false,
        right_open: false,
    };
    let mut rng = SplitMix64(555 ^ (tenants as u64));
    let mut cur_per_seg = try_alloc_vec::<ExactRat>(tenants, "build_partitioned_trace.cur_per_seg")?;
    cur_per_seg.resize(tenants, ExactRat::zero());
    let mut keys = try_alloc_vec(total, "build_partitioned_trace.keys")?;
    let mut ts = try_alloc_vec(total, "build_partitioned_trace.ts")?;
    let mut theta = try_alloc_vec(total, "build_partitioned_trace.theta")?;
    let mut eta = try_alloc_vec(total, "build_partitioned_trace.eta")?;

    for _round in 0..events_per_tenant {
        for seg in 0..tenants {
            let delta = ExactRat::new(rng.gen_range_i64(1, 3) as i128, 1);
            cur_per_seg[seg] = cur_per_seg[seg].add(&delta);
            keys.push(PartitionTuple(vec![format!("tenant_{seg}")]));
            ts.push(cur_per_seg[seg].clone());
            theta.push(rng.gen_bool(4, 5));
            eta.push(rng.gen_bool(1, 4));
        }
    }

    let ptrace = PartitionedTrace {
        keys,
        ts,
        theta,
        eta,
    };
    let observed_tenants = ptrace
        .keys
        .iter()
        .collect::<BTreeSet<_>>()
        .len();
    if observed_tenants != tenants {
        return Err(format!(
            "deterministic multitenant generator observed {observed_tenants} != {tenants} tenants"
        ));
    }
    Ok((ptrace, iv, observed_tenants))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Rq3MemCellResult {
    pub engine: String,
    pub tenants: usize,
    pub observed_tenants: usize,
    pub events_per_tenant: usize,
    pub process_peak_hwm_mib: f64,
    pub baseline_rss_mib: f64,
    pub post_rss_mib: f64,
    pub hwm_delta_mib: f64,
    pub rss_delta_mib: f64,
    pub bytes_per_tenant_hwm_delta: f64,
    pub verdict_parity: String,
    pub status: String,
}

impl Rq3MemCellResult {
    pub fn to_json_string(&self) -> String {
        serde_json::to_string(self).expect("serialize Rq3MemCellResult")
    }
}

fn build_rq3_mem_cell(
    engine: &str,
    tenants: usize,
    observed_tenants: usize,
    events_per_tenant: usize,
    mem0: &ProcMemKib,
    mem1: &ProcMemKib,
) -> Rq3MemCellResult {
    let mem = summarize_proc_mem(mem0, mem1);
    let bytes_delta = (u128::from(mem.hwm_delta_kib) * 1024) as f64 / (observed_tenants as f64);
    Rq3MemCellResult {
        engine: engine.to_string(),
        tenants,
        observed_tenants,
        events_per_tenant,
        process_peak_hwm_mib: mem.process_peak_hwm_mib,
        baseline_rss_mib: mem.baseline_rss_mib,
        post_rss_mib: mem.post_rss_mib,
        hwm_delta_mib: mem.hwm_delta_mib,
        rss_delta_mib: mem.rss_delta_mib,
        bytes_per_tenant_hwm_delta: bytes_delta,
        verdict_parity: "ok".to_string(),
        status: "ok".to_string(),
    }
}

fn prepare_z3_since_shards(ptrace: &PartitionedTrace) -> Vec<Vec<(usize, ExactRat, Snapshot)>> {
    let mut key_to_pid: BTreeMap<&str, usize> = BTreeMap::new();
    let mut shards: Vec<Vec<(usize, ExactRat, Snapshot)>> = Vec::new();
    for idx in 0..ptrace.keys.len() {
        let k_str = ptrace.keys[idx].0[0].as_str();
        let pid = if let Some(&id) = key_to_pid.get(k_str) {
            id
        } else {
            let id = shards.len();
            shards.push(Vec::new());
            key_to_pid.insert(k_str, id);
            id
        };
        let mut snap = Snapshot::new();
        if ptrace.theta[idx] {
            snap.insert("theta", vec![vec![]]);
        }
        if ptrace.eta[idx] {
            snap.insert("eta", vec![vec![]]);
        }
        shards[pid].push((idx, ptrace.ts[idx].clone(), snap));
    }
    shards
}

fn eval_cpu_1t_partitioned_since(ptrace: &PartitionedTrace, iv: &Interval) -> Vec<bool> {
    let mut key_to_pid: BTreeMap<&str, usize> = BTreeMap::new();
    let mut sqs: Vec<SinceQueue> = Vec::new();
    let mut out = vec![false; ptrace.keys.len()];
    for idx in 0..ptrace.keys.len() {
        let k_str = ptrace.keys[idx].0[0].as_str();
        let pid = if let Some(&id) = key_to_pid.get(k_str) {
            id
        } else {
            let id = sqs.len();
            sqs.push(SinceQueue::new(iv.clone()));
            key_to_pid.insert(k_str, id);
            id
        };
        out[idx] =
            sqs[pid].step_in_place(ptrace.ts[idx].clone(), ptrace.theta[idx], ptrace.eta[idx]);
    }
    out
}

fn since_bool_lhs_rhs() -> (CoreFormula, CoreFormula) {
    (
        CoreFormula::Rel {
            rel: "theta".to_string(),
            args: Vec::new(),
        },
        CoreFormula::Rel {
            rel: "eta".to_string(),
            args: Vec::new(),
        },
    )
}

fn eval_z3_shard_since(
    events: &[(usize, ExactRat, Snapshot)],
    iv: &Interval,
    lhs: &CoreFormula,
    rhs: &CoreFormula,
) -> Result<Vec<(usize, Option<bool>)>, String> {
    let mut mon = IncrementalZ3Monitor::new(Z3BaselineConfig::qf_lra());
    let mut out = Vec::with_capacity(events.len());
    for (orig_idx, ts, snap) in events {
        let zv = mon.step_since_shared(ts.clone(), iv, lhs, rhs, snap, &[], &[])?;
        out.push((*orig_idx, zv.as_bool()));
    }
    Ok(out)
}

fn format_throughput_meps(total_ev: usize, ms: f64) -> String {
    if ms.is_finite() && ms > 0.0 {
        format!("{:.4}", (total_ev as f64) / (ms / 1000.0) / 1e6)
    } else {
        "NA".to_string()
    }
}

fn format_cuda_phase_cols(
    total_ev: usize,
    phase_timings: Option<(f64, f64, f64)>,
) -> (String, String, String, String) {
    match phase_timings {
        Some((h2d_ms, kernel_ms, d2h_ms))
            if h2d_ms.is_finite() && kernel_ms.is_finite() && d2h_ms.is_finite() =>
        {
            (
                format!("{kernel_ms:.3}"),
                format!("{h2d_ms:.3}"),
                format!("{d2h_ms:.3}"),
                format_throughput_meps(total_ev, kernel_ms),
            )
        }
        _ => (
            "NA".to_string(),
            "NA".to_string(),
            "NA".to_string(),
            "NA".to_string(),
        ),
    }
}

/// Runs an isolated single `(engine, tenants, events_per_tenant)` memory + parity measurement
/// on the `multitenant_since` workload (invoked inside a dedicated child process by `run_bench_rq3`).
pub fn run_rq3_mem_cell(
    engine: &str,
    tenants: usize,
    events_per_tenant: usize,
) -> Result<Rq3MemCellResult, String> {
    if tenants == 0 {
        return Err("rq3-mem-cell --tenants must be > 0".to_string());
    }
    if events_per_tenant == 0 {
        return Err("rq3-mem-cell --events-per-tenant must be > 0".to_string());
    }

    let (ptrace, iv, observed_tenants) = build_partitioned_trace(tenants, events_per_tenant)?;

    match engine {
        "agentic-rv-csr" => {
            let mem0 = read_proc_status_kib();
            let (csr, iv_gpu) = marshal_partitioned_trace(
                &ptrace.keys,
                &ptrace.ts,
                &ptrace.theta,
                &ptrace.eta,
                &iv,
            )
            .map_err(|e| format!("rq3-mem-cell csr marshal: {e:?}"))?;
            let got = CpuSimBackend::new(256, GpuBoundsMode::MergePath)
                .launch_segmented_since(&csr, iv_gpu)
                .map_err(|e| format!("rq3-mem-cell csr eval: {e:?}"))?;
            let hwm_mem = read_proc_status_kib();
            drop(csr);

            let ref_verdicts = eval_cpu_1t_partitioned_since(&ptrace, &iv);
            if got != ref_verdicts {
                return Err(format!(
                    "rq3-mem-cell agentic-rv-csr parity mismatch (tenants={tenants}, e={events_per_tenant})"
                ));
            }

            Ok(build_rq3_mem_cell(
                engine,
                tenants,
                observed_tenants,
                events_per_tenant,
                &mem0,
                &hwm_mem,
            ))
        }
        "z3-since" => {
            let shard_snaps = prepare_z3_since_shards(&ptrace);
            let (lhs, rhs) = since_bool_lhs_rhs();

            let mem0 = read_proc_status_kib();
            let mut live_monitors: Vec<IncrementalZ3Monitor> = (0..shard_snaps.len())
                .map(|_| IncrementalZ3Monitor::new(Z3BaselineConfig::qf_lra()))
                .collect();
            let mut z3_verdicts: Vec<Option<bool>> = vec![None; ptrace.keys.len()];
            for (pid, events) in shard_snaps.iter().enumerate() {
                for (orig_idx, ts, snap) in events {
                    let zv = live_monitors[pid].step_since_shared(
                        ts.clone(),
                        &iv,
                        &lhs,
                        &rhs,
                        snap,
                        &[],
                        &[],
                    )?;
                    z3_verdicts[*orig_idx] = zv.as_bool();
                }
            }
            let mem1 = read_proc_status_kib();
            drop(live_monitors);

            let ref_verdicts = eval_cpu_1t_partitioned_since(&ptrace, &iv);
            for (idx, (&exp_b, got_opt)) in
                ref_verdicts.iter().zip(z3_verdicts.iter()).enumerate()
            {
                if *got_opt != Some(exp_b) {
                    return Err(format!(
                        "rq3-mem-cell z3-since parity mismatch @ {idx}: got {got_opt:?}, expected {exp_b}"
                    ));
                }
            }

            Ok(build_rq3_mem_cell(
                engine,
                tenants,
                observed_tenants,
                events_per_tenant,
                &mem0,
                &mem1,
            ))
        }
        other => Err(format!(
            "unsupported rq3-mem-cell engine `{other}`; expected `agentic-rv-csr` or `z3-since`"
        )),
    }
}

fn resolve_worker_bin(worker_bin: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = worker_bin {
        return Ok(p.to_path_buf());
    }
    if let Some(p) = std::env::var_os("CARGO_BIN_EXE_crv-smt-baseline")
        .or_else(|| std::env::var_os("CRV_SMT_BASELINE_BIN"))
    {
        return Ok(PathBuf::from(p));
    }
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let name = exe.file_name().and_then(|s| s.to_str()).unwrap_or("");
    if name == "crv-smt-baseline" {
        return Ok(exe);
    }
    for anc in exe.ancestors().skip(1).take(4) {
        let cand = anc.join("crv-smt-baseline");
        if cand.is_file() {
            return Ok(cand);
        }
    }
    Err(format!(
        "cannot locate `crv-smt-baseline` CLI binary from test harness `{}`; pass explicit worker_bin or set CRV_SMT_BASELINE_BIN",
        exe.display()
    ))
}

fn invoke_rq3_mem_subprocess(
    worker_bin: &Path,
    engine: &str,
    tenants: usize,
    events_per_tenant: usize,
) -> Result<Rq3MemCellResult, String> {
    let p_str = tenants.to_string();
    let e_str = events_per_tenant.to_string();
    invoke_json_cell(
        worker_bin,
        "rq3-mem-cell",
        &format!("{engine}, p={tenants}"),
        &[
            "--engine",
            engine,
            "--tenants",
            &p_str,
            "--events-per-tenant",
            &e_str,
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn push_rq3_tput_row(
    rows: &mut Vec<Vec<String>>,
    benchmark: &str,
    backend: &str,
    tenants: usize,
    observed_tenants: usize,
    total_ev: usize,
    elapsed_ms: f64,
    phase_timings: Option<(f64, f64, f64)>,
    gpu_device: String,
) {
    let (k_col, h2d_col, d2h_col, k_tput_col) = format_cuda_phase_cols(total_ev, phase_timings);
    rows.push(vec![
        benchmark.to_string(),
        backend.to_string(),
        tenants.to_string(),
        observed_tenants.to_string(),
        total_ev.to_string(),
        format!("{elapsed_ms:.3}"),
        k_col,
        h2d_col,
        d2h_col,
        format_throughput_meps(total_ev, elapsed_ms),
        k_tput_col,
        "ok".to_string(),
        gpu_device,
    ]);
}

fn rq3_mem_row(cell: Rq3MemCellResult) -> Vec<String> {
    vec![
        cell.engine,
        cell.tenants.to_string(),
        cell.observed_tenants.to_string(),
        cell.events_per_tenant.to_string(),
        format!("{:.3}", cell.process_peak_hwm_mib),
        format!("{:.3}", cell.baseline_rss_mib),
        format!("{:.3}", cell.post_rss_mib),
        format!("{:.3}", cell.hwm_delta_mib),
        format!("{:.3}", cell.rss_delta_mib),
        format!("{:.1}", cell.bytes_per_tenant_hwm_delta),
        cell.verdict_parity,
        cell.status,
    ]
}

pub fn run_bench_rq3(cfg: &Rq3Config, out_dir: &Path) -> Result<(), String> {
    run_bench_rq3_with_bin(cfg, out_dir, None)
}

pub fn run_bench_rq3_with_bin(
    cfg: &Rq3Config,
    out_dir: &Path,
    worker_bin: Option<&Path>,
) -> Result<(), String> {
    if cfg.tenants.is_empty() || cfg.tenants.contains(&0) {
        return Err("Rq3Config.tenants must be non-empty and all > 0".to_string());
    }
    if cfg.events_per_tenant == 0 {
        return Err("Rq3Config.events_per_tenant must be > 0".to_string());
    }
    if cfg.long_n == 0 {
        return Err("Rq3Config.long_n must be > 0".to_string());
    }
    let _ = try_alloc_vec::<(ExactRat, HellyEventInput)>(cfg.long_n, "Rq3Config.long_n")?;
    for &p in &cfg.tenants {
        let total_ev = p
            .checked_mul(cfg.events_per_tenant)
            .ok_or_else(|| format!("tenants ({p}) * events_per_tenant ({}) overflows usize", cfg.events_per_tenant))?;
        let _ = try_alloc_vec::<bool>(total_ev, "Rq3Config.total_events")?;
    }
    if cfg.cuda_hw && !cuda_hardware_available() {
        return Err(
            "cuda-hw mode requested for bench-rq3, but no CUDA hardware is available".to_string(),
        );
    }

    let resolved_worker = resolve_worker_bin(worker_bin)?;
    let rq3_gpu_label = if cfg.cuda_hw {
        cuda_device_name().unwrap_or_else(|| "CudaHardware".to_string())
    } else {
        "none (CpuSimBackend)".to_string()
    };
    let prov_comment = provenance_comment(&rq3_gpu_label)?;
    let mut tput_rows = Vec::new();
    let mut mem_rows = Vec::new();

    for &p in &cfg.tenants {
        let total_ev = p
            .checked_mul(cfg.events_per_tenant)
            .ok_or_else(|| format!("tenants ({p}) * events_per_tenant ({}) overflows usize", cfg.events_per_tenant))?;
        let (ptrace, iv, observed_p) = build_partitioned_trace(p, cfg.events_per_tenant)?;

        // 1. CPU-1T (sequential per-partition SinceQueue) -> ground truth for multitenant_since
        let t0 = Instant::now();
        let ref_verdicts = eval_cpu_1t_partitioned_since(&ptrace, &iv);
        let e_1t_ms = t0.elapsed().as_secs_f64() * 1000.0;
        push_rq3_tput_row(
            &mut tput_rows,
            "multitenant_since",
            "cpu-1t",
            p,
            observed_p,
            total_ev,
            e_1t_ms,
            None,
            "cpu".to_string(),
        );

        // 2. CPU-Rayon (same multitenant_since trace & interval, per-event parity verified)
        let t1 = Instant::now();
        let ray_verdicts = parallel_partitioned_temporal(&ptrace, &iv, false, ScanMode::MergeRank);
        let e_ray_ms = t1.elapsed().as_secs_f64() * 1000.0;
        if ray_verdicts != ref_verdicts {
            return Err(format!("RQ3 cpu-rayon parity mismatch for p={p}"));
        }
        push_rq3_tput_row(
            &mut tput_rows,
            "multitenant_since",
            "cpu-rayon",
            p,
            observed_p,
            total_ev,
            e_ray_ms,
            None,
            "cpu-rayon".to_string(),
        );

        // 3. CUDA Sim or Hardware via AdaptiveDispatcher (strict fallback & phase_timings check)
        let t_cuda = Instant::now();
        let (cuda_verdicts, cuda_stats) = if cfg.cuda_hw {
            let disp = AdaptiveDispatcher::new(
                CudaHardwareBackend::new(GpuBoundsMode::BinarySearch),
                1,
            );
            disp.eval_partitioned(&ptrace, &iv, false)
                .map_err(|e| format!("RQ3 cuda-hw eval_partitioned (p={p}): {e:?}"))?
        } else {
            let disp = AdaptiveDispatcher::new(
                CpuSimBackend::new(256, GpuBoundsMode::BinarySearch),
                1,
            );
            disp.eval_partitioned(&ptrace, &iv, false)
                .map_err(|e| format!("RQ3 cuda-sim eval_partitioned (p={p}): {e:?}"))?
        };
        let e_cuda_ms = t_cuda.elapsed().as_secs_f64() * 1000.0;
        if cfg.cuda_hw && !matches!(cuda_stats.target, ExecutionTarget::CudaHardware) {
            return Err(format!(
                "RQ3 cuda-hw mode fell back to {:?} for p={p}",
                cuda_stats.target
            ));
        }
        if cuda_verdicts != ref_verdicts {
            return Err(format!(
                "RQ3 {:?} parity mismatch for p={p}",
                cuda_stats.target
            ));
        }
        let backend_label = match cuda_stats.target {
            ExecutionTarget::CudaHardware => "cuda-hw",
            ExecutionTarget::CpuSim => "cuda-sim",
            ExecutionTarget::CpuFallback(_) => "cpu-fallback",
        };
        let gpu_device_label = match cuda_stats.target {
            ExecutionTarget::CudaHardware => {
                cuda_device_name().unwrap_or_else(|| "CudaHardware".to_string())
            }
            ExecutionTarget::CpuSim => "none (CpuSimBackend)".to_string(),
            ExecutionTarget::CpuFallback(reason) => format!("cpu-fallback ({reason:?})"),
        };
        push_rq3_tput_row(
            &mut tput_rows,
            "multitenant_since",
            backend_label,
            p,
            observed_p,
            total_ev,
            e_cuda_ms,
            cuda_stats
                .phase_timings
                .filter(|_| matches!(cuda_stats.target, ExecutionTarget::CudaHardware))
                .map(|pt| (pt.h2d_ms, pt.kernel_ms, pt.d2h_ms)),
            gpu_device_label,
        );

        // 4. Z3 Rayon Pool on the SAME multitenant_since workload (for p <= z3_max_tenants),
        // timing the full PartitionedTrace -> original-order Vec<bool> E2E path symmetrically.
        if p <= cfg.z3_max_tenants {
            let (lhs, rhs) = since_bool_lhs_rhs();
            let t_z3 = Instant::now();
            let shard_snaps = prepare_z3_since_shards(&ptrace);
            let per_shard_res: Vec<Vec<(usize, Option<bool>)>> = shard_snaps
                .par_iter()
                .map(|events| eval_z3_shard_since(events, &iv, &lhs, &rhs))
                .collect::<Result<Vec<_>, String>>()?;

            let mut z3_verdicts: Vec<Option<bool>> = vec![None; ptrace.keys.len()];
            for shard_out in per_shard_res {
                for (orig_idx, v) in shard_out {
                    z3_verdicts[orig_idx] = v;
                }
            }
            let z3_bools: Vec<bool> = z3_verdicts
                .into_iter()
                .enumerate()
                .map(|(idx, got_opt)| {
                    got_opt.ok_or_else(|| {
                        format!("RQ3 z3-rayon-pool unknown/timeout (p={p}) @ {idx}")
                    })
                })
                .collect::<Result<Vec<bool>, String>>()?;
            let e_z3_ms = t_z3.elapsed().as_secs_f64() * 1000.0;

            for (idx, (&exp_b, &got_b)) in ref_verdicts.iter().zip(z3_bools.iter()).enumerate() {
                if got_b != exp_b {
                    return Err(format!(
                        "RQ3 z3-rayon-pool parity mismatch (p={p}) @ {idx}: got {got_b}, expected {exp_b}"
                    ));
                }
            }

            push_rq3_tput_row(
                &mut tput_rows,
                "multitenant_since",
                "z3-rayon-pool",
                p,
                observed_p,
                total_ev,
                e_z3_ms,
                None,
                "cpu-rayon".to_string(),
            );
        }

        // 5. Subprocess-isolated Memory Cells (separate VmHWM & VmRSS columns in MiB)
        let csr_mem =
            invoke_rq3_mem_subprocess(&resolved_worker, "agentic-rv-csr", p, cfg.events_per_tenant)?;
        mem_rows.push(rq3_mem_row(csr_mem));

        if p <= cfg.z3_max_tenants {
            let z3_mem = invoke_rq3_mem_subprocess(
                &resolved_worker,
                "z3-since",
                p,
                cfg.events_per_tenant,
            )?;
            mem_rows.push(rq3_mem_row(z3_mem));
        } else {
            mem_rows.push(vec![
                "z3-since".to_string(),
                p.to_string(),
                "NA".to_string(),
                cfg.events_per_tenant.to_string(),
                "NA".to_string(),
                "NA".to_string(),
                "NA".to_string(),
                "NA".to_string(),
                "NA".to_string(),
                "NA".to_string(),
                "skipped".to_string(),
                "skipped_above_cap".to_string(),
            ]);
        }
    }

    // Optional single-stream long Q-CALIB scan (clearly labeled & parity-checked)
    let long_stream = try_gen_q_calib_helly(999, cfg.long_n, 100)?;
    let t_long = Instant::now();
    let (_, long_verdicts) = run_helly_agentic(&long_stream, 100);
    let e_long_ms = t_long.elapsed().as_secs_f64() * 1000.0;
    let long_ref = eval_naive_ts_event_stream_rescan(&long_stream, 100);
    if count_bool_parity_mismatches(&long_verdicts, &long_ref) != 0 {
        return Err("q_calib_long_stream parity mismatch against naive ts rescan".to_string());
    }
    push_rq3_tput_row(
        &mut tput_rows,
        "q_calib_long_stream",
        "cpu-1t",
        1,
        1,
        cfg.long_n,
        e_long_ms,
        None,
        "cpu".to_string(),
    );

    write_csv(
        &out_dir.join("rq3_throughput.csv"),
        &prov_comment,
        &[
            "benchmark",
            "backend",
            "tenants",
            "observed_tenants",
            "total_events",
            "elapsed_ms",
            "kernel_ms",
            "h2d_ms",
            "d2h_ms",
            "throughput_m_ev_s",
            "kernel_throughput_m_ev_s",
            "verdict_parity",
            "gpu_device",
        ],
        &tput_rows,
    )?;

    write_csv(
        &out_dir.join("rq3_memory.csv"),
        &prov_comment,
        &[
            "engine",
            "tenants",
            "observed_tenants",
            "events_per_tenant",
            "process_peak_hwm_mib",
            "baseline_rss_mib",
            "post_rss_mib",
            "hwm_delta_mib",
            "rss_delta_mib",
            "bytes_per_tenant_hwm_delta",
            "verdict_parity",
            "status",
        ],
        &mem_rows,
    )?;

    Ok(())
}

// ============================================================================
// RQ4: Precision, Data-Structure, and Flat-Memory Ablations (Fig 4 / Table 2)
// ============================================================================

pub struct Rq4Config {
    pub events: usize,
    pub rss_events: usize,
    pub rss_checkpoints: usize,
}

fn helly_inputs_window_sat<'a, I>(events: I) -> bool
where
    I: IntoIterator<Item = &'a HellyEventInput>,
{
    let mut guard = true;
    let mut lowers = Vec::new();
    let mut uppers = Vec::new();
    let mut excls = Vec::new();
    for ev in events {
        guard &= ev.guard_ok;
        lowers.extend(ev.lowers.iter().cloned());
        uppers.extend(ev.uppers.iter().cloned());
        excls.extend(ev.excluded.iter().cloned());
    }
    helly_decide(guard, &lowers, &uppers, &excls).0
}

/// Exact event-level O(W) naive window rescan over unit-step `HellyEventInput`s (`1 input event = 1 verdict`).
/// Preserves all bounds and multiple exclusions within each event in `[i - span, i]`.
pub fn eval_naive_event_stream_rescan(stream: &[HellyEventInput], window_size: usize) -> Vec<bool> {
    let span = window_size.saturating_sub(1);
    let mut verdicts = Vec::with_capacity(stream.len());
    for i in 0..stream.len() {
        let start = i.saturating_sub(span);
        verdicts.push(helly_inputs_window_sat(&stream[start..=i]));
    }
    verdicts
}

/// Exact event-level O(W) naive window rescan over timestamped `(ExactRat, HellyEventInput)` events
/// (`1 input event = 1 verdict`).
pub fn eval_naive_ts_event_stream_rescan(
    stream: &[(ExactRat, HellyEventInput)],
    window_size: usize,
) -> Vec<bool> {
    let w_rat = window_span_rat(window_size);
    let mut verdicts = Vec::with_capacity(stream.len());
    let mut front_idx = 0usize;
    for (i, (ts, _)) in stream.iter().enumerate() {
        while front_idx < i && !ts.sub(&stream[front_idx].0).le_rat(&w_rat) {
            front_idx += 1;
        }
        verdicts.push(helly_inputs_window_sat(
            stream[front_idx..=i].iter().map(|(_, ev)| ev),
        ));
    }
    verdicts
}

/// Exact O(W) naive window rescan baseline functionally equivalent to `HellyDeque` over flattened contributions.
pub fn eval_naive_window_rescan(
    contribs: &[HellyContribution],
    window_size: usize,
) -> (Vec<bool>, Vec<u128>) {
    let mut naive_win: VecDeque<&HellyContribution> =
        VecDeque::with_capacity(window_size.min(contribs.len()));
    let mut verdicts = Vec::with_capacity(contribs.len());
    let mut lats = Vec::with_capacity(contribs.len());
    let w_rat = window_span_rat(window_size);
    for c in contribs {
        let t0 = Instant::now();
        while let Some(front) = naive_win.front() {
            if c.ts.sub(&front.ts).le_rat(&w_rat) {
                break;
            }
            naive_win.pop_front();
        }
        naive_win.push_back(c);
        let mut guard = true;
        let mut lowers = Vec::new();
        let mut uppers = Vec::new();
        let mut excls = Vec::new();
        for item in &naive_win {
            guard &= item.guard_ok;
            if let Some(l) = &item.opt_lower {
                lowers.push(l.clone());
            }
            if let Some(u) = &item.opt_upper {
                uppers.push(u.clone());
            }
            if let Some(e) = &item.opt_excl {
                excls.push(e.clone());
            }
        }
        let sat = helly_decide(guard, &lowers, &uppers, &excls).0;
        lats.push(t0.elapsed().as_nanos());
        verdicts.push(sat);
    }
    (verdicts, lats)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Rq4RssCheckpoint {
    pub event_idx: usize,
    pub vm_rss_mib: f64,
    pub vm_hwm_mib: f64,
    pub active_slots: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Rq4RssCellResult {
    pub variant: String,
    pub rss_events: usize,
    pub rss_checkpoints: usize,
    pub process_peak_hwm_mib: f64,
    pub baseline_rss_mib: f64,
    pub post_rss_mib: f64,
    pub hwm_delta_mib: f64,
    pub checkpoints: Vec<Rq4RssCheckpoint>,
}

impl Rq4RssCellResult {
    pub fn to_json_string(&self) -> String {
        serde_json::to_string(self).expect("serialize Rq4RssCellResult")
    }
}

fn maybe_record_rss_checkpoint(
    checkpoints: &mut Vec<Rq4RssCheckpoint>,
    i: usize,
    total: usize,
    step: usize,
    active_slots: usize,
) {
    if i % step == 0 || i + 1 == total {
        let m = read_proc_status_kib();
        checkpoints.push(Rq4RssCheckpoint {
            event_idx: i,
            vm_rss_mib: kib_to_mib(m.vm_rss_kib),
            vm_hwm_mib: kib_to_mib(m.vm_hwm_kib),
            active_slots,
        });
    }
}

fn build_rq4_rss_cell(
    variant: &str,
    rss_events: usize,
    rss_checkpoints: usize,
    mem0: &ProcMemKib,
    mem1: &ProcMemKib,
    checkpoints: Vec<Rq4RssCheckpoint>,
) -> Rq4RssCellResult {
    let mem = summarize_proc_mem(mem0, mem1);
    Rq4RssCellResult {
        variant: variant.to_string(),
        rss_events,
        rss_checkpoints,
        process_peak_hwm_mib: mem.process_peak_hwm_mib,
        baseline_rss_mib: mem.baseline_rss_mib,
        post_rss_mib: mem.post_rss_mib,
        hwm_delta_mib: mem.hwm_delta_mib,
        checkpoints,
    }
}

pub fn run_rq4_rss_cell(
    variant: &str,
    rss_events: usize,
    rss_checkpoints: usize,
) -> Result<Rq4RssCellResult, String> {
    let cap = rss_events.min(500_000);
    if rss_events == 0 || rss_checkpoints == 0 || rss_checkpoints > cap {
        return Err(format!(
            "rq4-rss-cell requires 1 <= rss_checkpoints <= rss_events.min(500_000) (got rss_checkpoints={rss_checkpoints}, rss_events={rss_events}, max_checkpoints={cap})"
        ));
    }
    i64::try_from(rss_events)
        .map_err(|_| format!("rq4-rss-cell: rss_events={rss_events} overflows i64"))?;
    let mem0 = read_proc_status_kib();
    let mut checkpoints = Vec::new();

    match variant {
        "window_buffer_evict" => {
            let step_ck = rss_events / rss_checkpoints;
            let win_len = ExactRat::from_i64(1000);
            let mut wb = WindowBuffer::new();
            for i in 0..rss_events {
                let ts = ExactRat::from_i64(i as i64);
                wb.push(ts.clone(), i);
                let cutoff = ts.sub(&win_len);
                wb.evict(&cutoff, &ts, &win_len);
                maybe_record_rss_checkpoint(&mut checkpoints, i, rss_events, step_ck, wb.len());
            }
            let mem1 = read_proc_status_kib();
            drop(wb);
            Ok(build_rq4_rss_cell(
                variant,
                rss_events,
                rss_checkpoints,
                &mem0,
                &mem1,
                checkpoints,
            ))
        }
        "no_evict_baseline" => {
            let step_ne = cap / rss_checkpoints;
            let mut no_evict: Vec<(ExactRat, usize)> = Vec::new();
            for i in 0..cap {
                no_evict.push((ExactRat::from_i64(i as i64), i));
                maybe_record_rss_checkpoint(&mut checkpoints, i, cap, step_ne, no_evict.len());
            }
            let mem1 = read_proc_status_kib();
            drop(no_evict);
            Ok(build_rq4_rss_cell(
                variant,
                cap,
                rss_checkpoints,
                &mem0,
                &mem1,
                checkpoints,
            ))
        }
        other => Err(format!(
            "unsupported rq4-rss-cell variant `{other}`; expected `window_buffer_evict` or `no_evict_baseline`"
        )),
    }
}

fn invoke_rq4_rss_subprocess(
    worker_bin: &Path,
    variant: &str,
    rss_events: usize,
    rss_checkpoints: usize,
) -> Result<Rq4RssCellResult, String> {
    let ev_str = rss_events.to_string();
    let ck_str = rss_checkpoints.to_string();
    invoke_json_cell(
        worker_bin,
        "rq4-rss-cell",
        variant,
        &[
            "--variant",
            variant,
            "--rss-events",
            &ev_str,
            "--rss-checkpoints",
            &ck_str,
        ],
    )
}

pub fn run_bench_rq4(cfg: &Rq4Config, out_dir: &Path) -> Result<(), String> {
    run_bench_rq4_with_bin(cfg, out_dir, None)
}

pub fn run_bench_rq4_with_bin(
    cfg: &Rq4Config,
    out_dir: &Path,
    worker_bin: Option<&Path>,
) -> Result<(), String> {
    if cfg.events == 0 {
        return Err("Rq4Config.events must be > 0".to_string());
    }
    if cfg.rss_events == 0 {
        return Err("Rq4Config.rss_events must be > 0".to_string());
    }
    let max_checkpoints = cfg.rss_events.min(500_000);
    if cfg.rss_checkpoints == 0 || cfg.rss_checkpoints > max_checkpoints {
        return Err(format!(
            "Rq4Config.rss_checkpoints must satisfy 1 <= rss_checkpoints <= rss_events.min(500_000) (got rss_checkpoints={}, rss_events={}, max_checkpoints={max_checkpoints})",
            cfg.rss_checkpoints, cfg.rss_events
        ));
    }
    i64::try_from(cfg.rss_events)
        .map_err(|_| format!("Rq4Config.rss_events ({}) overflows i64", cfg.rss_events))?;
    let _ = try_alloc_vec::<(ExactRat, ExactRat)>(cfg.events, "Rq4Config.events")?;

    let resolved_worker = resolve_worker_bin(worker_bin)?;
    let prov_comment = provenance_comment("cpu")?;

    // 1. Bit-width ablation: i64_unsafe vs i128_exact vs big_rational
    // Symmetric loops: precompute `exact_ref` and preallocate identical `vec![false; cfg.events]`
    // write-targets BEFORE starting any timer; verify mismatches only AFTER all timers stop.
    let mut bit_rows = Vec::new();
    let primes: [i128; 28] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
        89, 97, 101, 103, 107,
    ];

    let mut pairs_i128 = try_alloc_vec(cfg.events, "rq4.pairs_i128")?;
    let mut pairs_exact = try_alloc_vec(cfg.events, "rq4.pairs_exact")?;
    let mut pairs_big = try_alloc_vec(cfg.events, "rq4.pairs_big")?;
    for i in 0..cfg.events {
        let p = primes[i % primes.len()];
        let q = primes[(i + 1) % primes.len()];
        let a = ((i as i128 % 97) + 1) * 1_000_000_000_000i128;
        let b = p * 1_000_000_003i128;
        let c = ((i as i128 % 89) + 1) * 1_000_000_000_000i128;
        let d = q * 1_000_000_007i128;
        pairs_i128.push((a, b, c, d));
        pairs_exact.push((ExactRat::new(a, b), ExactRat::new(c, d)));
        pairs_big.push((
            BigRational::new(BigInt::from(a), BigInt::from(b)),
            BigRational::new(BigInt::from(c), BigInt::from(d)),
        ));
    }

    let exact_ref: Vec<bool> = pairs_exact.iter().map(|(r1, r2)| r1.le_rat(r2)).collect();
    let mut out_i64 = try_alloc_vec::<bool>(cfg.events, "rq4.out_i64")?;
    out_i64.resize(cfg.events, false);
    let mut out_exact = try_alloc_vec::<bool>(cfg.events, "rq4.out_exact")?;
    out_exact.resize(cfg.events, false);
    let mut out_big = try_alloc_vec::<bool>(cfg.events, "rq4.out_big")?;
    out_big.resize(cfg.events, false);

    let t_i64 = Instant::now();
    for (slot, &(a, b, c, d)) in out_i64.iter_mut().zip(pairs_i128.iter()) {
        let lhs = (a as i64).wrapping_mul(d as i64);
        let rhs = (c as i64).wrapping_mul(b as i64);
        *slot = lhs <= rhs;
    }
    let i64_ms = t_i64.elapsed().as_secs_f64() * 1000.0;

    let t_exact = Instant::now();
    for (slot, (r1, r2)) in out_exact.iter_mut().zip(pairs_exact.iter()) {
        *slot = r1.le_rat(r2);
    }
    let exact_ms = t_exact.elapsed().as_secs_f64() * 1000.0;

    let t_big = Instant::now();
    for (slot, (r1, r2)) in out_big.iter_mut().zip(pairs_big.iter()) {
        *slot = r1 <= r2;
    }
    let big_ms = t_big.elapsed().as_secs_f64() * 1000.0;

    std::hint::black_box((&out_i64, &out_exact, &out_big));
    let mis_i64 = out_i64.iter().zip(&exact_ref).filter(|(a, b)| a != b).count();
    let mis_exact = out_exact.iter().zip(&exact_ref).filter(|(a, b)| a != b).count();
    let mis_big = out_big.iter().zip(&exact_ref).filter(|(a, b)| a != b).count();

    let ns_i64 = (i64_ms * 1e6) / (cfg.events as f64);
    let ns_exact = (exact_ms * 1e6) / (cfg.events as f64);
    let ns_big = (big_ms * 1e6) / (cfg.events as f64);

    for (var, ms, ns, mis) in [
        ("i64_unsafe", i64_ms, ns_i64, mis_i64),
        ("i128_exact", exact_ms, ns_exact, mis_exact),
        ("big_rational", big_ms, ns_big, mis_big),
    ] {
        let rel = if ns_i64 > 0.0 && ns.is_finite() {
            ns / ns_i64
        } else {
            1.0
        };
        bit_rows.push(vec![
            var.to_string(),
            "mixed_primes_extreme".to_string(),
            cfg.events.to_string(),
            format!("{ms:.3}"),
            format!("{ns:.2}"),
            format!("{rel:.3}"),
            mis.to_string(),
        ]);
    }

    // 2. Data-structure ablation: HellyDeque vs Naive Window Rescan & SinceQueue in-place vs clone
    let w = 200usize;
    let (_, helly_inputs, _) =
        crv_bench::generators::try_gen_helly_batch(1234, cfg.events.min(50_000), 1, w)?;
    let mut contribs: Vec<HellyContribution> = Vec::with_capacity(helly_inputs.len());
    for (i, ev) in helly_inputs.iter().enumerate() {
        push_event_contribs(&ExactRat::from_i64(i as i64), ev, &mut contribs);
    }

    let mut dq = HellyDeque::new(window_span_rat(w));
    let mut dq_lats = Vec::with_capacity(contribs.len());
    for c in &contribs {
        let t0 = Instant::now();
        let _ = dq.step_in_place(c);
        dq_lats.push(t0.elapsed().as_nanos());
    }

    // Naive O(W) window rescan
    let (_naive_verdicts, naive_lats) = eval_naive_window_rescan(&contribs, w);

    let w_rat = window_span_rat(w);
    let iv_sq = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(w_rat),
        left_open: false,
        right_open: false,
    };
    let mut sq_in = SinceQueue::new(iv_sq.clone());
    let mut sq_in_lats = Vec::with_capacity(contribs.len());
    for (i, c) in contribs.iter().enumerate() {
        let t0 = Instant::now();
        let _ = sq_in.step_in_place(c.ts.clone(), i % 7 != 0, i % 11 == 0);
        sq_in_lats.push(t0.elapsed().as_nanos());
    }

    let mut sq_clone = SinceQueue::new(iv_sq);
    let mut sq_clone_lats = Vec::with_capacity(contribs.len());
    for (i, c) in contribs.iter().enumerate() {
        let t0 = Instant::now();
        let _ = sq_clone.step(c.ts.clone(), i % 7 != 0, i % 11 == 0);
        sq_clone_lats.push(t0.elapsed().as_nanos());
    }

    let mut struct_rows = Vec::new();
    for (name, lats) in [
        ("helly_deque", &dq_lats),
        ("naive_window_rescan", &naive_lats),
        ("since_queue_in_place", &sq_in_lats),
        ("since_queue_clone_pure", &sq_clone_lats),
    ] {
        let ([p50, p99, p999, max, tput], _) = format_tail_cols_and_tput(lats);
        struct_rows.push(vec![
            name.to_string(),
            w.to_string(),
            lats.len().to_string(),
            p50,
            p99,
            p999,
            max,
            tput,
        ]);
    }

    // 3. Flat MiB RSS/HWM curve over rss_events via isolated child processes (`rq4-rss-cell`)
    let mut rss_rows = Vec::new();
    for variant in ["window_buffer_evict", "no_evict_baseline"] {
        let cell = invoke_rq4_rss_subprocess(
            &resolved_worker,
            variant,
            cfg.rss_events,
            cfg.rss_checkpoints,
        )?;
        for ck in &cell.checkpoints {
            rss_rows.push(vec![
                cell.variant.clone(),
                ck.event_idx.to_string(),
                format!("{:.3}", ck.vm_rss_mib),
                format!("{:.3}", ck.vm_hwm_mib),
                format!("{:.3}", cell.process_peak_hwm_mib),
                format!("{:.3}", cell.post_rss_mib),
                format!("{:.3}", cell.hwm_delta_mib),
                ck.active_slots.to_string(),
            ]);
        }
    }

    write_csv(
        &out_dir.join("rq4_bitwidth_ablation.csv"),
        &prov_comment,
        &[
            "variant",
            "workload",
            "events",
            "elapsed_ms",
            "ns_per_event",
            "rel_overhead_vs_i64",
            "silent_misjudgments",
        ],
        &bit_rows,
    )?;

    write_csv(
        &out_dir.join("rq4_structure_ablation.csv"),
        &prov_comment,
        &[
            "variant",
            "window_size",
            "events",
            "p50_us",
            "p99_us",
            "p999_us",
            "max_us",
            "throughput_ev_s",
        ],
        &struct_rows,
    )?;

    write_csv(
        &out_dir.join("rq4_rss_curve.csv"),
        &prov_comment,
        &[
            "variant",
            "event_idx",
            "vm_rss_mib",
            "vm_hwm_mib",
            "process_peak_hwm_mib",
            "post_rss_mib",
            "hwm_delta_mib",
            "active_slots",
        ],
        &rss_rows,
    )?;

    Ok(())
}
