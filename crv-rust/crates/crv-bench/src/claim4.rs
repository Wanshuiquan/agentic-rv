use std::collections::VecDeque;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{CoreFormula, ExactRat, IndexedTrace, Interval, Snapshot, compile_lra, eval_plan};
use crv_parallel::{
    HellyContribution, HellyDeque, ScanMode, SinceQueue, SingleAnchor, WindowBuffer,
    parallel_since_with_mode,
};
use serde::{Deserialize, Serialize, de::DeserializeOwned};

use crate::generators::{
    BitWidthKind, SkewKind, gen_burst_jump_helly_trace, gen_burst_jump_temporal_trace,
    gen_temporal_trace,
};
use crate::provenance::{
    LatencyTailStats, Provenance, TimingStats, compute_latency_tails, compute_timing_stats,
    read_proc_status_kib, write_csv_with_provenance, write_json_pretty,
};

#[derive(Debug, Clone, Serialize)]
pub struct OnlineTailRow {
    pub workload: String,
    pub param_name: String,
    pub param_val: usize,
    pub n: usize,
    pub monitor: String,
    pub full_stream_timing: TimingStats,
    pub step_tails: LatencyTailStats,
    pub max_queue_len: usize,
    pub parity_ok: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CloneWorkerResult {
    pub monitor: String,
    pub n: usize,
    pub elapsed_median_ms: f64,
    pub elapsed_iqr_ms: f64,
    pub final_active_items: usize,
    pub cumulative_cloned_items: u64,
    /// Sum of logical element sizes (`std::mem::size_of`) per cloned container entry,
    /// excluding tree-node metadata and heap-allocated `BigInt` payloads.
    pub estimated_cloned_bytes: u64,
    pub vm_rss_kib: u64,
    pub vm_hwm_kib: u64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WindowRssWorkerResult {
    pub evict_enabled: bool,
    pub evict_stride: usize,
    pub n: usize,
    pub window: i64,
    pub elapsed_ms: f64,
    pub max_active_len: usize,
    pub final_active_len: usize,
    pub total_evicted: usize,
    pub final_base_idx: usize,
    pub vm_rss_kib: u64,
    pub vm_hwm_kib: u64,
    pub horizon_eval_parity_ok: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Claim4Report {
    pub provenance: Provenance,
    pub online_tail_rows: Vec<OnlineTailRow>,
    pub clone_separation_rows: Vec<CloneWorkerResult>,
    pub window_rss_rows: Vec<WindowRssWorkerResult>,
    pub all_parity_ok: bool,
}

fn measure_stream<F: FnMut() -> (Vec<bool>, usize)>(
    warmup: usize,
    timed: usize,
    expected: &[bool],
    mut run_once: F,
) -> (Vec<bool>, usize, TimingStats, bool) {
    let mut all_ok = true;
    for _ in 0..warmup {
        let (out, mq) = std::hint::black_box(run_once());
        all_ok &= out == expected;
        std::hint::black_box(mq);
    }
    let mut samples = Vec::with_capacity(timed);
    let mut last_out = Vec::new();
    let mut last_max_q = 0usize;
    for _ in 0..timed {
        let t0 = Instant::now();
        let (out, mq) = run_once();
        samples.push(t0.elapsed().as_nanos());
        all_ok &= out == expected;
        last_out = out;
        last_max_q = mq;
    }
    (
        last_out,
        last_max_q,
        compute_timing_stats(warmup, &samples),
        all_ok,
    )
}

fn time_runs<T, F: FnMut() -> T>(warmup: usize, timed: usize, mut run: F) -> (TimingStats, T) {
    for _ in 0..warmup {
        std::hint::black_box(run());
    }
    let mut samples = Vec::with_capacity(timed);
    let mut last = None;
    for _ in 0..timed {
        let t0 = Instant::now();
        let val = run();
        samples.push(t0.elapsed().as_nanos());
        last = Some(val);
    }
    (
        compute_timing_stats(warmup, &samples),
        last.expect("timed must be > 0"),
    )
}

fn measure_step_latencies_since(
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    iv: &Interval,
    use_single_anchor: bool,
) -> LatencyTailStats {
    let mut step_ns = Vec::with_capacity(ts.len());
    if use_single_anchor {
        let mut s = SingleAnchor::new(iv.clone()).expect("0 in interval");
        for i in 0..ts.len() {
            let t0 = Instant::now();
            let v = s.step(ts[i].clone(), theta[i], eta[i]);
            step_ns.push(t0.elapsed().as_nanos());
            std::hint::black_box(v);
        }
    } else {
        let mut q = SinceQueue::new(iv.clone());
        for i in 0..ts.len() {
            let t0 = Instant::now();
            let v = q.step_in_place(ts[i].clone(), theta[i], eta[i]);
            step_ns.push(t0.elapsed().as_nanos());
            std::hint::black_box(v);
        }
    }
    compute_latency_tails(&step_ns)
}

fn measure_step_latencies_helly(
    window: &ExactRat,
    events: &[HellyContribution],
) -> (Vec<bool>, usize, LatencyTailStats) {
    let mut dq = HellyDeque::new(window.clone());
    let mut step_ns = Vec::with_capacity(events.len());
    let mut out = Vec::with_capacity(events.len());
    let mut max_q = 0usize;
    for ev in events {
        let t0 = Instant::now();
        let v = dq.step_in_place(ev);
        step_ns.push(t0.elapsed().as_nanos());
        out.push(v);
        let (a, b, c, d, e) = dq.queue_lens();
        max_q = max_q.max(a + b + c + d + e);
    }
    (out, max_q, compute_latency_tails(&step_ns))
}

pub fn run_online_clone_worker(monitor: &str, n: usize) -> Result<CloneWorkerResult, String> {
    if n == 0 {
        return Err("online-clone-worker: `n` must be > 0".to_string());
    }
    let _max_ts_i64 = i64::try_from(n)
        .ok()
        .and_then(|v| v.checked_add(10))
        .and_then(|v| v.checked_neg())
        .ok_or_else(|| format!("online-clone-worker: `n={n}` overflows i64 bounds"))?;
    let mut ts = crate::provenance::try_alloc_vec::<ExactRat>(n, "online_clone_worker.ts")?;
    let warmup = 3usize;
    let timed = 10usize;
    let wide_w = ExactRat::from_i64(1_000_000_000);
    let iv_zero = Interval::closed(ExactRat::zero(), wide_w.clone());
    let iv_pos = Interval::closed(ExactRat::one(), wide_w.clone());
    for i in 0..n {
        ts.push(ExactRat::from_i64((i as i64) + 10));
    }

    let elem_size_since = std::mem::size_of::<ExactRat>() as u64;
    let sz_fg = std::mem::size_of::<ExactRat>() as u64;
    let sz_dl = std::mem::size_of::<(ExactRat, LowerBound)>() as u64;
    let sz_du = std::mem::size_of::<(ExactRat, UpperBound)>() as u64;
    let sz_eq = std::mem::size_of::<(ExactRat, ExactRat)>() as u64;
    let sz_ec = std::mem::size_of::<(ExactRat, usize)>() as u64;

    let (stats, final_items, cum_cloned, est_bytes) = match monitor {
        "since_pure" => {
            let (stats, (final_len, copied)) = time_runs(warmup, timed, || {
                let mut q = SinceQueue::new(iv_pos.clone());
                let mut copied = 0u64;
                for t in &ts {
                    copied += q.anchors_len() as u64;
                    let v = q.step(t.clone(), true, true);
                    std::hint::black_box(v);
                }
                (q.anchors_len(), copied)
            });
            (stats, final_len, copied, copied * elem_size_since)
        }
        "since_in_place" => {
            let (stats, final_len) = time_runs(warmup, timed, || {
                let mut q = SinceQueue::new(iv_pos.clone());
                for t in &ts {
                    let v = q.step_in_place(t.clone(), true, true);
                    std::hint::black_box(v);
                }
                q.anchors_len()
            });
            (stats, final_len, 0u64, 0u64)
        }
        "single_anchor" => {
            let (stats, final_len) = time_runs(warmup, timed, || {
                let mut s = SingleAnchor::new(iv_zero.clone()).unwrap();
                for t in &ts {
                    let v = s.step(t.clone(), true, true);
                    std::hint::black_box(v);
                }
                usize::from(s.has_anchor())
            });
            (stats, final_len, 0u64, 0u64)
        }
        "helly_pure" | "helly_in_place" => {
            let is_pure = monitor == "helly_pure";
            // Monotone non-dominated bounds + distinct exclusions keep all queues growing without expiry!
            let mut contribs =
                crate::provenance::try_alloc_vec::<HellyContribution>(n, "online_clone_worker.helly")?;
            for i in 0..n {
                contribs.push(HellyContribution {
                    ts: ts[i].clone(),
                    guard_ok: true,
                    opt_lower: Some(LowerBound::Finite {
                        val: ExactRat::from_i64(-(i as i64) - 10),
                        strict: false,
                    }),
                    opt_upper: Some(UpperBound::Finite {
                        val: ExactRat::from_i64((i as i64) + 10),
                        strict: false,
                    }),
                    opt_excl: Some(ExactRat::from_i64(i as i64)),
                });
            }

            let (stats, (final_len, copied, copied_bytes)) = time_runs(warmup, timed, || {
                let mut dq = HellyDeque::new(wide_w.clone());
                let mut copied_items = 0u64;
                let mut copied_bytes = 0u64;
                for c in &contribs {
                    let (fg, dl, du, eq, ec) = dq.queue_lens();
                    if is_pure {
                        copied_items += (fg + dl + du + eq + ec) as u64;
                        copied_bytes += (fg as u64) * sz_fg
                            + (dl as u64) * sz_dl
                            + (du as u64) * sz_du
                            + (eq as u64) * sz_eq
                            + (ec as u64) * sz_ec;
                        let v = dq.step(c);
                        std::hint::black_box(v);
                    } else {
                        let v = dq.step_in_place(c);
                        std::hint::black_box(v);
                    }
                }
                let (fg, dl, du, eq, ec) = dq.queue_lens();
                (fg + dl + du + eq + ec, copied_items, copied_bytes)
            });
            (stats, final_len, copied, copied_bytes)
        }
        other => return Err(format!("unknown online clone monitor `{other}`")),
    };

    let mem = read_proc_status_kib();
    Ok(CloneWorkerResult {
        monitor: monitor.to_string(),
        n,
        elapsed_median_ms: stats.median_ms,
        elapsed_iqr_ms: stats.iqr_ms,
        final_active_items: final_items,
        cumulative_cloned_items: cum_cloned,
        estimated_cloned_bytes: est_bytes,
        vm_rss_kib: mem.vm_rss_kib,
        vm_hwm_kib: mem.vm_hwm_kib,
    })
}

fn make_window_snapshot(i: usize) -> Snapshot {
    let mut snap = Snapshot::new();
    // Attach 8 tuples per event (~realistic snapshot payload size) to highlight RSS growth when retention is unbounded
    let tuples: Vec<Vec<ExactRat>> = (0..8)
        .map(|k| vec![ExactRat::from_i64((i * 8 + k) as i64)])
        .collect();
    snap.insert("R", tuples);
    if i % 100 == 0 {
        snap.insert("Ping", vec![vec![]]);
    }
    snap
}

fn evict_window_step(
    wb: &mut WindowBuffer,
    active_snaps: &mut VecDeque<Snapshot>,
    now_ts: &ExactRat,
    horizon: &ExactRat,
) -> usize {
    let cutoff = now_ts.sub(horizon);
    let dropped = wb.evict(&cutoff, now_ts, horizon);
    for _ in 0..dropped {
        let _ = active_snaps.pop_front();
    }
    dropped
}

pub fn run_window_rss_worker(
    n: usize,
    window: i64,
    evict_enabled: bool,
    evict_stride: usize,
) -> Result<WindowRssWorkerResult, String> {
    if n == 0 {
        return Err("window-rss-worker: `n` must be > 0".to_string());
    }
    if window <= 0 {
        return Err("window-rss-worker: `window` must be > 0".to_string());
    }
    if evict_stride == 0 {
        return Err("window-rss-worker: `evict_stride` must be > 0".to_string());
    }
    i64::try_from(n)
        .ok()
        .and_then(|v| v.checked_mul(8))
        .and_then(|v| v.checked_add(8))
        .ok_or_else(|| format!("window-rss-worker: `n={n}` overflows i64 bounds"))?;
    let horizon = ExactRat::from_i64(window);
    let mut wb = WindowBuffer::new();
    let mut active_snaps: VecDeque<Snapshot> = VecDeque::new();
    let mut max_active = 0usize;
    let mut total_evicted = 0usize;

    // Build small representative past-only formula Once_[0, W](Ping()) for [M-17] parity check
    let formula = CoreFormula::Once(
        Interval::closed(ExactRat::zero(), horizon.clone()),
        Box::new(CoreFormula::Rel {
            rel: "Ping".to_string(),
            args: vec![],
        }),
    );
    let plan = compile_lra(&formula).map_err(|e| format!("compile window check: {e:?}"))?;

    // Check [M-17] parity only on the tail sub-window when n is large so full trace check stays instantaneous
    let mut full_ts = Vec::with_capacity(if n <= 50_000 { n } else { 0 });
    let mut full_snaps = Vec::with_capacity(if n <= 50_000 { n } else { 0 });

    let t0 = Instant::now();
    for i in 0..n {
        let now_ts = ExactRat::from_i64(i as i64);
        let snap = make_window_snapshot(i);
        wb.push(now_ts.clone(), i);
        active_snaps.push_back(snap.clone());
        if n <= 50_000 {
            full_ts.push(now_ts.clone());
            full_snaps.push(snap);
        }

        if evict_enabled && (i + 1) % evict_stride == 0 {
            total_evicted += evict_window_step(&mut wb, &mut active_snaps, &now_ts, &horizon);
        }
        max_active = max_active.max(wb.len());
    }
    if evict_enabled {
        let now_ts = ExactRat::from_i64((n - 1) as i64);
        total_evicted += evict_window_step(&mut wb, &mut active_snaps, &now_ts, &horizon);
    }
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1e3;

    // Verify [M-17] horizon-safe evaluation parity at final anchor `now_ts`
    let ts_vec: Vec<ExactRat> = wb.ts_vec();
    let snaps_vec: Vec<Snapshot> = active_snaps.iter().cloned().collect();
    let evicted_trace = IndexedTrace::from_parts(ts_vec, snaps_vec, wb.base_idx())
        .map_err(|e| format!("evicted trace: {e}"))?;
    let anchor_evicted = evicted_trace.ts().len() - 1;
    let ans_evicted = eval_plan(&plan, &evicted_trace, anchor_evicted, &[]);

    let parity_ok = if n <= 50_000 {
        let full_trace = IndexedTrace::from_parts(full_ts, full_snaps, 0)
            .map_err(|e| format!("full trace: {e}"))?;
        let ans_full = eval_plan(&plan, &full_trace, n - 1, &[]);
        ans_evicted == ans_full && ans_evicted
    } else {
        // Also verify against an isolated last-window trace slice
        let start = n.saturating_sub((window as usize) + 5);
        let ref_ts: Vec<ExactRat> = (start..n).map(|i| ExactRat::from_i64(i as i64)).collect();
        let ref_snaps: Vec<Snapshot> = (start..n).map(make_window_snapshot).collect();
        let ref_trace = IndexedTrace::from_parts(ref_ts, ref_snaps, start)
            .map_err(|e| format!("ref slice trace: {e}"))?;
        let ans_ref = eval_plan(&plan, &ref_trace, ref_trace.ts().len() - 1, &[]);
        ans_evicted == ans_ref && ans_evicted
    };

    let mem = read_proc_status_kib();
    Ok(WindowRssWorkerResult {
        evict_enabled,
        evict_stride,
        n,
        window,
        elapsed_ms,
        max_active_len: max_active,
        final_active_len: wb.len(),
        total_evicted,
        final_base_idx: wb.base_idx(),
        vm_rss_kib: mem.vm_rss_kib,
        vm_hwm_kib: mem.vm_hwm_kib,
        horizon_eval_parity_ok: parity_ok,
    })
}

#[allow(clippy::too_many_arguments)]
fn bench_since_monitor(
    rows: &mut Vec<OnlineTailRow>,
    workload: &str,
    param_name: &str,
    param_val: usize,
    monitor: &str,
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    iv: &Interval,
    expected: &[bool],
    use_single_anchor: bool,
    warmup: usize,
    timed: usize,
) {
    let n = ts.len();
    let (_out, mq, st, ok) = measure_stream(warmup, timed, expected, || {
        let mut out = Vec::with_capacity(n);
        if use_single_anchor {
            let mut s = SingleAnchor::new(iv.clone()).unwrap();
            for i in 0..n {
                out.push(s.step(ts[i].clone(), theta[i], eta[i]));
            }
            (out, 1)
        } else {
            let mut q = SinceQueue::new(iv.clone());
            let mut mq = 0usize;
            for i in 0..n {
                out.push(q.step_in_place(ts[i].clone(), theta[i], eta[i]));
                mq = mq.max(q.anchors_len());
            }
            (out, mq)
        }
    });
    let tails = measure_step_latencies_since(ts, theta, eta, iv, use_single_anchor);
    rows.push(OnlineTailRow {
        workload: workload.to_string(),
        param_name: param_name.to_string(),
        param_val,
        n,
        monitor: monitor.to_string(),
        full_stream_timing: st,
        step_tails: tails,
        max_queue_len: mq,
        parity_ok: ok,
    });
}

#[allow(clippy::too_many_arguments)]
fn bench_helly_monitor(
    rows: &mut Vec<OnlineTailRow>,
    workload: &str,
    param_name: &str,
    param_val: usize,
    w: &ExactRat,
    events: &[HellyContribution],
    warmup: usize,
    timed: usize,
) {
    let n = events.len();
    let (ref_hd, mq_hd, tails_hd) = measure_step_latencies_helly(w, events);
    let (_out_hd, _, st_hd, ok_hd) = measure_stream(warmup, timed, &ref_hd, || {
        let mut dq = HellyDeque::new(w.clone());
        let mut out = Vec::with_capacity(n);
        let mut mq = 0usize;
        for ev in events {
            out.push(dq.step_in_place(ev));
            let (a, b, c, d, e) = dq.queue_lens();
            mq = mq.max(a + b + c + d + e);
        }
        (out, mq)
    });
    rows.push(OnlineTailRow {
        workload: workload.to_string(),
        param_name: param_name.to_string(),
        param_val,
        n,
        monitor: "HellyDeque".to_string(),
        full_stream_timing: st_hd,
        step_tails: tails_hd,
        max_queue_len: mq_hd,
        parity_ok: ok_hd,
    });
}

fn spawn_worker_json<T: DeserializeOwned>(
    exe: &Path,
    worker: &str,
    args: &[String],
) -> Result<T, String> {
    let out = Command::new(exe)
        .arg(worker)
        .args(args)
        .output()
        .map_err(|e| format!("spawn {worker}: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "{worker} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    serde_json::from_slice::<T>(&out.stdout).map_err(|e| format!("parse {worker} output: {e}"))
}

pub fn run_claim4(
    out_dir: &Path,
    provenance: &Provenance,
    profile: &str,
    seed: u64,
) -> Result<Claim4Report, String> {
    crate::provenance::validate_profile(profile)?;
    let warmup = 3usize;
    let timed = 10usize;
    let is_full = profile == "full";
    let tail_n = if is_full { 100_000 } else { 20_000 };

    let mut online_tail_rows = Vec::new();

    // 4a.1 Steady sliding window sweeps (W in {10, 100, 1000})
    let (ts_steady, theta_steady, eta_steady) =
        gen_temporal_trace(seed ^ 0x4444_0001, tail_n, SkewKind::Uniform, BitWidthKind::SmallI128);
    let helly_base_events: Vec<HellyContribution> = ts_steady
        .iter()
        .enumerate()
        .map(|(i, t)| HellyContribution {
            ts: t.clone(),
            guard_ok: i % 29 != 0,
            opt_lower: Some(LowerBound::Finite {
                val: ExactRat::from_i64((i % 7) as i64),
                strict: i % 2 == 0,
            }),
            opt_upper: Some(UpperBound::Finite {
                val: ExactRat::from_i64(10 + (i % 7) as i64),
                strict: i % 3 == 0,
            }),
            opt_excl: if i % 5 == 0 {
                Some(ExactRat::from_i64((i % 11) as i64))
            } else {
                None
            },
        })
        .collect();

    for &w in &[10usize, 100, 1_000] {
        let iv_zero = Interval::closed(ExactRat::zero(), ExactRat::from_i64(w as i64));
        let iv_pos = Interval::closed(ExactRat::one(), ExactRat::from_i64(w as i64));
        let ref_zero = parallel_since_with_mode(&ts_steady, &theta_steady, &eta_steady, &iv_zero, ScanMode::MergeRank);
        let ref_pos = parallel_since_with_mode(&ts_steady, &theta_steady, &eta_steady, &iv_pos, ScanMode::MergeRank);

        bench_since_monitor(
            &mut online_tail_rows, "steady_window", "W", w, "SinceQueue_0inI",
            &ts_steady, &theta_steady, &eta_steady, &iv_zero, &ref_zero, false, warmup, timed,
        );
        bench_since_monitor(
            &mut online_tail_rows, "steady_window", "W", w, "SinceQueue_0notInI",
            &ts_steady, &theta_steady, &eta_steady, &iv_pos, &ref_pos, false, warmup, timed,
        );
        bench_since_monitor(
            &mut online_tail_rows, "steady_window", "W", w, "SingleAnchor",
            &ts_steady, &theta_steady, &eta_steady, &iv_zero, &ref_zero, true, warmup, timed,
        );
        let w_rat = ExactRat::from_i64(w as i64);
        bench_helly_monitor(
            &mut online_tail_rows, "steady_window", "W", w, &w_rat, &helly_base_events, warmup, timed,
        );
    }

    // 4a.2 Timestamp-jump burst expiry ([M-5] Theta(q) stall vs SingleAnchor O(1))
    for &burst_q in &[100usize, 1_000, 4_000] {
        let (ts_b, th_b, et_b, iv_pos) =
            gen_burst_jump_temporal_trace(seed ^ (burst_q as u64 * 0x888), tail_n, burst_q, 50);
        let iv_zero = Interval::closed(ExactRat::zero(), ExactRat::from_i64(50));
        let ref_pos = parallel_since_with_mode(&ts_b, &th_b, &et_b, &iv_pos, ScanMode::MergeRank);
        let ref_zero = parallel_since_with_mode(&ts_b, &th_b, &et_b, &iv_zero, ScanMode::MergeRank);

        bench_since_monitor(
            &mut online_tail_rows, "burst_jump_expiry", "burst_q", burst_q, "SinceQueue_0notInI",
            &ts_b, &th_b, &et_b, &iv_pos, &ref_pos, false, warmup, timed,
        );
        bench_since_monitor(
            &mut online_tail_rows, "burst_jump_expiry", "burst_q", burst_q, "SingleAnchor",
            &ts_b, &th_b, &et_b, &iv_zero, &ref_zero, true, warmup, timed,
        );
        let (w_helly, helly_b) =
            gen_burst_jump_helly_trace(seed ^ (burst_q as u64 * 0x777), tail_n, burst_q, 50);
        bench_helly_monitor(
            &mut online_tail_rows, "burst_jump_expiry", "burst_q", burst_q, &w_helly, &helly_b, warmup, timed,
        );
    }

    // 4b. Zero-expiry growing-window clone separation via isolated fresh child processes
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let mut clone_rows = Vec::new();
    let clone_specs: [(&str, &[usize]); 5] = [
        ("since_pure", &[500, 1_000, 2_000, 5_000]),
        ("since_in_place", &[500, 1_000, 2_000, 5_000, 20_000]),
        ("single_anchor", &[500, 1_000, 2_000, 5_000, 20_000]),
        ("helly_pure", &[200, 500, 1_000, 2_000]),
        ("helly_in_place", &[200, 500, 1_000, 2_000, 10_000]),
    ];
    for (mon, ns) in clone_specs {
        for n in ns {
            let args = vec![
                "--monitor".to_string(),
                mon.to_string(),
                "--n".to_string(),
                n.to_string(),
            ];
            clone_rows.push(spawn_worker_json::<CloneWorkerResult>(
                &exe,
                "online-clone-worker",
                &args,
            )?);
        }
    }

    // 4c. Watermark-bounded memory via isolated fresh child processes (`WindowBuffer::evict`)
    let mut rss_rows = Vec::new();
    let rss_n = if is_full { 1_000_000usize } else { 250_000usize };
    let rss_configs = [
        (rss_n, 1_000i64, false, 1_000usize),
        (rss_n, 1_000i64, true, 1_000usize),
        (50_000usize, 1_000i64, false, 1usize),
        (50_000usize, 1_000i64, true, 1usize),
    ];
    for (wn, ww, evict_on, stride) in rss_configs {
        let mut args = vec![
            "--n".to_string(),
            wn.to_string(),
            "--window".to_string(),
            ww.to_string(),
            "--stride".to_string(),
            stride.to_string(),
        ];
        if evict_on {
            args.push("--evict".to_string());
        }
        rss_rows.push(spawn_worker_json::<WindowRssWorkerResult>(
            &exe,
            "window-rss-worker",
            &args,
        )?);
    }

    let all_parity_ok = online_tail_rows.iter().all(|r| r.parity_ok)
        && rss_rows.iter().all(|r| r.horizon_eval_parity_ok);

    let report = Claim4Report {
        provenance: provenance.clone(),
        online_tail_rows,
        clone_separation_rows: clone_rows,
        window_rss_rows: rss_rows,
        all_parity_ok,
    };

    write_json_pretty(&out_dir.join("claim4_summary.json"), &report)?;

    write_csv_with_provenance(
        &out_dir.join("claim4_online_tails.csv"),
        provenance,
        &[
            "workload",
            "param_name",
            "param_val",
            "n",
            "monitor",
            "stream_median_ms",
            "stream_iqr_ms",
            "p50_ns",
            "p99_ns",
            "p99_9_ns",
            "max_ns",
            "max_queue_len",
            "parity_ok",
        ],
        &report
            .online_tail_rows
            .iter()
            .map(|r| {
                vec![
                    r.workload.clone(),
                    r.param_name.clone(),
                    r.param_val.to_string(),
                    r.n.to_string(),
                    r.monitor.clone(),
                    format!("{:.6}", r.full_stream_timing.median_ms),
                    format!("{:.6}", r.full_stream_timing.iqr_ms),
                    format!("{:.1}", r.step_tails.p50_ns),
                    format!("{:.1}", r.step_tails.p99_ns),
                    format!("{:.1}", r.step_tails.p99_9_ns),
                    format!("{:.1}", r.step_tails.max_ns),
                    r.max_queue_len.to_string(),
                    r.parity_ok.to_string(),
                ]
            })
            .collect::<Vec<_>>(),
    )?;

    write_csv_with_provenance(
        &out_dir.join("claim4_clone_separation.csv"),
        provenance,
        &[
            "monitor",
            "n",
            "elapsed_median_ms",
            "elapsed_iqr_ms",
            "final_active_items",
            "cumulative_cloned_items",
            "estimated_cloned_bytes",
            "vm_rss_kib",
            "vm_hwm_kib",
        ],
        &report
            .clone_separation_rows
            .iter()
            .map(|r| {
                vec![
                    r.monitor.clone(),
                    r.n.to_string(),
                    format!("{:.6}", r.elapsed_median_ms),
                    format!("{:.6}", r.elapsed_iqr_ms),
                    r.final_active_items.to_string(),
                    r.cumulative_cloned_items.to_string(),
                    r.estimated_cloned_bytes.to_string(),
                    r.vm_rss_kib.to_string(),
                    r.vm_hwm_kib.to_string(),
                ]
            })
            .collect::<Vec<_>>(),
    )?;

    write_csv_with_provenance(
        &out_dir.join("claim4_window_rss.csv"),
        provenance,
        &[
            "evict_enabled",
            "evict_stride",
            "n",
            "window",
            "elapsed_ms",
            "max_active_len",
            "final_active_len",
            "total_evicted",
            "final_base_idx",
            "vm_rss_kib",
            "vm_hwm_kib",
            "horizon_eval_parity_ok",
        ],
        &report
            .window_rss_rows
            .iter()
            .map(|r| {
                vec![
                    r.evict_enabled.to_string(),
                    r.evict_stride.to_string(),
                    r.n.to_string(),
                    r.window.to_string(),
                    format!("{:.4}", r.elapsed_ms),
                    r.max_active_len.to_string(),
                    r.final_active_len.to_string(),
                    r.total_evicted.to_string(),
                    r.final_base_idx.to_string(),
                    r.vm_rss_kib.to_string(),
                    r.vm_hwm_kib.to_string(),
                    r.horizon_eval_parity_ok.to_string(),
                ]
            })
            .collect::<Vec<_>>(),
    )?;

    if !report.all_parity_ok {
        return Err(
            "claim4 parity gate failed: one or more rows recorded parity_ok=false".to_string(),
        );
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn claim4_minor2_excl_counts_included_and_minor3_zero_params_rejected() {
        assert!(run_online_clone_worker("helly_pure", 0).is_err());
        assert!(run_online_clone_worker("since_pure", 0).is_err());
        assert!(run_window_rss_worker(0, 10, true, 1).is_err());
        assert!(run_window_rss_worker(10, 0, true, 1).is_err());
        assert!(run_window_rss_worker(10, -5, true, 1).is_err());
        assert!(run_window_rss_worker(10, 5, true, 0).is_err());

        // `helly_pure` with n distinct exclusions keeps `fg=0, dl=n, du=n, eq=n, ec=n` -> final = 4*n
        let n = 8usize;
        let res = run_online_clone_worker("helly_pure", n).expect("helly_pure n=8");
        assert_eq!(res.final_active_items, 4 * n);
        // Before step k (0..n), queue lens sum to 4*k, so total cloned = 4 * n*(n-1)/2 = 2*n*(n-1)
        let expected_cloned = (2 * n * (n - 1)) as u64;
        assert_eq!(res.cumulative_cloned_items, expected_cloned);
        let sz_dl = std::mem::size_of::<(ExactRat, LowerBound)>() as u64;
        let sz_du = std::mem::size_of::<(ExactRat, UpperBound)>() as u64;
        let sz_eq = std::mem::size_of::<(ExactRat, ExactRat)>() as u64;
        let sz_ec = std::mem::size_of::<(ExactRat, usize)>() as u64;
        let sum_pairs = (n * (n - 1) / 2) as u64;
        assert_eq!(
            res.estimated_cloned_bytes,
            sum_pairs * (sz_dl + sz_du + sz_eq + sz_ec)
        );
    }
}
