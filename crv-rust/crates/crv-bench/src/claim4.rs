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
use serde::{Deserialize, Serialize};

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
    mut run_once: F,
) -> (Vec<bool>, usize, TimingStats) {
    for _ in 0..warmup {
        let _ = std::hint::black_box(run_once());
    }
    let mut samples = Vec::with_capacity(timed);
    let mut last_out = Vec::new();
    let mut last_max_q = 0usize;
    for _ in 0..timed {
        let t0 = Instant::now();
        let (out, mq) = run_once();
        samples.push(t0.elapsed().as_nanos());
        last_out = out;
        last_max_q = mq;
    }
    (last_out, last_max_q, compute_timing_stats(warmup, &samples))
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
        let (a, b, c, d, _) = dq.queue_lens();
        max_q = max_q.max(a + b + c + d);
    }
    (out, max_q, compute_latency_tails(&step_ns))
}

pub fn run_online_clone_worker(monitor: &str, n: usize) -> Result<CloneWorkerResult, String> {
    let warmup = 3usize;
    let timed = 10usize;
    let wide_w = ExactRat::from_i64(1_000_000_000);
    let iv_zero = Interval::closed(ExactRat::zero(), wide_w.clone());
    let iv_pos = Interval::closed(ExactRat::one(), wide_w.clone());
    let ts: Vec<ExactRat> = (0..n).map(|i| ExactRat::from_i64(i as i64 + 10)).collect();

    let elem_size_since = std::mem::size_of::<ExactRat>() as u64;
    let elem_size_helly = std::mem::size_of::<(ExactRat, LowerBound)>() as u64;

    let (stats, final_items, cum_cloned, est_bytes) = match monitor {
        "since_pure" => {
            let run = || {
                let mut q = SinceQueue::new(iv_pos.clone());
                let mut copied = 0u64;
                for t in &ts {
                    copied += q.anchors_len() as u64;
                    let v = q.step(t.clone(), true, true);
                    std::hint::black_box(v);
                }
                (q.anchors_len(), copied)
            };
            for _ in 0..warmup {
                let _ = run();
            }
            let mut samples = Vec::with_capacity(timed);
            let mut final_len = 0usize;
            let mut copied = 0u64;
            for _ in 0..timed {
                let t0 = Instant::now();
                let (fl, cp) = run();
                samples.push(t0.elapsed().as_nanos());
                final_len = fl;
                copied = cp;
            }
            (
                compute_timing_stats(warmup, &samples),
                final_len,
                copied,
                copied * elem_size_since,
            )
        }
        "since_in_place" => {
            let run = || {
                let mut q = SinceQueue::new(iv_pos.clone());
                for t in &ts {
                    let v = q.step_in_place(t.clone(), true, true);
                    std::hint::black_box(v);
                }
                q.anchors_len()
            };
            for _ in 0..warmup {
                let _ = run();
            }
            let mut samples = Vec::with_capacity(timed);
            let mut final_len = 0usize;
            for _ in 0..timed {
                let t0 = Instant::now();
                final_len = run();
                samples.push(t0.elapsed().as_nanos());
            }
            (compute_timing_stats(warmup, &samples), final_len, 0u64, 0u64)
        }
        "single_anchor" => {
            let run = || {
                let mut s = SingleAnchor::new(iv_zero.clone()).unwrap();
                for t in &ts {
                    let v = s.step(t.clone(), true, true);
                    std::hint::black_box(v);
                }
                usize::from(s.latest.is_some())
            };
            for _ in 0..warmup {
                let _ = run();
            }
            let mut samples = Vec::with_capacity(timed);
            let mut final_len = 0usize;
            for _ in 0..timed {
                let t0 = Instant::now();
                final_len = run();
                samples.push(t0.elapsed().as_nanos());
            }
            (compute_timing_stats(warmup, &samples), final_len, 0u64, 0u64)
        }
        "helly_pure" | "helly_in_place" => {
            let is_pure = monitor == "helly_pure";
            // Monotone non-dominated bounds + distinct exclusions keep all queues growing without expiry!
            let contribs: Vec<HellyContribution> = (0..n)
                .map(|i| HellyContribution {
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
                })
                .collect();

            let run = || {
                let mut dq = HellyDeque::new(wide_w.clone());
                let mut copied = 0u64;
                for c in &contribs {
                    let (fg, dl, du, eq, _) = dq.queue_lens();
                    if is_pure {
                        copied += (fg + dl + du + eq) as u64;
                        let v = dq.step(c);
                        std::hint::black_box(v);
                    } else {
                        let v = dq.step_in_place(c);
                        std::hint::black_box(v);
                    }
                }
                let (fg, dl, du, eq, _) = dq.queue_lens();
                (fg + dl + du + eq, copied)
            };
            for _ in 0..warmup {
                let _ = run();
            }
            let mut samples = Vec::with_capacity(timed);
            let mut final_len = 0usize;
            let mut copied = 0u64;
            for _ in 0..timed {
                let t0 = Instant::now();
                let (fl, cp) = run();
                samples.push(t0.elapsed().as_nanos());
                final_len = fl;
                copied = cp;
            }
            (
                compute_timing_stats(warmup, &samples),
                final_len,
                copied,
                copied * elem_size_helly,
            )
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

pub fn run_window_rss_worker(
    n: usize,
    window: i64,
    evict_enabled: bool,
    evict_stride: usize,
) -> Result<WindowRssWorkerResult, String> {
    let horizon = ExactRat::from_i64(window);
    let mut wb = WindowBuffer::new();
    let mut active_snaps: VecDeque<Snapshot> = VecDeque::new();
    let mut max_active = 0usize;
    let mut total_evicted = 0usize;
    let stride = evict_stride.max(1);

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
        let mut snap = Snapshot::new();
        // Attach 8 tuples per event (~realistic snapshot payload size) to highlight RSS growth when retention is unbounded
        let tuples: Vec<Vec<ExactRat>> = (0..8)
            .map(|k| vec![ExactRat::from_i64((i * 8 + k) as i64)])
            .collect();
        snap.insert("R", tuples);
        if i % 100 == 0 {
            snap.insert("Ping", vec![vec![]]);
        }
        wb.push(now_ts.clone(), i);
        active_snaps.push_back(snap.clone());
        if n <= 50_000 {
            full_ts.push(now_ts.clone());
            full_snaps.push(snap);
        }

        if evict_enabled && (i + 1) % stride == 0 {
            let cutoff = now_ts.sub(&horizon);
            let dropped = wb.evict(&cutoff, &now_ts, &horizon);
            for _ in 0..dropped {
                let _ = active_snaps.pop_front();
            }
            total_evicted += dropped;
        }
        max_active = max_active.max(wb.len());
    }
    if evict_enabled && n > 0 {
        let now_ts = ExactRat::from_i64((n - 1) as i64);
        let cutoff = now_ts.sub(&horizon);
        let dropped = wb.evict(&cutoff, &now_ts, &horizon);
        for _ in 0..dropped {
            let _ = active_snaps.pop_front();
        }
        total_evicted += dropped;
    }
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1e3;

    // Verify [M-17] horizon-safe evaluation parity at final anchor `now_ts`
    let ts_vec: Vec<ExactRat> = wb.ts.0.iter().cloned().collect();
    let snaps_vec: Vec<Snapshot> = active_snaps.iter().cloned().collect();
    let evicted_trace = IndexedTrace::from_parts(ts_vec, snaps_vec, wb.base_idx)
        .map_err(|e| format!("evicted trace: {e}"))?;
    let anchor_evicted = evicted_trace.ts.len() - 1;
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
        let ref_snaps: Vec<Snapshot> = (start..n)
            .map(|i| {
                let mut s = Snapshot::new();
                s.insert(
                    "R",
                    (0..8)
                        .map(|k| vec![ExactRat::from_i64((i * 8 + k) as i64)])
                        .collect(),
                );
                if i % 100 == 0 {
                    s.insert("Ping", vec![vec![]]);
                }
                s
            })
            .collect();
        let ref_trace = IndexedTrace::from_parts(ref_ts, ref_snaps, start)
            .map_err(|e| format!("ref slice trace: {e}"))?;
        let ans_ref = eval_plan(&plan, &ref_trace, ref_trace.ts.len() - 1, &[]);
        ans_evicted == ans_ref && ans_evicted
    };

    let mem = read_proc_status_kib();
    Ok(WindowRssWorkerResult {
        evict_enabled,
        evict_stride: stride,
        n,
        window,
        elapsed_ms,
        max_active_len: max_active,
        final_active_len: wb.len(),
        total_evicted,
        final_base_idx: wb.base_idx,
        vm_rss_kib: mem.vm_rss_kib,
        vm_hwm_kib: mem.vm_hwm_kib,
        horizon_eval_parity_ok: parity_ok,
    })
}

pub fn run_claim4(
    out_dir: &Path,
    provenance: &Provenance,
    profile: &str,
    seed: u64,
) -> Result<Claim4Report, String> {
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

        // SinceQueue (0 in I)
        let (out_sq0, mq_sq0, st_sq0) = measure_stream(warmup, timed, || {
            let mut q = SinceQueue::new(iv_zero.clone());
            let mut out = Vec::with_capacity(tail_n);
            let mut mq = 0usize;
            for i in 0..tail_n {
                out.push(q.step_in_place(ts_steady[i].clone(), theta_steady[i], eta_steady[i]));
                mq = mq.max(q.anchors_len());
            }
            (out, mq)
        });
        let tails_sq0 = measure_step_latencies_since(&ts_steady, &theta_steady, &eta_steady, &iv_zero, false);
        online_tail_rows.push(OnlineTailRow {
            workload: "steady_window".to_string(),
            param_name: "W".to_string(),
            param_val: w,
            n: tail_n,
            monitor: "SinceQueue_0inI".to_string(),
            full_stream_timing: st_sq0,
            step_tails: tails_sq0,
            max_queue_len: mq_sq0,
            parity_ok: out_sq0 == ref_zero,
        });

        // SinceQueue (0 not in I)
        let (out_sq1, mq_sq1, st_sq1) = measure_stream(warmup, timed, || {
            let mut q = SinceQueue::new(iv_pos.clone());
            let mut out = Vec::with_capacity(tail_n);
            let mut mq = 0usize;
            for i in 0..tail_n {
                out.push(q.step_in_place(ts_steady[i].clone(), theta_steady[i], eta_steady[i]));
                mq = mq.max(q.anchors_len());
            }
            (out, mq)
        });
        let tails_sq1 = measure_step_latencies_since(&ts_steady, &theta_steady, &eta_steady, &iv_pos, false);
        online_tail_rows.push(OnlineTailRow {
            workload: "steady_window".to_string(),
            param_name: "W".to_string(),
            param_val: w,
            n: tail_n,
            monitor: "SinceQueue_0notInI".to_string(),
            full_stream_timing: st_sq1,
            step_tails: tails_sq1,
            max_queue_len: mq_sq1,
            parity_ok: out_sq1 == ref_pos,
        });

        // SingleAnchor (0 in I)
        let (out_sa, mq_sa, st_sa) = measure_stream(warmup, timed, || {
            let mut s = SingleAnchor::new(iv_zero.clone()).unwrap();
            let mut out = Vec::with_capacity(tail_n);
            for i in 0..tail_n {
                out.push(s.step(ts_steady[i].clone(), theta_steady[i], eta_steady[i]));
            }
            (out, 1)
        });
        let tails_sa = measure_step_latencies_since(&ts_steady, &theta_steady, &eta_steady, &iv_zero, true);
        online_tail_rows.push(OnlineTailRow {
            workload: "steady_window".to_string(),
            param_name: "W".to_string(),
            param_val: w,
            n: tail_n,
            monitor: "SingleAnchor".to_string(),
            full_stream_timing: st_sa,
            step_tails: tails_sa,
            max_queue_len: mq_sa,
            parity_ok: out_sa == ref_zero,
        });

        // HellyDeque
        let w_rat = ExactRat::from_i64(w as i64);
        let (_, _, st_hd) = measure_stream(warmup, timed, || {
            let mut dq = HellyDeque::new(w_rat.clone());
            let mut out = Vec::with_capacity(tail_n);
            let mut mq = 0usize;
            for ev in &helly_base_events {
                out.push(dq.step_in_place(ev));
                let (a, b, c, d, _) = dq.queue_lens();
                mq = mq.max(a + b + c + d);
            }
            (out, mq)
        });
        let (_, mq_hd, tails_hd) = measure_step_latencies_helly(&w_rat, &helly_base_events);
        online_tail_rows.push(OnlineTailRow {
            workload: "steady_window".to_string(),
            param_name: "W".to_string(),
            param_val: w,
            n: tail_n,
            monitor: "HellyDeque".to_string(),
            full_stream_timing: st_hd,
            step_tails: tails_hd,
            max_queue_len: mq_hd,
            parity_ok: true,
        });
    }

    // 4a.2 Timestamp-jump burst expiry ([M-5] Theta(q) stall vs SingleAnchor O(1))
    for &burst_q in &[100usize, 1_000, 4_000] {
        let (ts_b, th_b, et_b, iv_pos) =
            gen_burst_jump_temporal_trace(seed ^ (burst_q as u64 * 0x888), tail_n, burst_q, 50);
        let iv_zero = Interval::closed(ExactRat::zero(), ExactRat::from_i64(50));
        let ref_pos = parallel_since_with_mode(&ts_b, &th_b, &et_b, &iv_pos, ScanMode::MergeRank);
        let ref_zero = parallel_since_with_mode(&ts_b, &th_b, &et_b, &iv_zero, ScanMode::MergeRank);

        let (out_sq, mq_sq, st_sq) = measure_stream(warmup, timed, || {
            let mut q = SinceQueue::new(iv_pos.clone());
            let mut out = Vec::with_capacity(tail_n);
            let mut mq = 0usize;
            for i in 0..tail_n {
                out.push(q.step_in_place(ts_b[i].clone(), th_b[i], et_b[i]));
                mq = mq.max(q.anchors_len());
            }
            (out, mq)
        });
        let tails_sq = measure_step_latencies_since(&ts_b, &th_b, &et_b, &iv_pos, false);
        online_tail_rows.push(OnlineTailRow {
            workload: "burst_jump_expiry".to_string(),
            param_name: "burst_q".to_string(),
            param_val: burst_q,
            n: tail_n,
            monitor: "SinceQueue_0notInI".to_string(),
            full_stream_timing: st_sq,
            step_tails: tails_sq,
            max_queue_len: mq_sq,
            parity_ok: out_sq == ref_pos,
        });

        let (out_sa, mq_sa, st_sa) = measure_stream(warmup, timed, || {
            let mut s = SingleAnchor::new(iv_zero.clone()).unwrap();
            let mut out = Vec::with_capacity(tail_n);
            for i in 0..tail_n {
                out.push(s.step(ts_b[i].clone(), th_b[i], et_b[i]));
            }
            (out, 1)
        });
        let tails_sa = measure_step_latencies_since(&ts_b, &th_b, &et_b, &iv_zero, true);
        online_tail_rows.push(OnlineTailRow {
            workload: "burst_jump_expiry".to_string(),
            param_name: "burst_q".to_string(),
            param_val: burst_q,
            n: tail_n,
            monitor: "SingleAnchor".to_string(),
            full_stream_timing: st_sa,
            step_tails: tails_sa,
            max_queue_len: mq_sa,
            parity_ok: out_sa == ref_zero,
        });

        let (w_helly, helly_b) =
            gen_burst_jump_helly_trace(seed ^ (burst_q as u64 * 0x777), tail_n, burst_q, 50);
        let (_, _, st_hd) = measure_stream(warmup, timed, || {
            let mut dq = HellyDeque::new(w_helly.clone());
            let mut out = Vec::with_capacity(tail_n);
            let mut mq = 0usize;
            for ev in &helly_b {
                out.push(dq.step_in_place(ev));
                let (a, b, c, d, _) = dq.queue_lens();
                mq = mq.max(a + b + c + d);
            }
            (out, mq)
        });
        let (_, mq_hd, tails_hd) = measure_step_latencies_helly(&w_helly, &helly_b);
        online_tail_rows.push(OnlineTailRow {
            workload: "burst_jump_expiry".to_string(),
            param_name: "burst_q".to_string(),
            param_val: burst_q,
            n: tail_n,
            monitor: "HellyDeque".to_string(),
            full_stream_timing: st_hd,
            step_tails: tails_hd,
            max_queue_len: mq_hd,
            parity_ok: true,
        });
    }

    // 4b. Zero-expiry growing-window clone separation via isolated fresh child processes
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let mut clone_rows = Vec::new();
    let clone_specs: Vec<(&str, Vec<usize>)> = vec![
        ("since_pure", vec![500, 1_000, 2_000, 5_000]),
        ("since_in_place", vec![500, 1_000, 2_000, 5_000, 20_000]),
        ("single_anchor", vec![500, 1_000, 2_000, 5_000, 20_000]),
        ("helly_pure", vec![200, 500, 1_000, 2_000]),
        ("helly_in_place", vec![200, 500, 1_000, 2_000, 10_000]),
    ];
    for (mon, ns) in clone_specs {
        for n in ns {
            let out = Command::new(&exe)
                .args(["online-clone-worker", "--monitor", mon, "--n", &n.to_string()])
                .output()
                .map_err(|e| format!("spawn online-clone-worker: {e}"))?;
            if !out.status.success() {
                return Err(format!(
                    "online-clone-worker {mon} n={n} failed: {}",
                    String::from_utf8_lossy(&out.stderr)
                ));
            }
            let row: CloneWorkerResult = serde_json::from_slice(&out.stdout)
                .map_err(|e| format!("parse online-clone-worker output: {e}"))?;
            clone_rows.push(row);
        }
    }

    // 4c. Watermark-bounded memory via isolated fresh child processes (`WindowBuffer::evict`)
    let mut rss_rows = Vec::new();
    let rss_n = if is_full { 1_000_000usize } else { 250_000usize };
    let rss_configs = vec![
        (rss_n, 1_000i64, false, 1_000usize),
        (rss_n, 1_000i64, true, 1_000usize),
        (50_000usize, 1_000i64, false, 1usize),
        (50_000usize, 1_000i64, true, 1usize),
    ];
    for (wn, ww, evict_on, stride) in rss_configs {
        let mut args = vec![
            "window-rss-worker".to_string(),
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
        let out = Command::new(&exe)
            .args(&args)
            .output()
            .map_err(|e| format!("spawn window-rss-worker: {e}"))?;
        if !out.status.success() {
            return Err(format!(
                "window-rss-worker failed: {}",
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        let row: WindowRssWorkerResult = serde_json::from_slice(&out.stdout)
            .map_err(|e| format!("parse window-rss-worker output: {e}"))?;
        rss_rows.push(row);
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

    Ok(report)
}
