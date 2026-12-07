use std::path::Path;
use std::time::Instant;

use crv_core::{ExactRat, Interval};
use crv_cuda::{
    AdaptiveDispatcher, CpuSimBackend, ExecutionTarget, GpuBoundsMode, GpuTemporalBackend,
    HellyEventInput, HellyWindowQuery, eval_helly_queries_exact, marshal_helly_batch,
    marshal_partitioned_trace, marshal_single_trace,
};
use crv_cuda_ffi::{CudaHardwareBackend, cuda_device_name, cuda_hardware_available};
use crv_parallel::{
    PartitionedTrace, ScanMode, parallel_partitioned_temporal, parallel_since_with_mode,
    parallel_until_with_mode,
};
use serde::Serialize;

use crate::generators::{
    BitWidthKind, SkewKind, gen_helly_batch, gen_partitioned_trace, gen_temporal_trace,
};
use crate::provenance::{
    Provenance, TimingStats, compute_timing_stats, write_csv_with_provenance, write_json_pretty,
};
use crate::z3_oracle::{direct_partitioned_ref, direct_since_ref, direct_until_ref};

#[derive(Debug, Clone, Serialize)]
pub struct SingleTraceRow {
    pub n: usize,
    pub threads: usize,
    pub op: String,
    pub mode: String,
    pub skew: String,
    pub bitwidth: String,
    pub timing: TimingStats,
    pub throughput_meps: f64,
    pub parity_ok: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct BitWidthRow {
    pub n: usize,
    pub threads: usize,
    pub bitwidth: String,
    pub engine: String,
    pub timing: TimingStats,
    pub marshal_median_ms: f64,
    pub kernel_median_ms: f64,
    pub fallback_triggered: bool,
    pub fallback_reason: String,
    pub parity_ok: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct PartitionedCsrRow {
    pub n: usize,
    pub k_partitions: usize,
    pub skew: String,
    pub backend: String,
    pub execution_target: String,
    pub timing: TimingStats,
    pub marshal_median_ms: f64,
    pub h2d_ms: Option<f64>,
    pub kernel_median_ms: f64,
    pub d2h_ms: Option<f64>,
    pub fallback_triggered: bool,
    pub fallback_reason: String,
    pub throughput_meps: f64,
    pub parity_ok: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct HellyBatchRow {
    pub n: usize,
    pub k_partitions: usize,
    pub window_events: usize,
    pub closed_singleton_count: usize,
    pub closed_singleton_rate: f64,
    pub exact_timing: TimingStats,
    pub cuda_sim_timing: TimingStats,
    pub marshal_median_ms: f64,
    pub kernel_median_ms: f64,
    pub execution_target: String,
    pub fallback_triggered: bool,
    pub parity_ok: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct Claim3Report {
    pub provenance: Provenance,
    pub single_trace_rows: Vec<SingleTraceRow>,
    pub bitwidth_rows: Vec<BitWidthRow>,
    pub partitioned_csr_rows: Vec<PartitionedCsrRow>,
    pub helly_batch_rows: Vec<HellyBatchRow>,
    pub all_parity_ok: bool,
}

fn measure_fn<R, F: FnMut() -> R>(warmup: usize, timed: usize, mut f: F) -> (R, TimingStats) {
    for _ in 0..warmup {
        let _ = std::hint::black_box(f());
    }
    let mut samples = Vec::with_capacity(timed);
    let mut last = None;
    for _ in 0..timed {
        let t0 = Instant::now();
        let res = f();
        samples.push(t0.elapsed().as_nanos());
        last = Some(res);
    }
    (last.unwrap(), compute_timing_stats(warmup, &samples))
}

fn target_strings(target: ExecutionTarget) -> (&'static str, bool, String) {
    match target {
        ExecutionTarget::CpuSim => ("CpuSim", false, "none".to_string()),
        ExecutionTarget::CudaHardware => ("CudaHardware", false, "none".to_string()),
        ExecutionTarget::CpuFallback(r) => ("CpuFallback", true, format!("{r:?}")),
    }
}

#[allow(clippy::too_many_arguments)]
fn measure_cuda_partitioned_backend<B: GpuTemporalBackend>(
    name: &str,
    execution_target: &str,
    backend: &B,
    ptrace: &PartitionedTrace,
    iv: &Interval,
    ref_part: &[bool],
    part_n: usize,
    k: usize,
    skew_label: &str,
    warmup: usize,
    timed: usize,
) -> Result<PartitionedCsrRow, String> {
    for _ in 0..warmup {
        let (b, ig) = marshal_partitioned_trace(
            &ptrace.keys,
            &ptrace.ts,
            &ptrace.theta,
            &ptrace.eta,
            iv,
        )
        .map_err(|e| format!("marshal part: {e:?}"))?;
        let _ = backend.launch_segmented_since(&b, ig);
    }
    let mut m_ns = Vec::with_capacity(timed);
    let mut k_ns = Vec::with_capacity(timed);
    let mut tot_ns = Vec::with_capacity(timed);
    let mut last_out = None;
    for _ in 0..timed {
        let t0 = Instant::now();
        let (b, ig) = marshal_partitioned_trace(
            &ptrace.keys,
            &ptrace.ts,
            &ptrace.theta,
            &ptrace.eta,
            iv,
        )
        .map_err(|e| format!("marshal part: {e:?}"))?;
        let t1 = Instant::now();
        let verdicts = backend
            .launch_segmented_since(&b, ig)
            .map_err(|e| format!("launch part ({name}): {e:?}"))?;
        let t2 = Instant::now();
        m_ns.push((t1 - t0).as_nanos());
        k_ns.push((t2 - t1).as_nanos());
        tot_ns.push((t2 - t0).as_nanos());
        last_out = Some(verdicts);
    }
    let tot_s = compute_timing_stats(warmup, &tot_ns);
    let m_s = compute_timing_stats(warmup, &m_ns);
    let k_s = compute_timing_stats(warmup, &k_ns);
    let meps = if tot_s.median_ms > 0.0 {
        (part_n as f64) / (tot_s.median_ms * 1_000.0)
    } else {
        0.0
    };
    Ok(PartitionedCsrRow {
        n: part_n,
        k_partitions: k,
        skew: skew_label.to_string(),
        backend: name.to_string(),
        execution_target: execution_target.to_string(),
        timing: tot_s,
        marshal_median_ms: m_s.median_ms,
        h2d_ms: None,
        kernel_median_ms: k_s.median_ms,
        d2h_ms: None,
        fallback_triggered: false,
        fallback_reason: "none".to_string(),
        throughput_meps: meps,
        parity_ok: last_out.unwrap() == ref_part,
    })
}

#[allow(clippy::too_many_arguments)]
fn measure_cuda_helly_backend<B: GpuTemporalBackend>(
    execution_target: &str,
    backend: &B,
    seg_offsets: &[usize],
    events: &[HellyEventInput],
    queries: &[HellyWindowQuery],
    exact_out: &[(bool, bool)],
    exact_stats: &TimingStats,
    closed_cnt: usize,
    hn: usize,
    hk: usize,
    warmup: usize,
    timed: usize,
) -> Result<HellyBatchRow, String> {
    for _ in 0..warmup {
        let b = marshal_helly_batch(seg_offsets, events, queries)
            .map_err(|e| format!("marshal helly warmup: {e:?}"))?;
        let _ = backend
            .launch_helly_queries(&b)
            .map_err(|e| format!("launch helly warmup ({execution_target}): {e:?}"))?;
    }
    let mut m_ns = Vec::with_capacity(timed);
    let mut k_ns = Vec::with_capacity(timed);
    let mut tot_ns = Vec::with_capacity(timed);
    let mut last_out = None;
    for _ in 0..timed {
        let t0 = Instant::now();
        let b = marshal_helly_batch(seg_offsets, events, queries)
            .map_err(|e| format!("marshal helly: {e:?}"))?;
        let t1 = Instant::now();
        let out = backend
            .launch_helly_queries(&b)
            .map_err(|e| format!("launch helly ({execution_target}): {e:?}"))?;
        let t2 = Instant::now();
        m_ns.push((t1 - t0).as_nanos());
        k_ns.push((t2 - t1).as_nanos());
        tot_ns.push((t2 - t0).as_nanos());
        last_out = Some(out);
    }
    let out = last_out.unwrap();
    let parity_ok = exact_out == out.as_slice();
    let tot_s = compute_timing_stats(warmup, &tot_ns);
    let m_s = compute_timing_stats(warmup, &m_ns);
    let k_s = compute_timing_stats(warmup, &k_ns);
    Ok(HellyBatchRow {
        n: hn,
        k_partitions: hk,
        window_events: 16,
        closed_singleton_count: closed_cnt,
        closed_singleton_rate: (closed_cnt as f64) / (queries.len().max(1) as f64),
        exact_timing: exact_stats.clone(),
        cuda_sim_timing: tot_s,
        marshal_median_ms: m_s.median_ms,
        kernel_median_ms: k_s.median_ms,
        execution_target: execution_target.to_string(),
        fallback_triggered: false,
        parity_ok,
    })
}

pub fn run_claim3(
    out_dir: &Path,
    provenance: &Provenance,
    profile: &str,
    seed: u64,
) -> Result<Claim3Report, String> {
    let warmup = 3usize;
    let timed = 10usize;
    let is_full = profile == "full";
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(10));

    // 1. Single-trace CPU scaling & thread sweep (MergeRank vs BinarySearch)
    let single_ns: Vec<usize> = if is_full {
        vec![1_000, 10_000, 100_000, 1_000_000]
    } else {
        vec![1_000, 10_000, 100_000]
    };
    let thread_counts: Vec<usize> = vec![1, 2, 4, 8, 16];
    let mut single_rows = Vec::new();

    for &n in &single_ns {
        for skew in [SkewKind::Uniform, SkewKind::HeavyTies] {
            let (ts, theta, eta) = gen_temporal_trace(
                seed ^ (n as u64) ^ ((skew as u64 + 1) * 0x1000),
                n,
                skew,
                BitWidthKind::SmallI128,
            );
            let ref_since = if n <= 1_000 {
                direct_since_ref(&ts, &theta, &eta, &iv)
            } else {
                parallel_since_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank)
            };
            let ref_until = if n <= 1_000 {
                direct_until_ref(&ts, &theta, &eta, &iv)
            } else {
                parallel_until_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank)
            };

            let threads_for_n: Vec<usize> = if n == 100_000 || (is_full && n >= 100_000) {
                thread_counts.clone()
            } else {
                vec![1, 4, 16]
            };

            for &threads in &threads_for_n {
                let pool = rayon::ThreadPoolBuilder::new()
                    .num_threads(threads)
                    .build()
                    .map_err(|e| format!("rayon pool {threads}: {e}"))?;

                for op in ["since", "until"] {
                    for (mode_name, mode) in [
                        ("MergeRank", ScanMode::MergeRank),
                        ("BinarySearch", ScanMode::BinarySearch),
                    ] {
                        let (out, stats) = pool.install(|| {
                            measure_fn(warmup, timed, || {
                                if op == "since" {
                                    parallel_since_with_mode(&ts, &theta, &eta, &iv, mode)
                                } else {
                                    parallel_until_with_mode(&ts, &theta, &eta, &iv, mode)
                                }
                            })
                        });
                        let parity_ok = if op == "since" {
                            out == ref_since
                        } else {
                            out == ref_until
                        };
                        let meps = if stats.median_ms > 0.0 {
                            (n as f64) / (stats.median_ms * 1_000.0)
                        } else {
                            0.0
                        };
                        single_rows.push(SingleTraceRow {
                            n,
                            threads,
                            op: op.to_string(),
                            mode: mode_name.to_string(),
                            skew: skew.label().to_string(),
                            bitwidth: BitWidthKind::SmallI128.label().to_string(),
                            timing: stats,
                            throughput_meps: meps,
                            parity_ok,
                        });
                    }
                }
            }
        }
    }

    // 2. Rational bit-width sweep: SmallI128 vs MixedPrimesLcmOverflow vs BigRationalExact
    let bw_ns: Vec<usize> = if is_full {
        vec![1_000, 10_000, 50_000]
    } else {
        vec![1_000, 10_000]
    };
    let mut bitwidth_rows = Vec::new();
    for &n in &bw_ns {
        for bw in [
            BitWidthKind::SmallI128,
            BitWidthKind::MixedPrimesLcmOverflow,
            BitWidthKind::BigRationalExact,
        ] {
            let (ts, theta, eta) =
                gen_temporal_trace(seed ^ (n as u64) ^ ((bw as u64 + 1) * 0x9999), n, SkewKind::Uniform, bw);
            let ref_since = if n <= 1_000 {
                direct_since_ref(&ts, &theta, &eta, &iv)
            } else {
                parallel_since_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank)
            };
            for &threads in &[1usize, 16usize] {
                let pool = rayon::ThreadPoolBuilder::new()
                    .num_threads(threads)
                    .build()
                    .map_err(|e| format!("rayon pool {threads}: {e}"))?;
                for (eng_name, mode) in [
                    ("cpu_merge_rank", ScanMode::MergeRank),
                    ("cpu_binary_search", ScanMode::BinarySearch),
                ] {
                    let (out, stats) = pool.install(|| {
                        measure_fn(warmup, timed, || {
                            parallel_since_with_mode(&ts, &theta, &eta, &iv, mode)
                        })
                    });
                    bitwidth_rows.push(BitWidthRow {
                        n,
                        threads,
                        bitwidth: bw.label().to_string(),
                        engine: eng_name.to_string(),
                        timing: stats,
                        marshal_median_ms: 0.0,
                        kernel_median_ms: 0.0,
                        fallback_triggered: false,
                        fallback_reason: "n/a".to_string(),
                        parity_ok: out == ref_since,
                    });
                }
            }

            // AdaptiveDispatcher breakdown on CpuSimBackend (quantifying fallback trigger & marshaling cost)
            for (eng_name, gmode) in [
                ("cuda_sim_bsearch", GpuBoundsMode::BinarySearch),
                ("cuda_sim_merge", GpuBoundsMode::MergePath),
            ] {
                let disp = AdaptiveDispatcher::new(CpuSimBackend::new(256, gmode), 1);
                let mut marshal_ns = Vec::with_capacity(timed);
                let mut kernel_ns = Vec::with_capacity(timed);
                let mut total_ns = Vec::with_capacity(timed);
                for _ in 0..warmup {
                    let _ = disp.eval_single_temporal(&ts, &theta, &eta, &iv, false);
                }
                let mut last_res = None;
                let mut fb_trig = false;
                let mut fb_reason = "none".to_string();
                for _ in 0..timed {
                    let t_tot = Instant::now();
                    let t_m = Instant::now();
                    let marshaled = marshal_single_trace(&ts, &theta, &eta, &iv);
                    let m_el = t_m.elapsed().as_nanos();
                    match marshaled {
                        Ok((batch, iv_gpu)) => {
                            let t_k = Instant::now();
                            let verdicts = disp
                                .backend
                                .launch_segmented_since(&batch, iv_gpu)
                                .map_err(|e| format!("cpusim err: {e:?}"))?;
                            kernel_ns.push(t_k.elapsed().as_nanos());
                            marshal_ns.push(m_el);
                            total_ns.push(t_tot.elapsed().as_nanos());
                            last_res = Some(verdicts);
                            fb_trig = false;
                            fb_reason = "none".to_string();
                        }
                        Err(err) => {
                            marshal_ns.push(m_el);
                            let t_k = Instant::now();
                            let (verdicts, stats) = disp
                                .eval_single_temporal(&ts, &theta, &eta, &iv, false)
                                .map_err(|e| format!("dispatcher err: {e:?}"))?;
                            kernel_ns.push(t_k.elapsed().as_nanos());
                            total_ns.push(t_tot.elapsed().as_nanos());
                            let (_, trig, reason) = target_strings(stats.target);
                            fb_trig = trig;
                            fb_reason = if trig { reason } else { format!("{err:?}") };
                            last_res = Some(verdicts);
                        }
                    }
                }
                let tot_stats = compute_timing_stats(warmup, &total_ns);
                let m_stats = compute_timing_stats(warmup, &marshal_ns);
                let k_stats = compute_timing_stats(warmup, &kernel_ns);
                bitwidth_rows.push(BitWidthRow {
                    n,
                    threads: 1,
                    bitwidth: bw.label().to_string(),
                    engine: eng_name.to_string(),
                    timing: tot_stats,
                    marshal_median_ms: m_stats.median_ms,
                    kernel_median_ms: k_stats.median_ms,
                    fallback_triggered: fb_trig,
                    fallback_reason: fb_reason,
                    parity_ok: last_res.unwrap() == ref_since,
                });
            }
        }
    }

    // 3. Partitioned CSR multi-segment scaling & CpuSim breakdown
    let part_n = if is_full { 1_000_000 } else { 50_000 };
    let k_list: Vec<usize> = if is_full {
        vec![1, 16, 256, 4096]
    } else {
        vec![1, 16, 256, 1024]
    };
    let mut part_rows = Vec::new();
    let pool16 = rayon::ThreadPoolBuilder::new()
        .num_threads(16)
        .build()
        .map_err(|e| format!("rayon pool 16: {e}"))?;

    for &k in &k_list {
        for skew in [SkewKind::Uniform, SkewKind::HeavyTies] {
            let ptrace = gen_partitioned_trace(
                seed ^ (k as u64 * 0x777) ^ ((skew as u64 + 1) * 0x222),
                part_n,
                k,
                skew,
            );
            let ref_part = if part_n <= 1_000 {
                direct_partitioned_ref(&ptrace.keys, &ptrace.ts, &ptrace.theta, &ptrace.eta, &iv, false)
            } else {
                pool16.install(|| {
                    parallel_partitioned_temporal(&ptrace, &iv, false, ScanMode::MergeRank)
                })
            };

            for (name, mode) in [
                ("cpu_rayon16_merge", ScanMode::MergeRank),
                ("cpu_rayon16_bsearch", ScanMode::BinarySearch),
            ] {
                let (out, stats) = pool16.install(|| {
                    measure_fn(warmup, timed, || {
                        parallel_partitioned_temporal(&ptrace, &iv, false, mode)
                    })
                });
                let meps = if stats.median_ms > 0.0 {
                    (part_n as f64) / (stats.median_ms * 1_000.0)
                } else {
                    0.0
                };
                part_rows.push(PartitionedCsrRow {
                    n: part_n,
                    k_partitions: k,
                    skew: skew.label().to_string(),
                    backend: name.to_string(),
                    execution_target: "CPU-Rayon-16T".to_string(),
                    timing: stats,
                    marshal_median_ms: 0.0,
                    h2d_ms: None,
                    kernel_median_ms: 0.0,
                    d2h_ms: None,
                    fallback_triggered: false,
                    fallback_reason: "none".to_string(),
                    throughput_meps: meps,
                    parity_ok: out == ref_part,
                });
            }

            for (name, gmode) in [
                ("cuda_sim_bsearch", GpuBoundsMode::BinarySearch),
                ("cuda_sim_merge", GpuBoundsMode::MergePath),
            ] {
                let backend = CpuSimBackend::new(256, gmode);
                let mut row = measure_cuda_partitioned_backend(
                    name,
                    "CpuSim",
                    &backend,
                    &ptrace,
                    &iv,
                    &ref_part,
                    part_n,
                    k,
                    skew.label(),
                    warmup,
                    timed,
                )?;
                row.h2d_ms = Some(0.0);
                row.d2h_ms = Some(0.0);
                part_rows.push(row);
            }

            if cuda_hardware_available() {
                let hw_label = match cuda_device_name() {
                    Some(dev) => format!("CudaHardware({dev})"),
                    None => "CudaHardware".to_string(),
                };
                for (name, gmode) in [
                    ("cuda_hw_bsearch", GpuBoundsMode::BinarySearch),
                    ("cuda_hw_merge", GpuBoundsMode::MergePath),
                ] {
                    let backend = CudaHardwareBackend::new(gmode);
                    part_rows.push(measure_cuda_partitioned_backend(
                        name,
                        &hw_label,
                        &backend,
                        &ptrace,
                        &iv,
                        &ref_part,
                        part_n,
                        k,
                        skew.label(),
                        warmup,
                        timed,
                    )?);
                }
            }
        }
    }

    // 4. Multi-window Helly evaluation, CpuSim & optional CudaHardware segment-tree parity
    let helly_ns: Vec<usize> = if is_full { vec![1_000, 10_000, 100_000] } else { vec![1_000, 10_000] };
    let mut helly_rows = Vec::new();
    for &hn in &helly_ns {
        for &hk in &[1usize, 16, 256] {
            let (seg_offsets, events, queries) =
                gen_helly_batch(seed ^ (hn as u64) ^ (hk as u64 * 0x555), hn, hk, 16);
            let (exact_out, exact_stats) = measure_fn(warmup, timed, || {
                eval_helly_queries_exact(&seg_offsets, &events, &queries).unwrap()
            });
            let closed_cnt = exact_out.iter().filter(|&&(_, sc)| sc).count();
            let sim_backend = CpuSimBackend::new(256, GpuBoundsMode::BinarySearch);
            helly_rows.push(measure_cuda_helly_backend(
                "CpuSim",
                &sim_backend,
                &seg_offsets,
                &events,
                &queries,
                &exact_out,
                &exact_stats,
                closed_cnt,
                hn,
                hk,
                warmup,
                timed,
            )?);

            if cuda_hardware_available() {
                let hw_label = match cuda_device_name() {
                    Some(dev) => format!("CudaHardware({dev})"),
                    None => "CudaHardware".to_string(),
                };
                let hw_backend = CudaHardwareBackend::new(GpuBoundsMode::BinarySearch);
                helly_rows.push(measure_cuda_helly_backend(
                    &hw_label,
                    &hw_backend,
                    &seg_offsets,
                    &events,
                    &queries,
                    &exact_out,
                    &exact_stats,
                    closed_cnt,
                    hn,
                    hk,
                    warmup,
                    timed,
                )?);
            }
        }
    }

    let all_parity_ok = single_rows.iter().all(|r| r.parity_ok)
        && bitwidth_rows.iter().all(|r| r.parity_ok)
        && part_rows.iter().all(|r| r.parity_ok)
        && helly_rows.iter().all(|r| r.parity_ok);

    let report = Claim3Report {
        provenance: provenance.clone(),
        single_trace_rows: single_rows,
        bitwidth_rows,
        partitioned_csr_rows: part_rows,
        helly_batch_rows: helly_rows,
        all_parity_ok,
    };

    write_json_pretty(&out_dir.join("claim3_summary.json"), &report)?;

    // Write CSV tables
    write_csv_with_provenance(
        &out_dir.join("claim3_single_trace.csv"),
        provenance,
        &[
            "n",
            "threads",
            "op",
            "mode",
            "skew",
            "bitwidth",
            "median_ms",
            "iqr_ms",
            "min_ms",
            "max_ms",
            "throughput_meps",
            "parity_ok",
        ],
        &report
            .single_trace_rows
            .iter()
            .map(|r| {
                vec![
                    r.n.to_string(),
                    r.threads.to_string(),
                    r.op.clone(),
                    r.mode.clone(),
                    r.skew.clone(),
                    r.bitwidth.clone(),
                    format!("{:.6}", r.timing.median_ms),
                    format!("{:.6}", r.timing.iqr_ms),
                    format!("{:.6}", r.timing.min_ms),
                    format!("{:.6}", r.timing.max_ms),
                    format!("{:.4}", r.throughput_meps),
                    r.parity_ok.to_string(),
                ]
            })
            .collect::<Vec<_>>(),
    )?;

    write_csv_with_provenance(
        &out_dir.join("claim3_bitwidth.csv"),
        provenance,
        &[
            "n",
            "threads",
            "bitwidth",
            "engine",
            "median_ms",
            "iqr_ms",
            "marshal_median_ms",
            "kernel_median_ms",
            "fallback_triggered",
            "fallback_reason",
            "parity_ok",
        ],
        &report
            .bitwidth_rows
            .iter()
            .map(|r| {
                vec![
                    r.n.to_string(),
                    r.threads.to_string(),
                    r.bitwidth.clone(),
                    r.engine.clone(),
                    format!("{:.6}", r.timing.median_ms),
                    format!("{:.6}", r.timing.iqr_ms),
                    format!("{:.6}", r.marshal_median_ms),
                    format!("{:.6}", r.kernel_median_ms),
                    r.fallback_triggered.to_string(),
                    r.fallback_reason.clone(),
                    r.parity_ok.to_string(),
                ]
            })
            .collect::<Vec<_>>(),
    )?;

    write_csv_with_provenance(
        &out_dir.join("claim3_partitioned_csr.csv"),
        provenance,
        &[
            "n",
            "k_partitions",
            "skew",
            "backend",
            "execution_target",
            "median_ms",
            "iqr_ms",
            "marshal_median_ms",
            "h2d_ms",
            "kernel_median_ms",
            "d2h_ms",
            "fallback_triggered",
            "fallback_reason",
            "throughput_meps",
            "parity_ok",
        ],
        &report
            .partitioned_csr_rows
            .iter()
            .map(|r| {
                vec![
                    r.n.to_string(),
                    r.k_partitions.to_string(),
                    r.skew.clone(),
                    r.backend.clone(),
                    r.execution_target.clone(),
                    format!("{:.6}", r.timing.median_ms),
                    format!("{:.6}", r.timing.iqr_ms),
                    format!("{:.6}", r.marshal_median_ms),
                    r.h2d_ms.map_or_else(|| "null".to_string(), |v| format!("{v:.6}")),
                    format!("{:.6}", r.kernel_median_ms),
                    r.d2h_ms.map_or_else(|| "null".to_string(), |v| format!("{v:.6}")),
                    r.fallback_triggered.to_string(),
                    r.fallback_reason.clone(),
                    format!("{:.4}", r.throughput_meps),
                    r.parity_ok.to_string(),
                ]
            })
            .collect::<Vec<_>>(),
    )?;

    write_csv_with_provenance(
        &out_dir.join("claim3_helly_batch.csv"),
        provenance,
        &[
            "n",
            "k_partitions",
            "window_events",
            "closed_singleton_count",
            "closed_singleton_rate",
            "exact_median_ms",
            "cuda_sim_median_ms",
            "marshal_median_ms",
            "kernel_median_ms",
            "execution_target",
            "fallback_triggered",
            "parity_ok",
        ],
        &report
            .helly_batch_rows
            .iter()
            .map(|r| {
                vec![
                    r.n.to_string(),
                    r.k_partitions.to_string(),
                    r.window_events.to_string(),
                    r.closed_singleton_count.to_string(),
                    format!("{:.4}", r.closed_singleton_rate),
                    format!("{:.6}", r.exact_timing.median_ms),
                    format!("{:.6}", r.cuda_sim_timing.median_ms),
                    format!("{:.6}", r.marshal_median_ms),
                    format!("{:.6}", r.kernel_median_ms),
                    r.execution_target.clone(),
                    r.fallback_triggered.to_string(),
                    r.parity_ok.to_string(),
                ]
            })
            .collect::<Vec<_>>(),
    )?;

    Ok(report)
}
