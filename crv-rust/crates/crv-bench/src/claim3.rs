use std::path::Path;
use std::time::Instant;

use crv_core::{ExactRat, Interval};
use crv_cuda::{
    AdaptiveDispatcher, CpuSimBackend, CudaPhaseTimings, ExecutionTarget, GpuBoundsMode,
    GpuTemporalBackend, HellyEventInput, HellyWindowQuery, eval_helly_queries_exact,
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
    pub dispatch_median_ms: f64,
    pub kernel_median_ms: Option<f64>,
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
    pub dispatch_median_ms: f64,
    pub h2d_ms: Option<f64>,
    pub kernel_median_ms: Option<f64>,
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
    pub dispatch_median_ms: f64,
    pub kernel_median_ms: Option<f64>,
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

pub fn measure_fn_verified<R, F, V>(
    warmup: usize,
    timed: usize,
    mut f: F,
    mut verify: V,
) -> Result<(R, TimingStats, bool), String>
where
    F: FnMut() -> R,
    V: FnMut(&R) -> bool,
{
    if timed == 0 {
        return Err("measure_fn_verified requires timed > 0".to_string());
    }
    let mut mismatch_count = 0usize;
    for _ in 0..warmup {
        let res = std::hint::black_box(f());
        if !verify(&res) {
            mismatch_count += 1;
        }
    }
    let mut samples = Vec::with_capacity(timed);
    let mut last = None;
    for _ in 0..timed {
        let t0 = Instant::now();
        let res = f();
        samples.push(t0.elapsed().as_nanos());
        if !verify(&res) {
            mismatch_count += 1;
        }
        last = Some(res);
    }
    let out = last.ok_or_else(|| "missing timed sample".to_string())?;
    Ok((out, compute_timing_stats(warmup, &samples), mismatch_count == 0))
}

fn target_strings(target: ExecutionTarget) -> (&'static str, bool, String) {
    match target {
        ExecutionTarget::CpuSim => ("CpuSim", false, "none".to_string()),
        ExecutionTarget::CudaHardware => ("CudaHardware", false, "none".to_string()),
        ExecutionTarget::CpuFallback(r) => ("CpuFallback", true, format!("{r:?}")),
    }
}

#[derive(Debug, Clone)]
pub struct ProfiledCudaSample {
    pub marshal_ns: u128,
    pub ffi_ns: u128,
    pub total_ns: u128,
    pub target: ExecutionTarget,
    pub phase_timings: Option<CudaPhaseTimings>,
}

#[derive(Debug, Clone)]
pub struct AggregatedCudaSamples {
    pub timing: TimingStats,
    pub marshal_median_ms: f64,
    pub dispatch_median_ms: f64,
    pub phase_medians: Option<CudaPhaseTimings>,
    pub rep_target: ExecutionTarget,
    pub fallback_triggered: bool,
    pub fallback_reason: String,
}

macro_rules! cuda_sample_from_prof {
    ($prof:expr) => {{
        let p = $prof;
        ProfiledCudaSample {
            marshal_ns: p.marshal_ns,
            ffi_ns: p.ffi_ns,
            total_ns: p.total_ns,
            target: p.stats.target,
            phase_timings: p.stats.phase_timings,
        }
    }};
}

fn execution_target_label(rep_target: ExecutionTarget, hw_name: Option<&str>) -> String {
    let (target_label, _, _) = target_strings(rep_target);
    match rep_target {
        ExecutionTarget::CudaHardware => hw_name.unwrap_or(target_label).to_string(),
        _ => target_label.to_string(),
    }
}

fn throughput_meps(n: usize, median_ms: f64) -> f64 {
    if median_ms > 0.0 {
        (n as f64) / (median_ms * 1_000.0)
    } else {
        0.0
    }
}

fn finite_nonneg_phases(pt: CudaPhaseTimings) -> bool {
    pt.h2d_ms.is_finite()
        && pt.kernel_ms.is_finite()
        && pt.d2h_ms.is_finite()
        && pt.h2d_ms >= 0.0
        && pt.kernel_ms >= 0.0
        && pt.d2h_ms >= 0.0
}

fn aggregate_profiled_cuda_samples(
    warmup: usize,
    mut samples: Vec<ProfiledCudaSample>,
) -> Result<AggregatedCudaSamples, String> {
    if samples.is_empty() {
        return Err("missing timed CUDA samples".to_string());
    }
    samples.sort_by_key(|s| s.total_ns);
    let total_ns_vec: Vec<u128> = samples.iter().map(|s| s.total_ns).collect();
    let timing = compute_timing_stats(warmup, &total_ns_vec);

    let all_hw = samples
        .iter()
        .all(|s| matches!(s.target, ExecutionTarget::CudaHardware));
    let first_fallback = samples
        .iter()
        .find(|s| matches!(s.target, ExecutionTarget::CpuFallback(_)))
        .map(|s| s.target);
    let all_have_phases = all_hw
        && samples
            .iter()
            .all(|s| matches!(s.phase_timings, Some(pt) if finite_nonneg_phases(pt)));

    let r = samples.len();
    let (marshal_median_ms, raw_dispatch_ms, phase_medians, chosen_target) = if r % 2 == 1 {
        let s = &samples[r / 2];
        let m_ms = (s.marshal_ns as f64) / 1e6;
        let d_ms = (s.ffi_ns as f64) / 1e6;
        let pm = if all_have_phases { s.phase_timings } else { None };
        (m_ms, d_ms, pm, s.target)
    } else {
        let a = &samples[r / 2 - 1];
        let b = &samples[r / 2];
        let m_ms = 0.5 * ((a.marshal_ns as f64) + (b.marshal_ns as f64)) / 1e6;
        let d_ms = 0.5 * ((a.ffi_ns as f64) + (b.ffi_ns as f64)) / 1e6;
        let pm = if all_have_phases {
            match (a.phase_timings, b.phase_timings) {
                (Some(pa), Some(pb)) => Some(CudaPhaseTimings {
                    h2d_ms: 0.5 * (pa.h2d_ms + pb.h2d_ms),
                    kernel_ms: 0.5 * (pa.kernel_ms + pb.kernel_ms),
                    d2h_ms: 0.5 * (pa.d2h_ms + pb.d2h_ms),
                }),
                _ => None,
            }
        } else {
            None
        };
        let tgt = if all_hw {
            ExecutionTarget::CudaHardware
        } else {
            b.target
        };
        (m_ms, d_ms, pm, tgt)
    };

    // Integer checkpoints guarantee marshal_ns + ffi_ns <= total_ns; clamp any 1-ULP float rounding.
    let dispatch_median_ms = raw_dispatch_ms.min((timing.median_ms - marshal_median_ms).max(0.0));
    let rep_target = first_fallback.unwrap_or(chosen_target);
    let (_, fallback_triggered, fallback_reason) = target_strings(rep_target);

    Ok(AggregatedCudaSamples {
        timing,
        marshal_median_ms,
        dispatch_median_ms,
        phase_medians,
        rep_target,
        fallback_triggered,
        fallback_reason,
    })
}

/// Executes a profiled CUDA backend `warmup + timed` times (once per iteration),
/// checking fallback rejection and parity on every warmup and timed iteration.
pub fn measure_cuda_profiled<R, F, V>(
    label: &str,
    reject_fallback: bool,
    warmup: usize,
    timed: usize,
    mut run_once: F,
    mut verify: V,
) -> Result<(AggregatedCudaSamples, bool), String>
where
    F: FnMut() -> Result<(R, ProfiledCudaSample), String>,
    V: FnMut(&R) -> bool,
{
    if timed == 0 {
        return Err(format!("{label} requires timed > 0"));
    }
    let mut mismatch_count = 0usize;
    let mut samples = Vec::with_capacity(timed);
    for iter in 0..(warmup + timed) {
        let is_warmup = iter < warmup;
        let (out, sample) = run_once()?;
        if reject_fallback && !matches!(sample.target, ExecutionTarget::CudaHardware) {
            let phase = if is_warmup { " during warmup" } else { "" };
            return Err(format!(
                "{label} unexpectedly ran on {:?}{phase}",
                sample.target
            ));
        }
        if !verify(&out) {
            mismatch_count += 1;
        }
        if !is_warmup {
            samples.push(sample);
        }
    }
    let agg = aggregate_profiled_cuda_samples(warmup, samples)?;
    Ok((agg, mismatch_count == 0))
}

#[allow(clippy::too_many_arguments)]
pub fn measure_cuda_partitioned_backend<B: GpuTemporalBackend + Clone>(
    name: &str,
    hw_name: Option<&str>,
    reject_fallback: bool,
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
    let disp = AdaptiveDispatcher::new(backend.clone(), 1);
    let label = format!("measure_cuda_partitioned_backend `{name}`");
    let (agg, parity_ok) = measure_cuda_profiled(
        &label,
        reject_fallback,
        warmup,
        timed,
        || {
            disp.eval_partitioned_profiled(ptrace, iv, false)
                .map(|(verdicts, prof)| (verdicts, cuda_sample_from_prof!(prof)))
                .map_err(|e| format!("dispatch part ({name}): {e:?}"))
        },
        |verdicts| verdicts.as_slice() == ref_part,
    )?;
    let execution_target = execution_target_label(agg.rep_target, hw_name);
    let meps = throughput_meps(part_n, agg.timing.median_ms);
    Ok(PartitionedCsrRow {
        n: part_n,
        k_partitions: k,
        skew: skew_label.to_string(),
        backend: name.to_string(),
        execution_target,
        timing: agg.timing,
        marshal_median_ms: agg.marshal_median_ms,
        dispatch_median_ms: agg.dispatch_median_ms,
        h2d_ms: agg.phase_medians.map(|pt| pt.h2d_ms),
        kernel_median_ms: agg.phase_medians.map(|pt| pt.kernel_ms),
        d2h_ms: agg.phase_medians.map(|pt| pt.d2h_ms),
        fallback_triggered: agg.fallback_triggered,
        fallback_reason: agg.fallback_reason,
        throughput_meps: meps,
        parity_ok,
    })
}

#[allow(clippy::too_many_arguments)]
pub fn measure_cuda_helly_backend<B: GpuTemporalBackend + Clone>(
    hw_name: Option<&str>,
    reject_fallback: bool,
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
    let disp = AdaptiveDispatcher::new(backend.clone(), 1);
    let (agg, parity_ok) = measure_cuda_profiled(
        "measure_cuda_helly_backend",
        reject_fallback,
        warmup,
        timed,
        || {
            disp.eval_helly_windows_profiled(seg_offsets, events, queries)
                .map(|(out, prof)| (out, cuda_sample_from_prof!(prof)))
                .map_err(|e| format!("dispatch helly: {e:?}"))
        },
        |verdicts| {
            verdicts.len() == exact_out.len()
                && verdicts
                    .iter()
                    .zip(exact_out.iter())
                    .all(|(&got, &(exp, _))| got == exp)
        },
    )?;
    let execution_target = execution_target_label(agg.rep_target, hw_name);
    Ok(HellyBatchRow {
        n: hn,
        k_partitions: hk,
        window_events: 16,
        closed_singleton_count: closed_cnt,
        closed_singleton_rate: (closed_cnt as f64) / (queries.len().max(1) as f64),
        exact_timing: exact_stats.clone(),
        cuda_sim_timing: agg.timing,
        marshal_median_ms: agg.marshal_median_ms,
        dispatch_median_ms: agg.dispatch_median_ms,
        kernel_median_ms: agg.phase_medians.map(|pt| pt.kernel_ms),
        execution_target,
        fallback_triggered: agg.fallback_triggered,
        parity_ok,
    })
}

#[allow(clippy::too_many_arguments)]
pub fn measure_cuda_single_bitwidth<B: GpuTemporalBackend + Clone>(
    eng_name: &str,
    backend: &B,
    bw_label: &str,
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    iv: &Interval,
    ref_since: &[bool],
    n: usize,
    warmup: usize,
    timed: usize,
) -> Result<BitWidthRow, String> {
    let disp = AdaptiveDispatcher::new(backend.clone(), 1);
    let label = format!("measure_cuda_single_bitwidth `{eng_name}`");
    let (agg, parity_ok) = measure_cuda_profiled(
        &label,
        false,
        warmup,
        timed,
        || {
            disp.eval_single_temporal_profiled(ts, theta, eta, iv, false)
                .map(|(verdicts, prof)| (verdicts, cuda_sample_from_prof!(prof)))
                .map_err(|e| format!("dispatcher err ({eng_name}): {e:?}"))
        },
        |verdicts| verdicts.as_slice() == ref_since,
    )?;
    Ok(BitWidthRow {
        n,
        threads: 1,
        bitwidth: bw_label.to_string(),
        engine: eng_name.to_string(),
        timing: agg.timing,
        marshal_median_ms: agg.marshal_median_ms,
        dispatch_median_ms: agg.dispatch_median_ms,
        kernel_median_ms: agg.phase_medians.map(|pt| pt.kernel_ms),
        fallback_triggered: agg.fallback_triggered,
        fallback_reason: agg.fallback_reason,
        parity_ok,
    })
}

fn build_rayon_pool(threads: usize) -> Result<rayon::ThreadPool, String> {
    rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .map_err(|e| format!("rayon pool {threads}: {e}"))
}

fn cuda_hw_label() -> String {
    match cuda_device_name() {
        Some(dev) => format!("CudaHardware({dev})"),
        None => "CudaHardware".to_string(),
    }
}

fn fmt_opt_ms(v: Option<f64>) -> String {
    v.map_or_else(|| "null".to_string(), |x| format!("{x:.6}"))
}

fn ref_since_trace(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    if ts.len() <= 1_000 {
        direct_since_ref(ts, theta, eta, iv)
    } else {
        parallel_since_with_mode(ts, theta, eta, iv, ScanMode::MergeRank)
    }
}

fn sweep_single_trace(
    seed: u64,
    is_full: bool,
    iv: &Interval,
    warmup: usize,
    timed: usize,
) -> Result<Vec<SingleTraceRow>, String> {
    let single_ns: &[usize] = if is_full {
        &[1_000, 10_000, 100_000, 1_000_000]
    } else {
        &[1_000, 10_000, 100_000]
    };
    let mut rows = Vec::new();
    for &n in single_ns {
        for skew in [SkewKind::Uniform, SkewKind::HeavyTies] {
            let (ts, theta, eta) = gen_temporal_trace(
                seed ^ (n as u64) ^ ((skew as u64 + 1) * 0x1000),
                n,
                skew,
                BitWidthKind::SmallI128,
            );
            let ref_since = ref_since_trace(&ts, &theta, &eta, iv);
            let ref_until = if n <= 1_000 {
                direct_until_ref(&ts, &theta, &eta, iv)
            } else {
                parallel_until_with_mode(&ts, &theta, &eta, iv, ScanMode::MergeRank)
            };
            let threads_for_n: &[usize] = if n >= 100_000 { &[1, 2, 4, 8, 16] } else { &[1, 4, 16] };
            for &threads in threads_for_n {
                let pool = build_rayon_pool(threads)?;
                for (op, expected) in [("since", &ref_since), ("until", &ref_until)] {
                    for (mode_name, mode) in [
                        ("MergeRank", ScanMode::MergeRank),
                        ("BinarySearch", ScanMode::BinarySearch),
                    ] {
                        let (_out, stats, parity_ok) = pool.install(|| {
                            measure_fn_verified(
                                warmup,
                                timed,
                                || {
                                    if op == "since" {
                                        parallel_since_with_mode(&ts, &theta, &eta, iv, mode)
                                    } else {
                                        parallel_until_with_mode(&ts, &theta, &eta, iv, mode)
                                    }
                                },
                                |out| out.as_slice() == expected.as_slice(),
                            )
                        })?;
                        rows.push(SingleTraceRow {
                            n,
                            threads,
                            op: op.to_string(),
                            mode: mode_name.to_string(),
                            skew: skew.label().to_string(),
                            bitwidth: BitWidthKind::SmallI128.label().to_string(),
                            throughput_meps: throughput_meps(n, stats.median_ms),
                            timing: stats,
                            parity_ok,
                        });
                    }
                }
            }
        }
    }
    Ok(rows)
}

fn sweep_bitwidth(
    seed: u64,
    is_full: bool,
    iv: &Interval,
    warmup: usize,
    timed: usize,
) -> Result<Vec<BitWidthRow>, String> {
    let bw_ns: &[usize] = if is_full {
        &[1_000, 10_000, 50_000]
    } else {
        &[1_000, 10_000]
    };
    let mut rows = Vec::new();
    for &n in bw_ns {
        for bw in [
            BitWidthKind::SmallI128,
            BitWidthKind::MixedPrimesLcmOverflow,
            BitWidthKind::BigRationalExact,
        ] {
            let (ts, theta, eta) = gen_temporal_trace(
                seed ^ (n as u64) ^ ((bw as u64 + 1) * 0x9999),
                n,
                SkewKind::Uniform,
                bw,
            );
            let ref_since = ref_since_trace(&ts, &theta, &eta, iv);
            for &threads in &[1usize, 16usize] {
                let pool = build_rayon_pool(threads)?;
                for (eng_name, mode) in [
                    ("cpu_merge_rank", ScanMode::MergeRank),
                    ("cpu_binary_search", ScanMode::BinarySearch),
                ] {
                    let (_out, stats, parity_ok) = pool.install(|| {
                        measure_fn_verified(
                            warmup,
                            timed,
                            || parallel_since_with_mode(&ts, &theta, &eta, iv, mode),
                            |out| out.as_slice() == ref_since.as_slice(),
                        )
                    })?;
                    rows.push(BitWidthRow {
                        n,
                        threads,
                        bitwidth: bw.label().to_string(),
                        engine: eng_name.to_string(),
                        timing: stats,
                        marshal_median_ms: 0.0,
                        dispatch_median_ms: 0.0,
                        kernel_median_ms: None,
                        fallback_triggered: false,
                        fallback_reason: "n/a".to_string(),
                        parity_ok,
                    });
                }
            }
            for (eng_name, gmode) in [
                ("cuda_sim_bsearch", GpuBoundsMode::BinarySearch),
                ("cuda_sim_merge", GpuBoundsMode::MergePath),
            ] {
                let backend = CpuSimBackend::new(256, gmode);
                rows.push(measure_cuda_single_bitwidth(
                    eng_name,
                    &backend,
                    bw.label(),
                    &ts,
                    &theta,
                    &eta,
                    iv,
                    &ref_since,
                    n,
                    warmup,
                    timed,
                )?);
            }
        }
    }
    Ok(rows)
}

#[allow(clippy::too_many_arguments)]
fn push_partitioned_cuda_modes<B: GpuTemporalBackend + Clone>(
    rows: &mut Vec<PartitionedCsrRow>,
    modes: [(&str, GpuBoundsMode); 2],
    hw_name: Option<&str>,
    reject_fallback: bool,
    make_backend: impl Fn(GpuBoundsMode) -> B,
    ptrace: &PartitionedTrace,
    iv: &Interval,
    ref_part: &[bool],
    part_n: usize,
    k: usize,
    skew_label: &str,
    warmup: usize,
    timed: usize,
) -> Result<(), String> {
    for (name, gmode) in modes {
        let backend = make_backend(gmode);
        rows.push(measure_cuda_partitioned_backend(
            name,
            hw_name,
            reject_fallback,
            &backend,
            ptrace,
            iv,
            ref_part,
            part_n,
            k,
            skew_label,
            warmup,
            timed,
        )?);
    }
    Ok(())
}

fn sweep_partitioned_csr(
    seed: u64,
    is_full: bool,
    iv: &Interval,
    warmup: usize,
    timed: usize,
) -> Result<Vec<PartitionedCsrRow>, String> {
    let part_n = if is_full { 1_000_000 } else { 50_000 };
    let k_list: &[usize] = if is_full {
        &[1, 16, 256, 4096]
    } else {
        &[1, 16, 256, 1024]
    };
    let mut rows = Vec::new();
    let pool16 = build_rayon_pool(16)?;
    let hw_label = cuda_hardware_available().then(cuda_hw_label);

    for &k in k_list {
        for skew in [SkewKind::Uniform, SkewKind::HeavyTies] {
            let ptrace = gen_partitioned_trace(
                seed ^ (k as u64 * 0x777) ^ ((skew as u64 + 1) * 0x222),
                part_n,
                k,
                skew,
            );
            let ref_part = if part_n <= 1_000 {
                direct_partitioned_ref(&ptrace.keys, &ptrace.ts, &ptrace.theta, &ptrace.eta, iv, false)
            } else {
                pool16.install(|| {
                    parallel_partitioned_temporal(&ptrace, iv, false, ScanMode::MergeRank)
                })
            };

            for (name, mode) in [
                ("cpu_rayon16_merge", ScanMode::MergeRank),
                ("cpu_rayon16_bsearch", ScanMode::BinarySearch),
            ] {
                let (_out, stats, parity_ok) = pool16.install(|| {
                    measure_fn_verified(
                        warmup,
                        timed,
                        || parallel_partitioned_temporal(&ptrace, iv, false, mode),
                        |out| out.as_slice() == ref_part.as_slice(),
                    )
                })?;
                rows.push(PartitionedCsrRow {
                    n: part_n,
                    k_partitions: k,
                    skew: skew.label().to_string(),
                    backend: name.to_string(),
                    execution_target: "CPU-Rayon-16T".to_string(),
                    throughput_meps: throughput_meps(part_n, stats.median_ms),
                    timing: stats,
                    marshal_median_ms: 0.0,
                    dispatch_median_ms: 0.0,
                    h2d_ms: None,
                    kernel_median_ms: None,
                    d2h_ms: None,
                    fallback_triggered: false,
                    fallback_reason: "none".to_string(),
                    parity_ok,
                });
            }

            push_partitioned_cuda_modes(
                &mut rows,
                [
                    ("cuda_sim_bsearch", GpuBoundsMode::BinarySearch),
                    ("cuda_sim_merge", GpuBoundsMode::MergePath),
                ],
                None,
                false,
                |gm| CpuSimBackend::new(256, gm),
                &ptrace,
                iv,
                &ref_part,
                part_n,
                k,
                skew.label(),
                warmup,
                timed,
            )?;

            if let Some(ref hw_lbl) = hw_label {
                push_partitioned_cuda_modes(
                    &mut rows,
                    [
                        ("cuda_hw_bsearch", GpuBoundsMode::BinarySearch),
                        ("cuda_hw_merge", GpuBoundsMode::MergePath),
                    ],
                    Some(hw_lbl),
                    true,
                    CudaHardwareBackend::new,
                    &ptrace,
                    iv,
                    &ref_part,
                    part_n,
                    k,
                    skew.label(),
                    warmup,
                    timed,
                )?;
            }
        }
    }
    Ok(rows)
}

fn sweep_helly_batch(
    seed: u64,
    is_full: bool,
    warmup: usize,
    timed: usize,
) -> Result<Vec<HellyBatchRow>, String> {
    let helly_ns: &[usize] = if is_full { &[1_000, 10_000, 100_000] } else { &[1_000, 10_000] };
    let mut rows = Vec::new();
    let hw_label = cuda_hardware_available().then(cuda_hw_label);

    for &hn in helly_ns {
        for &hk in &[1usize, 16, 256] {
            let (seg_offsets, events, queries) =
                gen_helly_batch(seed ^ (hn as u64) ^ (hk as u64 * 0x555), hn, hk, 16);
            let mut exact_baseline: Option<Vec<(bool, bool)>> = None;
            let (exact_out, exact_stats, exact_ok) = measure_fn_verified(
                warmup,
                timed,
                || eval_helly_queries_exact(&seg_offsets, &events, &queries).unwrap(),
                |out| match &exact_baseline {
                    Some(exp) => out == exp,
                    None => {
                        exact_baseline = Some(out.clone());
                        true
                    }
                },
            )?;
            let closed_cnt = exact_out.iter().filter(|&&(_, sc)| sc).count();
            let sim_backend = CpuSimBackend::new(256, GpuBoundsMode::BinarySearch);
            let mut sim_row = measure_cuda_helly_backend(
                None,
                false,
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
            )?;
            sim_row.parity_ok &= exact_ok;
            rows.push(sim_row);

            if let Some(ref hw_lbl) = hw_label {
                let hw_backend = CudaHardwareBackend::new(GpuBoundsMode::BinarySearch);
                let mut hw_row = measure_cuda_helly_backend(
                    Some(hw_lbl),
                    true,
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
                )?;
                hw_row.parity_ok &= exact_ok;
                rows.push(hw_row);
            }
        }
    }
    Ok(rows)
}

pub fn run_claim3(
    out_dir: &Path,
    provenance: &Provenance,
    profile: &str,
    seed: u64,
) -> Result<Claim3Report, String> {
    crate::provenance::validate_profile(profile)?;
    let warmup = 3usize;
    let timed = 10usize;
    let is_full = profile == "full";
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(10));

    let single_rows = sweep_single_trace(seed, is_full, &iv, warmup, timed)?;
    let bitwidth_rows = sweep_bitwidth(seed, is_full, &iv, warmup, timed)?;
    let part_rows = sweep_partitioned_csr(seed, is_full, &iv, warmup, timed)?;
    let helly_rows = sweep_helly_batch(seed, is_full, warmup, timed)?;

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
            "dispatch_median_ms",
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
                    format!("{:.6}", r.dispatch_median_ms),
                    fmt_opt_ms(r.kernel_median_ms),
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
            "dispatch_median_ms",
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
                    format!("{:.6}", r.dispatch_median_ms),
                    fmt_opt_ms(r.h2d_ms),
                    fmt_opt_ms(r.kernel_median_ms),
                    fmt_opt_ms(r.d2h_ms),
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
            "dispatch_median_ms",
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
                    format!("{:.6}", r.dispatch_median_ms),
                    fmt_opt_ms(r.kernel_median_ms),
                    r.execution_target.clone(),
                    r.fallback_triggered.to_string(),
                    r.parity_ok.to_string(),
                ]
            })
            .collect::<Vec<_>>(),
    )?;

    if !report.all_parity_ok {
        return Err(
            "claim3 parity gate failed: one or more rows recorded parity_ok=false".to_string(),
        );
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crv_cuda::{
        CsrTraceBatch, CudaFallbackReason, CudaPhaseTimings, IntervalGpu, MarshaledHellyBatch,
        eval_helly_queries_exact,
    };

    #[derive(Clone)]
    struct MockHwBackend {
        timings: Option<CudaPhaseTimings>,
        sim: CpuSimBackend,
    }

    impl GpuTemporalBackend for MockHwBackend {
        fn backend_name(&self) -> &'static str {
            "mock-cuda-hw"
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
            let v = self.sim.launch_segmented_since(batch, interval)?;
            Ok((v, self.timings))
        }

        fn launch_helly_queries_timed(
            &self,
            batch: &MarshaledHellyBatch,
        ) -> Result<(Vec<(bool, bool)>, Option<CudaPhaseTimings>), CudaFallbackReason> {
            let v = self.sim.launch_helly_queries(batch)?;
            Ok((v, self.timings))
        }
    }

    #[test]
    fn claim3_kernel_median_ms_strictly_tracks_cuda_phase_timings_and_cpu_sim_is_null() {
        let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
        let ptrace = gen_partitioned_trace(99, 64, 4, SkewKind::Uniform);
        let ref_part = parallel_partitioned_temporal(&ptrace, &iv, false, ScanMode::MergeRank);
        let sim = CpuSimBackend::new(256, GpuBoundsMode::BinarySearch);

        let sim_row = measure_cuda_partitioned_backend(
            "cuda_sim_bsearch",
            None,
            false,
            &sim,
            &ptrace,
            &iv,
            &ref_part,
            64,
            4,
            "uniform",
            1,
            2,
        )
        .expect("sim partitioned row");
        assert!(sim_row.parity_ok);
        assert_eq!(sim_row.execution_target, "CpuSim");
        assert!(sim_row.dispatch_median_ms >= 0.0 && sim_row.dispatch_median_ms.is_finite());
        assert_eq!(sim_row.kernel_median_ms, None);
        assert_eq!(sim_row.h2d_ms, None);
        assert_eq!(sim_row.d2h_ms, None);
        let sim_json = serde_json::to_value(&sim_row).expect("serialize sim_row");
        assert!(sim_json["kernel_median_ms"].is_null());
        assert!(sim_json["dispatch_median_ms"].as_f64().is_some());

        let hw_with_timings = MockHwBackend {
            timings: Some(CudaPhaseTimings {
                h2d_ms: 0.25,
                kernel_ms: 0.75,
                d2h_ms: 0.125,
            }),
            sim: sim.clone(),
        };
        let hw_row = measure_cuda_partitioned_backend(
            "cuda_hw_bsearch",
            Some("CudaHardware(MockGPU)"),
            true,
            &hw_with_timings,
            &ptrace,
            &iv,
            &ref_part,
            64,
            4,
            "uniform",
            1,
            2,
        )
        .expect("hw partitioned row");
        assert_eq!(hw_row.execution_target, "CudaHardware(MockGPU)");
        assert_eq!(hw_row.h2d_ms, Some(0.25));
        assert_eq!(hw_row.kernel_median_ms, Some(0.75));
        assert_eq!(hw_row.d2h_ms, Some(0.125));

        let hw_no_timings = MockHwBackend {
            timings: None,
            sim: sim.clone(),
        };
        let hw_none_row = measure_cuda_partitioned_backend(
            "cuda_hw_bsearch",
            Some("CudaHardware(MockGPU)"),
            true,
            &hw_no_timings,
            &ptrace,
            &iv,
            &ref_part,
            64,
            4,
            "uniform",
            1,
            2,
        )
        .expect("hw no timings row");
        assert_eq!(hw_none_row.h2d_ms, None);
        assert_eq!(hw_none_row.kernel_median_ms, None);
        assert_eq!(hw_none_row.d2h_ms, None);
        assert!(hw_none_row.dispatch_median_ms >= 0.0);

        let (seg_offsets, events, queries) = gen_helly_batch(17, 64, 4, 8);
        let exact_out = eval_helly_queries_exact(&seg_offsets, &events, &queries).unwrap();
        let closed_cnt = exact_out.iter().filter(|&&(_, sc)| sc).count();
        let exact_stats = compute_timing_stats(1, &[1_000]);

        let sim_helly = measure_cuda_helly_backend(
            None,
            false,
            &sim,
            &seg_offsets,
            &events,
            &queries,
            &exact_out,
            &exact_stats,
            closed_cnt,
            64,
            4,
            1,
            2,
        )
        .expect("sim helly row");
        assert_eq!(sim_helly.kernel_median_ms, None);
        assert!(sim_helly.dispatch_median_ms >= 0.0 && sim_helly.dispatch_median_ms.is_finite());

        let hw_helly = measure_cuda_helly_backend(
            Some("CudaHardware(MockGPU)"),
            true,
            &hw_with_timings,
            &seg_offsets,
            &events,
            &queries,
            &exact_out,
            &exact_stats,
            closed_cnt,
            64,
            4,
            1,
            2,
        )
        .expect("hw helly row");
        assert_eq!(hw_helly.kernel_median_ms, Some(0.75));
        assert!(hw_helly.dispatch_median_ms >= 0.0);
    }

    #[test]
    fn claim3_phase_timings_median_over_1_2_99_returns_2_0_and_any_none_returns_none() {
        use std::cell::RefCell;
        use std::collections::VecDeque;
        use std::rc::Rc;

        #[derive(Clone)]
        struct SeqMockHwBackend {
            seq: Rc<RefCell<VecDeque<(Option<CudaPhaseTimings>, u64)>>>,
            sim: CpuSimBackend,
        }

        impl SeqMockHwBackend {
            fn next_pt(&self) -> Option<CudaPhaseTimings> {
                let (pt, delay_us) = self.seq.borrow_mut().pop_front().unwrap_or((None, 0));
                if delay_us > 0 {
                    std::thread::sleep(std::time::Duration::from_micros(delay_us));
                }
                pt
            }
        }

        impl GpuTemporalBackend for SeqMockHwBackend {
            fn backend_name(&self) -> &'static str {
                "seq-mock-cuda-hw"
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
                let pt = self.next_pt();
                let v = self.sim.launch_segmented_since(batch, interval)?;
                Ok((v, pt))
            }

            fn launch_helly_queries_timed(
                &self,
                batch: &MarshaledHellyBatch,
            ) -> Result<(Vec<(bool, bool)>, Option<CudaPhaseTimings>), CudaFallbackReason> {
                let pt = self.next_pt();
                let v = self.sim.launch_helly_queries(batch)?;
                Ok((v, pt))
            }
        }

        let sim = CpuSimBackend::new(256, GpuBoundsMode::BinarySearch);
        let mk = |k: f64| {
            Some(CudaPhaseTimings {
                h2d_ms: k * 10.0,
                kernel_ms: k,
                d2h_ms: k * 0.5,
            })
        };

        let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
        let ptrace = gen_partitioned_trace(77, 64, 4, SkewKind::Uniform);
        let ref_part = parallel_partitioned_temporal(&ptrace, &iv, false, ScanMode::MergeRank);

        // Warmup (1 call) + 3 timed calls -> median by total_ns must select 2.0, not 99.0!
        let seq_part = SeqMockHwBackend {
            seq: Rc::new(RefCell::new(VecDeque::from(vec![
                (mk(500.0), 0),    // warmup
                (mk(99.0), 8_000), // slowest
                (mk(1.0), 0),      // fastest
                (mk(2.0), 3_000),  // median by total_ns
            ]))),
            sim: sim.clone(),
        };
        let part_row = measure_cuda_partitioned_backend(
            "cuda_hw_seq",
            Some("CudaHardware(Seq)"),
            true,
            &seq_part,
            &ptrace,
            &iv,
            &ref_part,
            64,
            4,
            "uniform",
            1,
            3,
        )
        .expect("seq part row");
        assert!(seq_part.seq.borrow().is_empty(), "expected 1+3 single calls");
        assert_eq!(part_row.kernel_median_ms, Some(2.0));
        assert_eq!(part_row.h2d_ms, Some(20.0));
        assert_eq!(part_row.d2h_ms, Some(1.0));
        assert!(part_row.marshal_median_ms + part_row.dispatch_median_ms <= part_row.timing.median_ms);

        // Even timed count (timed=2): arithmetic mean of middle two samples
        let seq_part_even = SeqMockHwBackend {
            seq: Rc::new(RefCell::new(VecDeque::from(vec![
                (mk(500.0), 0),
                (mk(1.0), 0),
                (mk(3.0), 3_000),
            ]))),
            sim: sim.clone(),
        };
        let even_row = measure_cuda_partitioned_backend(
            "cuda_hw_even",
            Some("CudaHardware(Seq)"),
            true,
            &seq_part_even,
            &ptrace,
            &iv,
            &ref_part,
            64,
            4,
            "uniform",
            1,
            2,
        )
        .expect("even part row");
        assert_eq!(even_row.kernel_median_ms, Some(2.0));
        assert_eq!(even_row.h2d_ms, Some(20.0));
        assert_eq!(even_row.d2h_ms, Some(1.0));
        assert!(even_row.marshal_median_ms + even_row.dispatch_median_ms <= even_row.timing.median_ms);

        // Any missing sample during timed iterations yields None
        let seq_part_gap = SeqMockHwBackend {
            seq: Rc::new(RefCell::new(VecDeque::from(vec![
                (mk(500.0), 0), // warmup
                (mk(1.0), 0),
                (None, 3_000),
                (mk(2.0), 8_000),
            ]))),
            sim: sim.clone(),
        };
        let gap_row = measure_cuda_partitioned_backend(
            "cuda_hw_seq_gap",
            Some("CudaHardware(Seq)"),
            true,
            &seq_part_gap,
            &ptrace,
            &iv,
            &ref_part,
            64,
            4,
            "uniform",
            1,
            3,
        )
        .expect("seq gap part row");
        assert_eq!(gap_row.kernel_median_ms, None);
        assert_eq!(gap_row.h2d_ms, None);
        assert_eq!(gap_row.d2h_ms, None);

        // Same for measure_cuda_helly_backend
        let (seg_offsets, events, queries) = gen_helly_batch(19, 64, 4, 8);
        let exact_out = eval_helly_queries_exact(&seg_offsets, &events, &queries).unwrap();
        let closed_cnt = exact_out.iter().filter(|&&(_, sc)| sc).count();
        let exact_stats = compute_timing_stats(1, &[1_000]);
        let seq_helly = SeqMockHwBackend {
            seq: Rc::new(RefCell::new(VecDeque::from(vec![
                (mk(500.0), 0),
                (mk(2.0), 3_000),
                (mk(99.0), 8_000),
                (mk(1.0), 0),
            ]))),
            sim: sim.clone(),
        };
        let helly_row = measure_cuda_helly_backend(
            Some("CudaHardware(Seq)"),
            true,
            &seq_helly,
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
        .expect("seq helly row");
        assert!(seq_helly.seq.borrow().is_empty(), "expected 1+3 single calls");
        assert_eq!(helly_row.kernel_median_ms, Some(2.0));
        assert!(
            helly_row.marshal_median_ms + helly_row.dispatch_median_ms
                <= helly_row.cuda_sim_timing.median_ms
        );

        // Same for measure_cuda_single_bitwidth
        let (ts, theta, eta) =
            gen_temporal_trace(31, 64, SkewKind::Uniform, BitWidthKind::SmallI128);
        let ref_single =
            parallel_since_with_mode(&ts, &theta, &eta, &iv, ScanMode::MergeRank);
        let seq_bw = SeqMockHwBackend {
            seq: Rc::new(RefCell::new(VecDeque::from(vec![
                (mk(500.0), 0),
                (mk(1.0), 0),
                (mk(99.0), 8_000),
                (mk(2.0), 3_000),
            ]))),
            sim,
        };
        let bw_row = measure_cuda_single_bitwidth(
            "cuda_hw_bw_seq",
            &seq_bw,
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
        .expect("seq bitwidth row");
        assert!(seq_bw.seq.borrow().is_empty(), "expected 1+3 single calls");
        assert_eq!(bw_row.kernel_median_ms, Some(2.0));
        assert!(bw_row.marshal_median_ms + bw_row.dispatch_median_ms <= bw_row.timing.median_ms);
    }
}
