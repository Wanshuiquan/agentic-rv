use std::collections::BTreeMap;
use std::path::Path;
use std::time::Instant;

use crv_bench::generators::{SkewKind, SplitMix64, try_gen_partitioned_trace};
use crv_bench::provenance::{
    collect_csv_provenance_comment, compute_timing_stats, discover_workspace_root,
    read_host_cpu_model, try_alloc_vec, write_csv_with_comment,
};
use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{ExactRat, Interval, RightBound};
use crv_cuda::{
    AdaptiveDispatcher, CpuSimBackend, CudaPhaseTimings, ExecutionTarget, GpuBoundsMode,
    GpuTemporalBackend, HellyEventInput, HellyWindowQuery, eval_helly_queries_exact,
};
use crv_cuda_ffi::{CudaHardwareBackend, cuda_device_name, cuda_hardware_available};
use crv_parallel::{
    HellyContribution, HellyDeque, PartitionedTrace, ScanMode, SinceQueue,
    parallel_partitioned_temporal,
};
use num_bigint::BigInt;
use num_rational::BigRational;
use rayon::prelude::*;

fn usize_to_exact_rat(v: usize) -> ExactRat {
    match i128::try_from(v) {
        Ok(x) => ExactRat::from_i128(x),
        Err(_) => ExactRat::from_big_rational(BigRational::from_integer(BigInt::from(v))),
    }
}

fn read_cpu_model() -> String {
    read_host_cpu_model()
}

fn measure_all_runs_ms<F>(
    warmup: usize,
    timed: usize,
    mut f: F,
) -> Result<(Vec<Vec<bool>>, f64), String>
where
    F: FnMut() -> Result<Vec<bool>, String>,
{
    if timed == 0 {
        return Err("measure_all_runs_ms requires timed > 0".to_string());
    }
    let mut runs = Vec::with_capacity(warmup + timed);
    for _ in 0..warmup {
        runs.push(f()?);
    }
    let mut samples = Vec::with_capacity(timed);
    for _ in 0..timed {
        let t0 = Instant::now();
        let res = f()?;
        samples.push(t0.elapsed().as_nanos());
        runs.push(res);
    }
    let stats = compute_timing_stats(warmup, &samples);
    Ok((runs, stats.median_ms))
}

fn count_runs_mismatches(runs: &[Vec<bool>], reference: &[bool]) -> Result<usize, String> {
    let mut mismatches = 0usize;
    for (run_idx, run) in runs.iter().enumerate() {
        if run.len() != reference.len() {
            return Err(format!(
                "verdict vector length mismatch on run {run_idx}: got {}, expected {}",
                run.len(),
                reference.len()
            ));
        }
        for (a, b) in run.iter().zip(reference.iter()) {
            if a != b {
                mismatches += 1;
            }
        }
    }
    Ok(mismatches)
}

// ============================================================================
// 1. Suite II Composite Formulas (Q-FX + Q-CALIB) GPU vs CPU-1T vs CPU-Rayon
// ============================================================================

#[derive(Debug, Clone, Copy)]
pub enum Suite2GpuMode {
    CpuSim,
    CudaHw,
}

pub struct Suite2GpuConfig {
    pub mode: Suite2GpuMode,
    pub threads: usize,
    pub configs: Vec<(usize, usize, usize)>,
}

impl Default for Suite2GpuConfig {
    fn default() -> Self {
        Self {
            mode: Suite2GpuMode::CpuSim,
            threads: 16,
            configs: vec![
                (10_000, 16, 16),
                (10_000, 256, 16),
                (100_000, 256, 32),
                (100_000, 1_000, 32),
                (500_000, 1_000, 64),
                (1_000_000, 4_096, 64),
                (1_000_000, 10_000, 64),
            ],
        }
    }
}

fn try_gen_suite2_helly_batch_data(
    workload: &str,
    seed: u64,
    n: usize,
    k: usize,
    w: usize,
) -> Result<(Vec<usize>, Vec<HellyEventInput>, Vec<HellyWindowQuery>), String> {
    if n == 0 || k == 0 || w == 0 {
        return Err(format!(
            "try_gen_suite2_helly_batch_data requires n, k, w > 0 (got n={n}, k={k}, w={w})"
        ));
    }
    let mut rng = SplitMix64(seed);
    let offsets_len = k
        .checked_add(1)
        .ok_or_else(|| format!("try_gen_suite2_helly_batch_data: k={k} + 1 overflows usize"))?;
    let mut seg_offsets = try_alloc_vec::<usize>(offsets_len, "suite2_gpu.seg_offsets")?;
    seg_offsets.push(0usize);
    let base_len = n / k;
    let rem = n % k;
    let mut acc = 0usize;
    for s in 0..k {
        acc += base_len + usize::from(s < rem);
        seg_offsets.push(acc);
    }

    let mut events = try_alloc_vec::<HellyEventInput>(n, "suite2_gpu.events")?;
    let mut queries = try_alloc_vec::<HellyWindowQuery>(n, "suite2_gpu.queries")?;

    for s in 0..k {
        let start = seg_offsets[s];
        let end = seg_offsets[s + 1];
        let seg_len = end - start;
        for local_i in 0..seg_len {
            let ev = if workload == "Q-FX" {
                // FX slippage [q - tau, q + tau] + stale-rate point exclusion r != r_stale
                // Includes genuine closed-singleton exclusion traps periodically.
                if local_i % 37 == 19 {
                    let pt = ExactRat::new(400, 4);
                    HellyEventInput {
                        guard_ok: true,
                        lowers: vec![LowerBound::Finite {
                            val: pt.clone(),
                            strict: false,
                        }],
                        uppers: vec![UpperBound::Finite {
                            val: pt.clone(),
                            strict: false,
                        }],
                        excluded: vec![pt],
                    }
                } else {
                    let q = 400 + rng.gen_range_i64(-1, 1);
                    let tau = 2i64;
                    let stale = if local_i % 13 == 7 {
                        ExactRat::new(q as i128, 4)
                    } else {
                        ExactRat::new(999, 4)
                    };
                    HellyEventInput {
                        guard_ok: true,
                        lowers: vec![LowerBound::Finite {
                            val: ExactRat::new((q - tau) as i128, 4),
                            strict: false,
                        }],
                        uppers: vec![UpperBound::Finite {
                            val: ExactRat::new((q + tau) as i128, 4),
                            strict: false,
                        }],
                        excluded: vec![stale],
                    }
                }
            } else {
                // Q-CALIB: delta in [-1, 1] intersected with [m - b - tau, m - b + tau]
                let diff_num = rng.gen_range_i64(-2, 2);
                let tau_num = 2i64; // 1/2 = 2/4
                let lo_num = (diff_num - tau_num).max(-4);
                let hi_num = (diff_num + tau_num).min(4);
                HellyEventInput {
                    guard_ok: true,
                    lowers: vec![LowerBound::Finite {
                        val: ExactRat::new(lo_num as i128, 4),
                        strict: false,
                    }],
                    uppers: vec![UpperBound::Finite {
                        val: ExactRat::new(hi_num as i128, 4),
                        strict: false,
                    }],
                    excluded: vec![],
                }
            };
            events.push(ev);
            queries.push(HellyWindowQuery {
                seg_id: s,
                lo_idx: start + (local_i + 1).saturating_sub(w),
                stop_idx: start + local_i + 1,
                query_guard_ok: true,
            });
        }
    }

    Ok((seg_offsets, events, queries))
}

fn eval_helly_deque_segment(
    events: &[HellyEventInput],
    start: usize,
    end: usize,
    w: usize,
) -> Result<Vec<bool>, String> {
    if w == 0 {
        return Err("eval_helly_deque_segment: window w must be > 0".to_string());
    }
    let span = usize_to_exact_rat(w - 1);
    let mut dq = HellyDeque::new(span);
    let mut out = try_alloc_vec::<bool>(end.saturating_sub(start), "eval_helly_deque_segment.out")?;
    for (local_i, ev) in events[start..end].iter().enumerate() {
        let sat = dq.step(&HellyContribution {
            ts: usize_to_exact_rat(local_i),
            guard_ok: ev.guard_ok,
            opt_lower: ev.lowers.first().cloned(),
            opt_upper: ev.uppers.first().cloned(),
            opt_excl: ev.excluded.first().cloned(),
        });
        out.push(sat);
    }
    Ok(out)
}

struct HellyPhaseMedians {
    h2d_ms: f64,
    kernel_ms: f64,
    d2h_ms: f64,
    stream_warm_ms: f64,
}

struct GpuHellySample {
    marshal_ns: u128,
    ffi_ns: u128,
    total_ns: u128,
    target: ExecutionTarget,
    phase_timings: Option<CudaPhaseTimings>,
}

struct GpuHellyRun {
    verdict_runs: Vec<Vec<bool>>,
    marshal_ms: f64,
    ffi_e2e_ms: Option<f64>,
    total_e2e_ms: f64,
    phase_medians: Option<HellyPhaseMedians>,
    target: ExecutionTarget,
}

fn run_gpu_helly<B: GpuTemporalBackend + Clone>(
    backend: &B,
    reject_fallback: bool,
    seg_offsets: &[usize],
    events: &[HellyEventInput],
    queries: &[HellyWindowQuery],
    warmup: usize,
    timed: usize,
) -> Result<GpuHellyRun, String> {
    if timed == 0 {
        return Err("run_gpu_helly requires timed > 0".to_string());
    }
    let disp = AdaptiveDispatcher::new(backend.clone(), 1);
    let mut verdict_runs = Vec::with_capacity(warmup + timed);

    for _ in 0..warmup {
        let (w_verdicts, w_prof) = disp.eval_helly_windows_profiled(seg_offsets, events, queries)?;
        if reject_fallback && !matches!(w_prof.stats.target, ExecutionTarget::CudaHardware) {
            return Err(format!(
                "cuda-hw mode requested for suite2-gpu warmup, but dispatcher ran on {:?}",
                w_prof.stats.target
            ));
        }
        verdict_runs.push(w_verdicts);
    }

    let mut samples = Vec::with_capacity(timed);
    for _ in 0..timed {
        let (verdicts, prof) = disp.eval_helly_windows_profiled(seg_offsets, events, queries)?;
        if reject_fallback && !matches!(prof.stats.target, ExecutionTarget::CudaHardware) {
            return Err(format!(
                "cuda-hw mode requested for suite2-gpu, but dispatcher fell back to {:?}",
                prof.stats.target
            ));
        }
        verdict_runs.push(verdicts);
        samples.push(GpuHellySample {
            marshal_ns: prof.marshal_ns,
            ffi_ns: prof.ffi_ns,
            total_ns: prof.total_ns,
            target: prof.stats.target,
            phase_timings: prof.stats.phase_timings,
        });
    }

    samples.sort_by_key(|s| s.total_ns);
    let all_hw_ok = samples
        .iter()
        .all(|s| matches!(s.target, ExecutionTarget::CudaHardware));
    let all_have_phases = all_hw_ok && samples.iter().all(|s| s.phase_timings.is_some());

    let r = samples.len();
    let (marshal_ms, raw_ffi_ms, total_e2e_ms, rep_target, phase_medians) = if r % 2 == 1 {
        let s = &samples[r / 2];
        let pm = if all_have_phases {
            match s.phase_timings {
                Some(pt)
                    if pt.h2d_ms.is_finite()
                        && pt.kernel_ms.is_finite()
                        && pt.d2h_ms.is_finite() =>
                {
                    Some(HellyPhaseMedians {
                        h2d_ms: pt.h2d_ms,
                        kernel_ms: pt.kernel_ms,
                        d2h_ms: pt.d2h_ms,
                        stream_warm_ms: pt.h2d_ms + pt.kernel_ms + pt.d2h_ms,
                    })
                }
                _ => None,
            }
        } else {
            None
        };
        (
            (s.marshal_ns as f64) / 1e6,
            (s.ffi_ns as f64) / 1e6,
            (s.total_ns as f64) / 1e6,
            s.target,
            pm,
        )
    } else {
        let a = &samples[r / 2 - 1];
        let b = &samples[r / 2];
        let pm = if all_have_phases {
            match (a.phase_timings, b.phase_timings) {
                (Some(pa), Some(pb))
                    if pa.h2d_ms.is_finite()
                        && pa.kernel_ms.is_finite()
                        && pa.d2h_ms.is_finite()
                        && pb.h2d_ms.is_finite()
                        && pb.kernel_ms.is_finite()
                        && pb.d2h_ms.is_finite() =>
                {
                    let h2d_ms = 0.5 * (pa.h2d_ms + pb.h2d_ms);
                    let kernel_ms = 0.5 * (pa.kernel_ms + pb.kernel_ms);
                    let d2h_ms = 0.5 * (pa.d2h_ms + pb.d2h_ms);
                    Some(HellyPhaseMedians {
                        h2d_ms,
                        kernel_ms,
                        d2h_ms,
                        stream_warm_ms: h2d_ms + kernel_ms + d2h_ms,
                    })
                }
                _ => None,
            }
        } else {
            None
        };
        (
            0.5 * ((a.marshal_ns as f64) + (b.marshal_ns as f64)) / 1e6,
            0.5 * ((a.ffi_ns as f64) + (b.ffi_ns as f64)) / 1e6,
            0.5 * ((a.total_ns as f64) + (b.total_ns as f64)) / 1e6,
            b.target,
            pm,
        )
    };

    let target = if all_hw_ok {
        ExecutionTarget::CudaHardware
    } else {
        samples
            .iter()
            .find(|s| !matches!(s.target, ExecutionTarget::CudaHardware))
            .map(|s| s.target)
            .unwrap_or(rep_target)
    };
    let ffi_e2e_ms = if all_hw_ok { Some(raw_ffi_ms) } else { None };

    Ok(GpuHellyRun {
        verdict_runs,
        marshal_ms,
        ffi_e2e_ms,
        total_e2e_ms,
        phase_medians,
        target,
    })
}

const SUITE2_GPU_CSV_HEADER: &[&str] = &[
    "workload",
    "n",
    "k_segments",
    "window_size",
    "cpu_model",
    "rayon_threads",
    "gpu_device",
    "cpu_1t_ms",
    "cpu_rayon_ms",
    "gpu_marshal_ms",
    "gpu_ffi_e2e_ms",
    "gpu_total_e2e_ms",
    "gpu_h2d_ms",
    "gpu_kernel_ms",
    "gpu_d2h_ms",
    "gpu_stream_warm_ms",
    "cpu_1t_meps",
    "cpu_rayon_meps",
    "gpu_ffi_meps",
    "gpu_total_meps",
    "gpu_stream_warm_meps",
    "speedup_gpu_ffi_vs_1t",
    "speedup_gpu_ffi_vs_rayon",
    "speedup_gpu_total_vs_1t",
    "speedup_gpu_total_vs_rayon",
    "fallback_triggered",
    "parity_mismatch",
];

#[allow(clippy::too_many_arguments)]
fn format_suite2_gpu_csv_row(
    workload: &str,
    n: usize,
    k: usize,
    w: usize,
    cpu_model: &str,
    rayon_threads: usize,
    cpu_1t_ms: f64,
    cpu_rayon_ms: f64,
    gpu_run: &GpuHellyRun,
    parity_mismatch: usize,
) -> Vec<String> {
    let gpu_device = match gpu_run.target {
        ExecutionTarget::CudaHardware => {
            cuda_device_name().unwrap_or_else(|| "CudaHardware".to_string())
        }
        ExecutionTarget::CpuSim => "none (CpuSimBackend)".to_string(),
        ExecutionTarget::CpuFallback(reason) => format!("cpu-fallback ({reason:?})"),
    };
    let fallback = matches!(gpu_run.target, ExecutionTarget::CpuFallback(_));
    let meps = |ms: f64| -> f64 {
        if ms > 0.0 {
            (n as f64) / (ms * 1000.0)
        } else {
            0.0
        }
    };
    let fmt_speedup = |num_ms: f64, den_ms: f64| -> String {
        if num_ms.is_finite() && den_ms.is_finite() && den_ms > 0.0 {
            format!("{:.4}", num_ms / den_ms)
        } else {
            "NA".to_string()
        }
    };

    let (gpu_ffi_str, gpu_ffi_meps_str, sp_ffi_1t, sp_ffi_ray) = match gpu_run.ffi_e2e_ms {
        Some(ms) if ms.is_finite() && ms > 0.0 => (
            format!("{ms:.4}"),
            format!("{:.4}", meps(ms)),
            fmt_speedup(cpu_1t_ms, ms),
            fmt_speedup(cpu_rayon_ms, ms),
        ),
        Some(ms) if ms.is_finite() => (
            format!("{ms:.4}"),
            "NA".to_string(),
            "NA".to_string(),
            "NA".to_string(),
        ),
        _ => (
            "NA".to_string(),
            "NA".to_string(),
            "NA".to_string(),
            "NA".to_string(),
        ),
    };

    let (gpu_h2d_str, gpu_kernel_str, gpu_d2h_str, gpu_warm_str, gpu_warm_meps_str) =
        match &gpu_run.phase_medians {
            Some(pm) => {
                let warm_meps_str = if pm.stream_warm_ms.is_finite() && pm.stream_warm_ms > 0.0 {
                    format!("{:.4}", meps(pm.stream_warm_ms))
                } else {
                    "NA".to_string()
                };
                (
                    format!("{:.4}", pm.h2d_ms),
                    format!("{:.4}", pm.kernel_ms),
                    format!("{:.4}", pm.d2h_ms),
                    format!("{:.4}", pm.stream_warm_ms),
                    warm_meps_str,
                )
            }
            None => (
                "NA".to_string(),
                "NA".to_string(),
                "NA".to_string(),
                "NA".to_string(),
                "NA".to_string(),
            ),
        };

    vec![
        workload.to_string(),
        n.to_string(),
        k.to_string(),
        w.to_string(),
        cpu_model.to_string(),
        rayon_threads.to_string(),
        gpu_device,
        format!("{cpu_1t_ms:.4}"),
        format!("{cpu_rayon_ms:.4}"),
        format!("{:.4}", gpu_run.marshal_ms),
        gpu_ffi_str,
        format!("{:.4}", gpu_run.total_e2e_ms),
        gpu_h2d_str,
        gpu_kernel_str,
        gpu_d2h_str,
        gpu_warm_str,
        format!("{:.4}", meps(cpu_1t_ms)),
        format!("{:.4}", meps(cpu_rayon_ms)),
        gpu_ffi_meps_str,
        format!("{:.4}", meps(gpu_run.total_e2e_ms)),
        gpu_warm_meps_str,
        sp_ffi_1t,
        sp_ffi_ray,
        fmt_speedup(cpu_1t_ms, gpu_run.total_e2e_ms),
        fmt_speedup(cpu_rayon_ms, gpu_run.total_e2e_ms),
        fallback.to_string(),
        parity_mismatch.to_string(),
    ]
}

pub fn run_bench_suite2_gpu_with_backend<B: GpuTemporalBackend + Clone>(
    cfg: &Suite2GpuConfig,
    out_dir: &Path,
    backend: &B,
    reject_fallback: bool,
) -> Result<(), String> {
    if cfg.threads == 0 {
        return Err("Suite2GpuConfig.threads must be > 0".to_string());
    }
    if cfg.configs.is_empty() {
        return Err("Suite2GpuConfig.configs must be non-empty".to_string());
    }
    for &(n, k, w) in &cfg.configs {
        if n == 0 || k == 0 || w == 0 {
            return Err(format!(
                "Suite2GpuConfig (n={n}, k={k}, w={w}) entries must all be > 0"
            ));
        }
        let offsets_len = k
            .checked_add(1)
            .ok_or_else(|| format!("Suite2GpuConfig k={k} + 1 overflows usize"))?;
        let _ = try_alloc_vec::<usize>(offsets_len, "Suite2GpuConfig.k_segments")?;
        let _ = try_alloc_vec::<HellyEventInput>(n, "Suite2GpuConfig.n")?;
    }

    let cpu_model = read_cpu_model();
    let gpu_label = match backend.execution_target() {
        ExecutionTarget::CudaHardware => {
            cuda_device_name().unwrap_or_else(|| "CudaHardware".to_string())
        }
        ExecutionTarget::CpuSim => "none (CpuSimBackend)".to_string(),
        ExecutionTarget::CpuFallback(r) => format!("cpu-fallback ({r:?})"),
    };
    let prov_comment = collect_csv_provenance_comment(
        &discover_workspace_root(),
        cpu_model.clone(),
        gpu_label,
    )?;

    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(cfg.threads)
        .build()
        .map_err(|e| format!("rayon pool: {e}"))?;

    let mut rows = Vec::new();
    let warmup = 1usize;
    let timed = 3usize;
    let mut total_parity_mismatch = 0usize;

    for workload in ["Q-FX", "Q-CALIB"] {
        for &(n, k, w) in &cfg.configs {
            let (seg_offsets, events, queries) = try_gen_suite2_helly_batch_data(
                workload,
                42 ^ (n as u64) ^ (k as u64),
                n,
                k,
                w,
            )?;

            // Authoritative pre-loop ground truth before any timed runs
            let ref_verdicts: Vec<bool> = eval_helly_queries_exact(&seg_offsets, &events, &queries)
                .map_err(|e| {
                    format!(
                        "eval_helly_queries_exact reference ({workload}, n={n}, k={k}, w={w}): {e:?}"
                    )
                })?
                .into_iter()
                .map(|(sat, _)| sat)
                .collect();

            // 1. CPU-1T serial HellyDeque (checking all warmup + timed runs)
            let (cpu_1t_runs, cpu_1t_ms) = measure_all_runs_ms(warmup, timed, || {
                let mut out = try_alloc_vec::<bool>(n, "suite2_gpu.cpu_1t_out")?;
                for s in 0..k {
                    out.extend(eval_helly_deque_segment(
                        &events,
                        seg_offsets[s],
                        seg_offsets[s + 1],
                        w,
                    )?);
                }
                Ok(out)
            })?;

            // 2. CPU-Rayon parallel HellyDeque (checking all warmup + timed runs)
            let (cpu_rayon_runs, cpu_rayon_ms) = measure_all_runs_ms(warmup, timed, || {
                pool.install(|| {
                    let per_seg: Vec<Vec<bool>> = (0..k)
                        .into_par_iter()
                        .map(|s| {
                            eval_helly_deque_segment(&events, seg_offsets[s], seg_offsets[s + 1], w)
                        })
                        .collect::<Result<Vec<_>, String>>()?;
                    let mut flat = try_alloc_vec::<bool>(n, "suite2_gpu.cpu_rayon_out")?;
                    for v in per_seg {
                        flat.extend(v);
                    }
                    Ok(flat)
                })
            })?;

            // 3. GPU Helly Batch (single profiled call per iteration, checking all warmup + timed runs)
            let gpu_run = run_gpu_helly(
                backend,
                reject_fallback,
                &seg_offsets,
                &events,
                &queries,
                warmup,
                timed,
            )?;

            let mut parity_mismatch = 0usize;
            parity_mismatch += count_runs_mismatches(&cpu_1t_runs, &ref_verdicts)?;
            parity_mismatch += count_runs_mismatches(&cpu_rayon_runs, &ref_verdicts)?;
            parity_mismatch += count_runs_mismatches(&gpu_run.verdict_runs, &ref_verdicts)?;
            total_parity_mismatch += parity_mismatch;

            rows.push(format_suite2_gpu_csv_row(
                workload,
                n,
                k,
                w,
                &cpu_model,
                cfg.threads,
                cpu_1t_ms,
                cpu_rayon_ms,
                &gpu_run,
                parity_mismatch,
            ));
        }
    }

    write_csv_with_comment(
        &out_dir.join("suite2_gpu_vs_cpu.csv"),
        Some(&prov_comment),
        SUITE2_GPU_CSV_HEADER,
        &rows,
    )?;

    if total_parity_mismatch > 0 {
        return Err(format!(
            "suite2-gpu detected {total_parity_mismatch} parity mismatches across warmup/timed runs"
        ));
    }
    Ok(())
}

pub fn run_bench_suite2_gpu(cfg: &Suite2GpuConfig, out_dir: &Path) -> Result<(), String> {
    let use_hw = matches!(cfg.mode, Suite2GpuMode::CudaHw);
    if use_hw && !cuda_hardware_available() {
        return Err("cuda-hw mode requested, but no CUDA hardware is available".to_string());
    }
    if use_hw {
        let hw = CudaHardwareBackend::new(GpuBoundsMode::BinarySearch);
        run_bench_suite2_gpu_with_backend(cfg, out_dir, &hw, true)
    } else {
        let sim = CpuSimBackend::new(256, GpuBoundsMode::BinarySearch);
        run_bench_suite2_gpu_with_backend(cfg, out_dir, &sim, false)
    }
}

// ============================================================================
// 2. Local Multi-Core CPU Baseline Matching Colab CSR Matrix (bench-csr-cpu)
// ============================================================================

pub struct CsrCpuConfig {
    pub threads: usize,
    pub configs: Vec<(usize, usize)>,
}

impl Default for CsrCpuConfig {
    fn default() -> Self {
        Self {
            threads: 16,
            // Exact 20 (n, k_segments) rows from benchmarks/results/colab_gpu/matched_cpu_vs_gpu.csv
            configs: vec![
                (10_000, 1),
                (100_000, 1),
                (500_000, 1),
                (1_000_000, 1),
                (5_000_000, 1),
                (1_000_000, 16),
                (1_000_000, 256),
                (1_000_000, 4_096),
                (1_000, 100),
                (10_000, 100),
                (5_000, 500),
                (50_000, 500),
                (10_000, 1_000),
                (100_000, 1_000),
                (50_000, 5_000),
                (500_000, 5_000),
                (100_000, 10_000),
                (1_000_000, 10_000),
                (500_000, 50_000),
                (5_000_000, 50_000),
            ],
        }
    }
}

fn eval_partitioned_since_ref(
    shards: &[Vec<usize>],
    ptrace: &PartitionedTrace,
    iv: &Interval,
    n: usize,
) -> Result<Vec<bool>, String> {
    let mut out = try_alloc_vec::<bool>(n, "csr_cpu.ref")?;
    out.resize(n, false);
    for indices in shards {
        let mut sq = SinceQueue::new(iv.clone());
        for &idx in indices {
            out[idx] = sq.step_in_place(ptrace.ts[idx].clone(), ptrace.theta[idx], ptrace.eta[idx]);
        }
    }
    Ok(out)
}

pub fn run_bench_csr_cpu(cfg: &CsrCpuConfig, out_dir: &Path) -> Result<(), String> {
    if cfg.threads == 0 {
        return Err("CsrCpuConfig.threads must be > 0".to_string());
    }
    if cfg.configs.is_empty() {
        return Err("CsrCpuConfig.configs must be non-empty".to_string());
    }
    for &(n, k) in &cfg.configs {
        if n == 0 || k == 0 {
            return Err(format!("CsrCpuConfig (n={n}, k={k}) entries must all be > 0"));
        }
        let _ = try_alloc_vec::<ExactRat>(k, "CsrCpuConfig.k_segments")?;
        let _ = try_alloc_vec::<ExactRat>(n, "CsrCpuConfig.n")?;
    }

    let cpu_model = read_cpu_model();
    let prov_comment = collect_csv_provenance_comment(
        &discover_workspace_root(),
        cpu_model.clone(),
        "cpu".to_string(),
    )?;
    let pool1 = rayon::ThreadPoolBuilder::new()
        .num_threads(1)
        .build()
        .map_err(|e| format!("rayon pool 1: {e}"))?;
    let pool_n = rayon::ThreadPoolBuilder::new()
        .num_threads(cfg.threads)
        .build()
        .map_err(|e| format!("rayon pool n: {e}"))?;

    let iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(10)),
        left_open: false,
        right_open: false,
    };

    let warmup = 1usize;
    let timed = 3usize;
    let mut rows = Vec::with_capacity(cfg.configs.len());
    let mut total_mismatches = 0usize;

    for &(n, k) in &cfg.configs {
        let ptrace = try_gen_partitioned_trace(
            555 ^ (n as u64) ^ ((k as u64) << 16),
            n,
            k,
            SkewKind::Uniform,
        )?;

        let mut groups: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (idx, key) in ptrace.keys.iter().enumerate() {
            groups.entry(key.0[0].as_str()).or_default().push(idx);
        }
        let shards: Vec<Vec<usize>> = groups.into_values().collect();
        let ref_verdicts = eval_partitioned_since_ref(&shards, &ptrace, &iv, n)?;

        // 1. CPU-1T SinceQueue (in-place O(1) amortized)
        let (runs_1t_sq, cpu_1t_sq_ms) = measure_all_runs_ms(warmup, timed, || {
            eval_partitioned_since_ref(&shards, &ptrace, &iv, n)
        })?;

        // 2. CPU-1T MergeRank
        let (runs_1t_merge, cpu_1t_merge_ms) = measure_all_runs_ms(warmup, timed, || {
            Ok(pool1
                .install(|| parallel_partitioned_temporal(&ptrace, &iv, false, ScanMode::MergeRank)))
        })?;

        // 3. CPU-Rayon SinceQueue (in-place O(1) amortized)
        let (runs_ray_sq, cpu_rayon_sq_ms) = measure_all_runs_ms(warmup, timed, || {
            pool_n.install(|| {
                let shard_res: Vec<(&Vec<usize>, Vec<bool>)> = shards
                    .par_iter()
                    .map(|indices| {
                        let mut sq = SinceQueue::new(iv.clone());
                        let v: Vec<bool> = indices
                            .iter()
                            .map(|&idx| {
                                sq.step_in_place(
                                    ptrace.ts[idx].clone(),
                                    ptrace.theta[idx],
                                    ptrace.eta[idx],
                                )
                            })
                            .collect();
                        (indices, v)
                    })
                    .collect();
                let mut out = try_alloc_vec::<bool>(n, "csr_cpu.ray_sq_out")?;
                out.resize(n, false);
                for (indices, vals) in shard_res {
                    for (&idx, v) in indices.iter().zip(vals) {
                        out[idx] = v;
                    }
                }
                Ok(out)
            })
        })?;

        // 4. CPU-Rayon MergeRank
        let (runs_ray_merge, cpu_rayon_merge_ms) = measure_all_runs_ms(warmup, timed, || {
            Ok(pool_n
                .install(|| parallel_partitioned_temporal(&ptrace, &iv, false, ScanMode::MergeRank)))
        })?;

        // 5. CPU-Rayon BinarySearch (run for n <= 500_000 matching matched_cpu_vs_gpu.csv)
        let (runs_ray_bs, cpu_rayon_bsearch_ms) = if n <= 500_000 {
            let (runs, ms) = measure_all_runs_ms(warmup, timed, || {
                Ok(pool_n.install(|| {
                    parallel_partitioned_temporal(&ptrace, &iv, false, ScanMode::BinarySearch)
                }))
            })?;
            (Some(runs), ms)
        } else {
            (None, -1.0)
        };

        let mut mismatches = 0usize;
        mismatches += count_runs_mismatches(&runs_1t_sq, &ref_verdicts)?;
        mismatches += count_runs_mismatches(&runs_1t_merge, &ref_verdicts)?;
        mismatches += count_runs_mismatches(&runs_ray_sq, &ref_verdicts)?;
        mismatches += count_runs_mismatches(&runs_ray_merge, &ref_verdicts)?;
        if let Some(ref bs_runs) = runs_ray_bs {
            mismatches += count_runs_mismatches(bs_runs, &ref_verdicts)?;
        }
        total_mismatches += mismatches;

        let meps = |ms: f64| -> f64 {
            if ms > 0.0 {
                (n as f64) / (ms * 1000.0)
            } else {
                0.0
            }
        };

        rows.push(vec![
            n.to_string(),
            k.to_string(),
            cpu_model.clone(),
            cfg.threads.to_string(),
            format!("{cpu_1t_sq_ms:.4}"),
            format!("{cpu_1t_merge_ms:.4}"),
            format!("{cpu_rayon_sq_ms:.4}"),
            format!("{cpu_rayon_merge_ms:.4}"),
            format!("{cpu_rayon_bsearch_ms:.4}"),
            format!("{:.4}", meps(cpu_1t_sq_ms)),
            format!("{:.4}", meps(cpu_rayon_sq_ms)),
            format!("{:.4}", meps(cpu_rayon_merge_ms)),
            mismatches.to_string(),
        ]);
    }

    write_csv_with_comment(
        &out_dir.join("local_cpu_csr.csv"),
        Some(&prov_comment),
        &[
            "n",
            "k_segments",
            "cpu_model",
            "rayon_threads",
            "cpu_1t_sq_ms",
            "cpu_1t_merge_ms",
            "cpu_rayon_sq_ms",
            "cpu_rayon_merge_ms",
            "cpu_rayon_bsearch_ms",
            "cpu_1t_sq_meps",
            "cpu_rayon_sq_meps",
            "cpu_rayon_merge_meps",
            "mismatches",
        ],
        &rows,
    )?;

    if total_mismatches > 0 {
        return Err(format!(
            "bench-csr-cpu detected {total_mismatches} parity mismatches across warmup/timed runs"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crv_cuda::{CsrTraceBatch, CudaFallbackReason, IntervalGpu, MarshaledHellyBatch};

    #[derive(Clone)]
    struct MockHwHellyBackend {
        target: ExecutionTarget,
        available: bool,
        timings: Option<CudaPhaseTimings>,
        sim: CpuSimBackend,
    }

    impl GpuTemporalBackend for MockHwHellyBackend {
        fn backend_name(&self) -> &'static str {
            "mock-hw-helly"
        }

        fn execution_target(&self) -> ExecutionTarget {
            self.target
        }

        fn is_hardware_available(&self) -> bool {
            self.available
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
            let v = self.sim.launch_helly_queries(batch)?;
            Ok((v, self.timings))
        }
    }

    fn col_map<'a>(row: &'a [String]) -> BTreeMap<&'static str, &'a str> {
        SUITE2_GPU_CSV_HEADER
            .iter()
            .copied()
            .zip(row.iter().map(String::as_str))
            .collect()
    }

    #[test]
    fn gpu_helly_separates_ffi_e2e_from_cuda_event_warm_stream_and_na_on_sim() {
        let (seg_offsets, events, queries) =
            try_gen_suite2_helly_batch_data("Q-FX", 11, 64, 4, 8).unwrap();
        let sim = CpuSimBackend::new(256, GpuBoundsMode::BinarySearch);

        let sim_run =
            run_gpu_helly(&sim, false, &seg_offsets, &events, &queries, 1, 2).expect("sim run");
        assert!(sim_run.marshal_ms > 0.0);
        assert!(sim_run.total_e2e_ms > 0.0);
        assert!(sim_run.ffi_e2e_ms.is_none());
        assert!(sim_run.phase_medians.is_none());
        let sim_row =
            format_suite2_gpu_csv_row("Q-FX", 64, 4, 8, "mock-cpu", 4, 0.5, 0.25, &sim_run, 0);
        let sim_m = col_map(&sim_row);
        assert_eq!(sim_m["workload"], "Q-FX");
        assert_eq!(sim_m["n"], "64");
        assert_eq!(sim_m["k_segments"], "4");
        assert_eq!(sim_m["window_size"], "8");
        assert_eq!(sim_m["cpu_model"], "mock-cpu");
        assert_eq!(sim_m["rayon_threads"], "4");
        assert_eq!(sim_m["gpu_device"], "none (CpuSimBackend)");
        assert_eq!(sim_m["gpu_ffi_e2e_ms"], "NA");
        assert_eq!(sim_m["gpu_ffi_meps"], "NA");
        assert_eq!(sim_m["gpu_h2d_ms"], "NA");
        assert_eq!(sim_m["gpu_kernel_ms"], "NA");
        assert_eq!(sim_m["gpu_d2h_ms"], "NA");
        assert_eq!(sim_m["gpu_stream_warm_ms"], "NA");
        assert_eq!(sim_m["gpu_stream_warm_meps"], "NA");
        assert_eq!(sim_m["speedup_gpu_ffi_vs_1t"], "NA");
        assert_eq!(sim_m["speedup_gpu_ffi_vs_rayon"], "NA");
        assert_ne!(sim_m["gpu_total_e2e_ms"], "NA");
        assert_ne!(sim_m["speedup_gpu_total_vs_1t"], "NA");
        assert_ne!(sim_m["speedup_gpu_total_vs_rayon"], "NA");

        let hw_timed = MockHwHellyBackend {
            target: ExecutionTarget::CudaHardware,
            available: true,
            timings: Some(CudaPhaseTimings {
                h2d_ms: 0.25,
                kernel_ms: 0.75,
                d2h_ms: 0.5,
            }),
            sim: sim.clone(),
        };
        let hw_run = run_gpu_helly(&hw_timed, true, &seg_offsets, &events, &queries, 1, 2)
            .expect("hw run");
        let hw_ffi = hw_run.ffi_e2e_ms.expect("hw ffi_e2e_ms");
        assert!(hw_ffi > 0.0 && hw_run.marshal_ms > 0.0 && hw_run.total_e2e_ms > 0.0);
        assert!(hw_run.marshal_ms + hw_ffi <= hw_run.total_e2e_ms + 1e-12);
        assert_ne!(
            hw_run.total_e2e_ms.to_bits(),
            hw_ffi.to_bits(),
            "gpu_total_e2e_ms must be measured within the same single call strictly >= ffi_e2e_ms"
        );
        assert!(hw_run.phase_medians.is_some());
        let hw_row =
            format_suite2_gpu_csv_row("Q-FX", 64, 4, 8, "mock-cpu", 4, 0.5, 0.25, &hw_run, 0);
        let hw_m = col_map(&hw_row);
        assert_eq!(hw_m["gpu_ffi_e2e_ms"], format!("{hw_ffi:.4}"));
        assert_ne!(hw_m["gpu_ffi_meps"], "NA");
        assert_eq!(hw_m["gpu_h2d_ms"], "0.2500");
        assert_eq!(hw_m["gpu_kernel_ms"], "0.7500");
        assert_eq!(hw_m["gpu_d2h_ms"], "0.5000");
        assert_eq!(hw_m["gpu_stream_warm_ms"], "1.5000");
        assert_ne!(hw_m["gpu_stream_warm_meps"], "NA");
        assert_ne!(hw_m["speedup_gpu_ffi_vs_1t"], "NA");

        let hw_no_ev = MockHwHellyBackend {
            target: ExecutionTarget::CudaHardware,
            available: true,
            timings: None,
            sim: sim.clone(),
        };
        let hw_no_ev_run =
            run_gpu_helly(&hw_no_ev, true, &seg_offsets, &events, &queries, 1, 2)
                .expect("hw no event run");
        let hw_no_ev_row = format_suite2_gpu_csv_row(
            "Q-FX",
            64,
            4,
            8,
            "mock-cpu",
            4,
            0.5,
            0.25,
            &hw_no_ev_run,
            0,
        );
        let hw_no_ev_m = col_map(&hw_no_ev_row);
        assert_ne!(hw_no_ev_m["gpu_ffi_e2e_ms"], "NA");
        assert_eq!(hw_no_ev_m["gpu_h2d_ms"], "NA");
        assert_eq!(hw_no_ev_m["gpu_kernel_ms"], "NA");
        assert_eq!(hw_no_ev_m["gpu_d2h_ms"], "NA");
        assert_eq!(hw_no_ev_m["gpu_stream_warm_ms"], "NA");
        assert_eq!(hw_no_ev_m["gpu_stream_warm_meps"], "NA");

        let fallback_hw = MockHwHellyBackend {
            target: ExecutionTarget::CudaHardware,
            available: false,
            timings: Some(CudaPhaseTimings {
                h2d_ms: 0.25,
                kernel_ms: 0.75,
                d2h_ms: 0.5,
            }),
            sim: sim.clone(),
        };
        assert!(run_gpu_helly(&fallback_hw, true, &seg_offsets, &events, &queries, 1, 2).is_err());

        // Verify single-call median-by-total_ns over [1.0, 2.0, 99.0] and arithmetic mean over even runs.
        use std::cell::RefCell;
        use std::collections::VecDeque;
        use std::rc::Rc;

        #[derive(Clone)]
        struct SeqMockHelly {
            seq: Rc<RefCell<VecDeque<(Option<CudaPhaseTimings>, u64)>>>,
            sim: CpuSimBackend,
        }
        impl GpuTemporalBackend for SeqMockHelly {
            fn backend_name(&self) -> &'static str {
                "seq-mock-helly"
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
            fn launch_helly_queries_timed(
                &self,
                batch: &MarshaledHellyBatch,
            ) -> Result<(Vec<(bool, bool)>, Option<CudaPhaseTimings>), CudaFallbackReason> {
                let (pt, delay_us) = self
                    .seq
                    .borrow_mut()
                    .pop_front()
                    .unwrap_or((None, 0));
                if delay_us > 0 {
                    std::thread::sleep(std::time::Duration::from_micros(delay_us));
                }
                let v = self.sim.launch_helly_queries(batch)?;
                Ok((v, pt))
            }
        }

        let mk = |k: f64| {
            Some(CudaPhaseTimings {
                h2d_ms: k * 10.0,
                kernel_ms: k,
                d2h_ms: k * 0.5,
            })
        };
        // Each run_gpu_helly iteration calls eval_helly_windows_profiled exactly ONCE -> 1 warmup + 3 timed calls.
        let seq_backend = SeqMockHelly {
            seq: Rc::new(RefCell::new(VecDeque::from(vec![
                (mk(500.0), 0),    // warmup 0
                (mk(99.0), 8_000), // timed 0 -> slowest
                (mk(1.0), 0),      // timed 1 -> fastest
                (mk(2.0), 3_000),  // timed 2 -> exact median by total_ns
            ]))),
            sim: sim.clone(),
        };
        let seq_run =
            run_gpu_helly(&seq_backend, true, &seg_offsets, &events, &queries, 1, 3)
                .expect("seq hw run");
        assert!(seq_backend.seq.borrow().is_empty(), "expected exactly 1+3=4 single calls");
        let pm = seq_run.phase_medians.expect("phase_medians");
        assert_eq!(pm.kernel_ms, 2.0);
        assert_eq!(pm.h2d_ms, 20.0);
        assert_eq!(pm.d2h_ms, 1.0);
        assert_eq!(pm.stream_warm_ms, 23.0);

        // Even timed count (timed=2): arithmetic mean of middle pair preserves additivity
        let even_backend = SeqMockHelly {
            seq: Rc::new(RefCell::new(VecDeque::from(vec![
                (mk(500.0), 0),   // warmup 0
                (mk(1.0), 0),     // timed 0
                (mk(3.0), 2_000), // timed 1
            ]))),
            sim: sim.clone(),
        };
        let even_run =
            run_gpu_helly(&even_backend, true, &seg_offsets, &events, &queries, 1, 2)
                .expect("even hw run");
        let even_pm = even_run.phase_medians.expect("even phase_medians");
        assert_eq!(even_pm.kernel_ms, 2.0);
        assert_eq!(even_pm.h2d_ms, 20.0);
        assert_eq!(even_pm.d2h_ms, 1.0);
        assert_eq!(even_pm.stream_warm_ms, 23.0);
        assert!(even_run.marshal_ms + even_run.ffi_e2e_ms.unwrap() <= even_run.total_e2e_ms + 1e-12);

        // If any timed iteration yields None, all phase columns become None ("NA")
        let gap_backend = SeqMockHelly {
            seq: Rc::new(RefCell::new(VecDeque::from(vec![
                (mk(500.0), 0),
                (mk(1.0), 0),
                (None, 2_000),
                (mk(2.0), 5_000),
            ]))),
            sim,
        };
        let gap_run =
            run_gpu_helly(&gap_backend, true, &seg_offsets, &events, &queries, 1, 3)
                .expect("gap hw run");
        assert!(gap_run.ffi_e2e_ms.is_some());
        assert!(gap_run.phase_medians.is_none());
    }
}
