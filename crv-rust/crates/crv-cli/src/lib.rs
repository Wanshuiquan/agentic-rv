#![forbid(unsafe_code)]

//! Prototype v0.1 CLI library for compile-once LRA verification,
//! parallel/online temporal scans, and Dogwood lifecycle evaluation.

pub mod schema;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use crv_core::{CompileError, CoreFormula, ExactRat, compile_lra, try_eval_plan_trace};
use crv_cuda::{AdaptiveDispatcher, CpuSimBackend, GpuBoundsMode, GpuTemporalBackend};
use crv_cuda_ffi::CudaHardwareBackend;
use crv_dogwood::{
    AdapterRejection, TemporalAdapter, certify_safe_fragment, eval_bool, eval_rows,
};
use crv_parallel::{
    ScanMode, SinceQueue, SingleAnchor, parallel_since_with_mode, parallel_until_with_mode,
};
use serde::Serialize;

use crate::schema::{
    RationalSpec, parse_core_formula_str, parse_core_trace_str, parse_dogwood_events_str,
    parse_dogwood_policy_str, parse_env_specs_str, parse_interval_spec_str,
    parse_temporal_trace_str,
};

#[derive(Debug, Clone, Serialize)]
pub struct PolicyCheckReport {
    pub valid: bool,
    pub past_only: bool,
    pub event_guarded_adom: bool,
    pub past_horizon: Option<String>,
    pub future_horizon: Option<String>,
    pub error: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct CoreTraceVerdicts {
    pub path: String,
    pub base_idx: usize,
    pub verdicts: Vec<bool>,
    pub true_count: usize,
    pub false_count: usize,
}

#[derive(Debug, Clone, Serialize)]
pub struct EvalCoreReport {
    pub past_horizon: String,
    pub future_horizon: String,
    pub traces: Vec<CoreTraceVerdicts>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemporalOp {
    Since,
    Until,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TemporalMode {
    Merge,
    Bsearch,
    SinceQueue,
    SingleAnchor,
    CudaSimBsearch,
    CudaSimMerge,
    CudaHwBsearch,
    CudaHwMerge,
}

#[derive(Debug, Clone, Serialize)]
pub struct TemporalReport {
    pub op: String,
    pub mode: String,
    pub verdicts: Vec<bool>,
    pub true_count: usize,
    pub false_count: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DogwoodEvalMode {
    Adapter,
    Bool,
    Rows,
}

#[derive(Debug, Clone, Serialize)]
pub struct DogwoodReport {
    pub mode: String,
    pub partition_enabled: bool,
    pub observed_events: usize,
    pub leaf_verdicts: BTreeMap<String, bool>,
    pub leaf_row_counts: BTreeMap<String, usize>,
}

pub fn format_compile_error(err: CompileError) -> String {
    match err {
        CompileError::NonAffineProduct => {
            "NonAffineProduct: unsupported non-affine variable product or division".to_string()
        }
        CompileError::MalformedInterval => {
            "MalformedInterval: metric interval is negative, empty, or inverted".to_string()
        }
        CompileError::UnboundedHorizon => {
            "UnboundedHorizon: formula has unbounded temporal horizon for local slice compilation"
                .to_string()
        }
        CompileError::UnguardedAdom => {
            "UnguardedAdom: active-domain quantifier fails EventGuardedAdom positivity check"
                .to_string()
        }
    }
}

fn load_core_formula(policy_path: &Path) -> Result<CoreFormula, String> {
    let raw = fs::read_to_string(policy_path)
        .map_err(|e| format!("failed to read `{}`: {e}", policy_path.display()))?;
    let spec = parse_core_formula_str(&raw)
        .map_err(|e| format!("invalid policy JSON `{}`: {e}", policy_path.display()))?;
    spec.to_core_formula()
}

pub fn check_policy_file(policy_path: &Path) -> Result<PolicyCheckReport, String> {
    let formula = load_core_formula(policy_path)?;
    let past_only = formula.is_past_only();
    let event_guarded_adom = formula.event_guarded_adom();
    match compile_lra(&formula) {
        Ok(plan) => Ok(PolicyCheckReport {
            valid: true,
            past_only,
            event_guarded_adom,
            past_horizon: Some(plan.past().to_string()),
            future_horizon: Some(plan.future().to_string()),
            error: None,
        }),
        Err(err) => Ok(PolicyCheckReport {
            valid: false,
            past_only,
            event_guarded_adom,
            past_horizon: None,
            future_horizon: None,
            error: Some(format_compile_error(err)),
        }),
    }
}

pub fn eval_core_files(
    policy_path: &Path,
    trace_paths: &[&Path],
    env_specs: &[RationalSpec],
) -> Result<EvalCoreReport, String> {
    if trace_paths.is_empty() {
        return Err("at least one --trace file is required".to_string());
    }
    let formula = load_core_formula(policy_path)?;
    // Compile strictly once before reading or evaluating any trace.
    let plan = compile_lra(&formula).map_err(format_compile_error)?;

    let mut env = Vec::with_capacity(env_specs.len());
    for item in env_specs {
        env.push(item.to_exact_rat()?);
    }

    let mut trace_reports = Vec::with_capacity(trace_paths.len());
    for trace_path in trace_paths {
        let raw_trace = fs::read_to_string(trace_path)
            .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
        let trace = parse_core_trace_str(&raw_trace)?;
        let verdicts = try_eval_plan_trace(&plan, &trace, &env).map_err(|e| e.to_string())?;
        let true_count = verdicts.iter().filter(|&&v| v).count();
        let false_count = verdicts.len() - true_count;
        trace_reports.push(CoreTraceVerdicts {
            path: trace_path.display().to_string(),
            base_idx: trace.base_idx(),
            verdicts,
            true_count,
            false_count,
        });
    }

    Ok(EvalCoreReport {
        past_horizon: plan.past().to_string(),
        future_horizon: plan.future().to_string(),
        traces: trace_reports,
    })
}

fn eval_gpu_temporal<B: GpuTemporalBackend>(
    backend: B,
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    interval: &crv_core::Interval,
    op: TemporalOp,
) -> Result<Vec<bool>, String> {
    let disp = AdaptiveDispatcher::new(backend, 1);
    disp.eval_single_temporal(ts, theta, eta, interval, op == TemporalOp::Until)
        .map(|(verdicts, _)| verdicts)
        .map_err(|e| format!("CUDA backend input error: {e:?}"))
}

pub fn eval_temporal_file(
    trace_path: &Path,
    op: TemporalOp,
    interval_raw: &str,
    mode: TemporalMode,
) -> Result<TemporalReport, String> {
    let raw_trace = fs::read_to_string(trace_path)
        .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
    let (ts, theta, eta) = parse_temporal_trace_str(&raw_trace)?;
    let interval_spec = parse_interval_spec_str(interval_raw)
        .map_err(|e| format!("invalid --interval JSON: {e}"))?;
    let interval = interval_spec.to_interval()?;

    let verdicts = match (op, mode) {
        (TemporalOp::Since, TemporalMode::Merge) => {
            parallel_since_with_mode(&ts, &theta, &eta, &interval, ScanMode::MergeRank)
        }
        (TemporalOp::Since, TemporalMode::Bsearch) => {
            parallel_since_with_mode(&ts, &theta, &eta, &interval, ScanMode::BinarySearch)
        }
        (TemporalOp::Until, TemporalMode::Merge) => {
            parallel_until_with_mode(&ts, &theta, &eta, &interval, ScanMode::MergeRank)
        }
        (TemporalOp::Until, TemporalMode::Bsearch) => {
            parallel_until_with_mode(&ts, &theta, &eta, &interval, ScanMode::BinarySearch)
        }
        (TemporalOp::Since, TemporalMode::SinceQueue) => {
            let mut q = SinceQueue::new(interval);
            ts.iter()
                .zip(theta.iter().copied())
                .zip(eta.iter().copied())
                .map(|((t, th), et)| q.step(t.clone(), th, et))
                .collect()
        }
        (TemporalOp::Since, TemporalMode::SingleAnchor) => {
            let mut s = SingleAnchor::new(interval).ok_or_else(|| {
                "single-anchor mode requires 0 in interval".to_string()
            })?;
            ts.iter()
                .zip(theta.iter().copied())
                .zip(eta.iter().copied())
                .map(|((t, th), et)| s.step(t.clone(), th, et))
                .collect()
        }
        (TemporalOp::Until, TemporalMode::SinceQueue | TemporalMode::SingleAnchor) => {
            return Err("online queue modes only support `--op since`".to_string());
        }
        (_, TemporalMode::CudaSimBsearch) => eval_gpu_temporal(
            CpuSimBackend::new(256, GpuBoundsMode::BinarySearch),
            &ts,
            &theta,
            &eta,
            &interval,
            op,
        )?,
        (_, TemporalMode::CudaSimMerge) => eval_gpu_temporal(
            CpuSimBackend::new(256, GpuBoundsMode::MergePath),
            &ts,
            &theta,
            &eta,
            &interval,
            op,
        )?,
        (_, TemporalMode::CudaHwBsearch) => eval_gpu_temporal(
            CudaHardwareBackend::new(GpuBoundsMode::BinarySearch),
            &ts,
            &theta,
            &eta,
            &interval,
            op,
        )?,
        (_, TemporalMode::CudaHwMerge) => eval_gpu_temporal(
            CudaHardwareBackend::new(GpuBoundsMode::MergePath),
            &ts,
            &theta,
            &eta,
            &interval,
            op,
        )?,
    };

    let true_count = verdicts.iter().filter(|&&b| b).count();
    let false_count = verdicts.len() - true_count;
    Ok(TemporalReport {
        op: match op {
            TemporalOp::Since => "since".to_string(),
            TemporalOp::Until => "until".to_string(),
        },
        mode: match mode {
            TemporalMode::Merge => "merge".to_string(),
            TemporalMode::Bsearch => "bsearch".to_string(),
            TemporalMode::SinceQueue => "since-queue".to_string(),
            TemporalMode::SingleAnchor => "single-anchor".to_string(),
            TemporalMode::CudaSimBsearch => "cuda-sim-bsearch".to_string(),
            TemporalMode::CudaSimMerge => "cuda-sim-merge".to_string(),
            TemporalMode::CudaHwBsearch => "cuda-hw-bsearch".to_string(),
            TemporalMode::CudaHwMerge => "cuda-hw-merge".to_string(),
        },
        verdicts,
        true_count,
        false_count,
    })
}

pub fn eval_dogwood_files(
    policy_path: &Path,
    trace_path: &Path,
    eval_mode: DogwoodEvalMode,
    partition_enabled: bool,
) -> Result<DogwoodReport, String> {
    let raw_policy = fs::read_to_string(policy_path)
        .map_err(|e| format!("failed to read `{}`: {e}", policy_path.display()))?;
    let policy = parse_dogwood_policy_str(&raw_policy)
        .map_err(|e| format!("invalid Dogwood policy JSON `{}`: {e}", policy_path.display()))?;
    let raw_trace = fs::read_to_string(trace_path)
        .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
    let events = parse_dogwood_events_str(&raw_trace)?;

    let converted_leaves: Vec<(String, crv_dogwood::DogwoodFormula)> = policy
        .leaves
        .iter()
        .map(|l| Ok((l.id.clone(), l.formula.to_formula()?)))
        .collect::<Result<Vec<_>, String>>()?;

    let mut leaf_verdicts = BTreeMap::new();
    let mut leaf_row_counts = BTreeMap::new();

    if eval_mode == DogwoodEvalMode::Adapter {
        for (id, f) in &converted_leaves {
            if certify_safe_fragment(f).is_none() {
                return Err(format!("leaf `{id}` is outside certified SafeFragment"));
            }
        }
    }

    let mut adapter = TemporalAdapter::new(partition_enabled);
    adapter.set_generation(1);
    adapter
        .set_partition_keys(policy.partition_keys.clone())
        .map_err(|e| format!("invalid Dogwood partition keys: {e}"))?;
    adapter.set_authored_leaves(converted_leaves.iter().map(|(id, _)| id.clone()).collect());
    adapter.prepare(converted_leaves.clone())?;
    for (idx, ev) in events.iter().cloned().enumerate() {
        adapter.try_observe(ev).map_err(|rej| match rej {
            AdapterRejection::Nonconforming { reason } => {
                format!("Nonconforming event at index {idx}: {reason}")
            }
            AdapterRejection::Unavailable { reason } => {
                format!("Unavailable at index {idx}: {reason}")
            }
        })?;
    }

    match eval_mode {
        DogwoodEvalMode::Adapter => {
            leaf_verdicts = adapter.evaluate()?;
        }
        DogwoodEvalMode::Bool => {
            let active = adapter.active_trace()?;
            let last_idx = active.len() - 1;
            let empty_env = Vec::new();
            for (id, f) in &converted_leaves {
                leaf_verdicts.insert(id.clone(), eval_bool(active, last_idx, &empty_env, f));
            }
        }
        DogwoodEvalMode::Rows => {
            let active = adapter.active_trace()?;
            let last_idx = active.len() - 1;
            let empty_env = Vec::new();
            for (id, f) in &converted_leaves {
                let rows = eval_rows(active, last_idx, &empty_env, f);
                leaf_verdicts.insert(id.clone(), !rows.is_empty());
                leaf_row_counts.insert(id.clone(), rows.len());
            }
        }
    }

    Ok(DogwoodReport {
        mode: match eval_mode {
            DogwoodEvalMode::Adapter => "adapter".to_string(),
            DogwoodEvalMode::Bool => "bool".to_string(),
            DogwoodEvalMode::Rows => "rows".to_string(),
        },
        partition_enabled,
        observed_events: events.len(),
        leaf_verdicts,
        leaf_row_counts,
    })
}

pub fn parse_env_json(raw: &str) -> Result<Vec<RationalSpec>, String> {
    parse_env_specs_str(raw).map_err(|e| format!("invalid --env JSON: {e}"))
}

pub fn env_from_strs(items: &[&str]) -> Result<Vec<ExactRat>, String> {
    items
        .iter()
        .map(|s| crate::schema::parse_rational_text(s))
        .collect()
}

pub mod schema_ext;
pub use schema_ext::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoreRqcMode {
    Window,
    Philly,
    Nra,
    NraCollapse,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LiaRqcMode {
    Window,
    Philly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NraFilterMode {
    Auto,
    Software,
    CpuSim,
    CudaHw,
}

#[derive(Debug, Clone, Serialize)]
pub struct NraGpuPhaseTimingsReport {
    pub h2d_ms: f64,
    pub kernel_ms: f64,
    pub d2h_ms: f64,
}

#[derive(Debug, Clone, Serialize)]
pub struct NraFilterReport {
    pub mode: String,
    pub backend: String,
    pub grid_cells: u32,
    pub min_batch: usize,
    pub total_formulas: usize,
    pub definite_true_count: usize,
    pub definite_false_count: usize,
    pub unknown_fallback_count: usize,
    pub fallback_triggered: bool,
    pub fallback_reason: Option<String>,
    pub verdicts: Vec<bool>,
    pub true_count: usize,
    pub false_count: usize,
    pub marshal_ns: Option<u128>,
    pub ffi_ns: Option<u128>,
    pub fallback_ns: Option<u128>,
    pub total_ns: Option<u128>,
    pub gpu_phase_timings: Option<NraGpuPhaseTimingsReport>,
}

fn validate_core_sep_tp(rqc_mode: CoreRqcMode, sep_tp: bool) -> Result<(), String> {
    if sep_tp && !matches!(rqc_mode, CoreRqcMode::Philly | CoreRqcMode::NraCollapse) {
        return Err(
            "`--sep-tp` is only supported with `--rqc philly` or `--rqc nra-collapse`".to_string(),
        );
    }
    Ok(())
}

pub fn check_policy_file_with_rqc(
    policy_path: &Path,
    rqc_mode: CoreRqcMode,
    sep_tp: bool,
) -> Result<PolicyCheckReport, String> {
    validate_core_sep_tp(rqc_mode, sep_tp)?;
    if rqc_mode == CoreRqcMode::Window {
        return check_policy_file(policy_path);
    }
    let formula = load_core_formula(policy_path)?;
    let past_only = formula.is_past_only();
    let event_guarded_adom = formula.event_guarded_adom();
    match rqc_mode {
        CoreRqcMode::Window => unreachable!(),
        CoreRqcMode::Philly => match crv_core::compile_lra_philly_rqc(sep_tp, &formula) {
            Ok(plan) => Ok(PolicyCheckReport {
                valid: true,
                past_only,
                event_guarded_adom,
                past_horizon: Some(plan.past().to_string()),
                future_horizon: Some(plan.future().to_string()),
                error: None,
            }),
            Err(err) => Ok(PolicyCheckReport {
                valid: false,
                past_only,
                event_guarded_adom,
                past_horizon: None,
                future_horizon: None,
                error: Some(err.to_string()),
            }),
        },
        CoreRqcMode::Nra => match crv_core::compile_nra(&formula) {
            Ok(plan) => Ok(PolicyCheckReport {
                valid: true,
                past_only,
                event_guarded_adom,
                past_horizon: Some(plan.past().to_string()),
                future_horizon: Some(plan.future().to_string()),
                error: None,
            }),
            Err(err) => Ok(PolicyCheckReport {
                valid: false,
                past_only,
                event_guarded_adom,
                past_horizon: None,
                future_horizon: None,
                error: Some(format_compile_error(err)),
            }),
        },
        CoreRqcMode::NraCollapse => match crv_core::rqc_collapse_core_with(sep_tp, &formula, None) {
            Ok(_collapsed) => {
                let horizon = formula.horizon();
                Ok(PolicyCheckReport {
                    valid: true,
                    past_only,
                    event_guarded_adom,
                    past_horizon: horizon.past.map(|x| x.to_string()),
                    future_horizon: horizon.future.map(|x| x.to_string()),
                    error: None,
                })
            }
            Err(err) => Ok(PolicyCheckReport {
                valid: false,
                past_only,
                event_guarded_adom,
                past_horizon: None,
                future_horizon: None,
                error: Some(err.to_string()),
            }),
        },
    }
}

pub fn eval_core_files_with_rqc(
    policy_path: &Path,
    trace_paths: &[&Path],
    env_specs: &[RationalSpec],
    rqc_mode: CoreRqcMode,
    sep_tp: bool,
) -> Result<EvalCoreReport, String> {
    validate_core_sep_tp(rqc_mode, sep_tp)?;
    if rqc_mode == CoreRqcMode::Window {
        return eval_core_files(policy_path, trace_paths, env_specs);
    }
    if trace_paths.is_empty() {
        return Err("at least one --trace file is required".to_string());
    }
    let formula = load_core_formula(policy_path)?;
    let mut env = Vec::with_capacity(env_specs.len());
    for item in env_specs {
        env.push(item.to_exact_rat()?);
    }

    match rqc_mode {
        CoreRqcMode::Window => unreachable!(),
        CoreRqcMode::Philly => {
            let plan = crv_core::compile_lra_philly_rqc(sep_tp, &formula)
                .map_err(|e| e.to_string())?;
            let mut trace_reports = Vec::with_capacity(trace_paths.len());
            for trace_path in trace_paths {
                let raw_trace = fs::read_to_string(trace_path)
                    .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
                let trace = parse_core_trace_str(&raw_trace)?;
                let trace_len = trace.ts().len();
                let mut verdicts = Vec::with_capacity(trace_len);
                for anchor in 0..trace_len {
                    verdicts.push(
                        crv_core::try_eval_lra_philly_plan(&plan, &trace, anchor, &env)
                            .map_err(|e| e.to_string())?,
                    );
                }
                let true_count = verdicts.iter().filter(|&&v| v).count();
                let false_count = verdicts.len() - true_count;
                trace_reports.push(CoreTraceVerdicts {
                    path: trace_path.display().to_string(),
                    base_idx: trace.base_idx(),
                    verdicts,
                    true_count,
                    false_count,
                });
            }
            Ok(EvalCoreReport {
                past_horizon: plan.past().to_string(),
                future_horizon: plan.future().to_string(),
                traces: trace_reports,
            })
        }
        CoreRqcMode::Nra => {
            let plan = crv_core::compile_nra(&formula).map_err(format_compile_error)?;
            let mut trace_reports = Vec::with_capacity(trace_paths.len());
            for trace_path in trace_paths {
                let raw_trace = fs::read_to_string(trace_path)
                    .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
                let trace = parse_core_trace_str(&raw_trace)?;
                let verdicts = crv_core::try_eval_nra_plan_trace(&plan, &trace, &env)
                    .map_err(|e| e.to_string())?;
                let true_count = verdicts.iter().filter(|&&v| v).count();
                let false_count = verdicts.len() - true_count;
                trace_reports.push(CoreTraceVerdicts {
                    path: trace_path.display().to_string(),
                    base_idx: trace.base_idx(),
                    verdicts,
                    true_count,
                    false_count,
                });
            }
            Ok(EvalCoreReport {
                past_horizon: plan.past().to_string(),
                future_horizon: plan.future().to_string(),
                traces: trace_reports,
            })
        }
        CoreRqcMode::NraCollapse => {
            let mut parsed_traces = Vec::with_capacity(trace_paths.len());
            for trace_path in trace_paths {
                let raw_trace = fs::read_to_string(trace_path)
                    .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
                parsed_traces.push((*trace_path, parse_core_trace_str(&raw_trace)?));
            }
            let collapsed =
                crv_core::rqc_collapse_core_with(sep_tp, &formula, Some(&parsed_traces[0].1))
                    .map_err(|e| e.to_string())?;
            let horizon = formula.horizon();
            let past_horizon = horizon
                .past
                .map(|x| x.to_string())
                .unwrap_or_else(|| "unbounded".to_string());
            let future_horizon = horizon
                .future
                .map(|x| x.to_string())
                .unwrap_or_else(|| "unbounded".to_string());
            let mut trace_reports = Vec::with_capacity(parsed_traces.len());
            for (trace_path, trace) in parsed_traces {
                let trace_len = trace.ts().len();
                let mut verdicts = Vec::with_capacity(trace_len);
                for anchor in 0..trace_len {
                    verdicts.push(
                        crv_core::eval_collapsed_core(&collapsed, &trace, anchor, &env)
                            .map_err(|e| e.to_string())?,
                    );
                }
                let true_count = verdicts.iter().filter(|&&v| v).count();
                let false_count = verdicts.len() - true_count;
                trace_reports.push(CoreTraceVerdicts {
                    path: trace_path.display().to_string(),
                    base_idx: trace.base_idx(),
                    verdicts,
                    true_count,
                    false_count,
                });
            }
            Ok(EvalCoreReport {
                past_horizon,
                future_horizon,
                traces: trace_reports,
            })
        }
    }
}

pub fn format_lia_compile_error(err: crv_core::LiaCompileError) -> String {
    match err {
        crv_core::LiaCompileError::NonAffineProduct => {
            "NonAffineProduct: unsupported non-affine integer variable product".to_string()
        }
        crv_core::LiaCompileError::MalformedInterval => {
            "MalformedInterval: metric interval is negative, empty, or inverted".to_string()
        }
        crv_core::LiaCompileError::UnboundedHorizon => {
            "UnboundedHorizon: formula has unbounded temporal horizon for local slice compilation"
                .to_string()
        }
        crv_core::LiaCompileError::UnguardedAdom => {
            "UnguardedAdom: active-domain quantifier fails EventGuardedAdom positivity check"
                .to_string()
        }
        crv_core::LiaCompileError::InvalidModulus => {
            "InvalidModulus: congruence modulus must be strictly positive".to_string()
        }
        crv_core::LiaCompileError::ModulusPeriodOverflow => {
            "ModulusPeriodOverflow: congruence modulus period exceeded bounds".to_string()
        }
    }
}

fn load_lia_formula(policy_path: &Path) -> Result<crv_core::IntFormula, String> {
    let raw = fs::read_to_string(policy_path)
        .map_err(|e| format!("failed to read `{}`: {e}", policy_path.display()))?;
    let spec = parse_int_formula_str(&raw)
        .map_err(|e| format!("invalid LIA policy JSON `{}`: {e}", policy_path.display()))?;
    spec.to_int_formula()
}

pub fn parse_int_env_json(raw: &str) -> Result<Vec<crv_core::ExactInt>, String> {
    parse_int_env_str(raw).map_err(|e| format!("invalid --env JSON: {e}"))
}

pub fn check_lia_policy_file(
    policy_path: &Path,
    rqc_mode: LiaRqcMode,
    sep_tp: bool,
) -> Result<PolicyCheckReport, String> {
    if sep_tp && rqc_mode != LiaRqcMode::Philly {
        return Err("`--sep-tp` is only supported with `--rqc philly`".to_string());
    }
    let formula = load_lia_formula(policy_path)?;
    let past_only = formula.is_past_only();
    let event_guarded_adom = formula.event_guarded_adom();
    match rqc_mode {
        LiaRqcMode::Window => match crv_core::compile_lia(&formula) {
            Ok(plan) => Ok(PolicyCheckReport {
                valid: true,
                past_only,
                event_guarded_adom,
                past_horizon: Some(plan.past().to_string()),
                future_horizon: Some(plan.future().to_string()),
                error: None,
            }),
            Err(err) => Ok(PolicyCheckReport {
                valid: false,
                past_only,
                event_guarded_adom,
                past_horizon: None,
                future_horizon: None,
                error: Some(format_lia_compile_error(err)),
            }),
        },
        LiaRqcMode::Philly => match crv_core::compile_lia_philly_rqc(sep_tp, &formula) {
            Ok(plan) => Ok(PolicyCheckReport {
                valid: true,
                past_only,
                event_guarded_adom,
                past_horizon: Some(plan.past().to_string()),
                future_horizon: Some(plan.future().to_string()),
                error: None,
            }),
            Err(err) => Ok(PolicyCheckReport {
                valid: false,
                past_only,
                event_guarded_adom,
                past_horizon: None,
                future_horizon: None,
                error: Some(err.to_string()),
            }),
        },
    }
}

pub fn eval_lia_files(
    policy_path: &Path,
    trace_paths: &[&Path],
    env: &[crv_core::ExactInt],
    rqc_mode: LiaRqcMode,
    sep_tp: bool,
    anchor: Option<usize>,
) -> Result<EvalCoreReport, String> {
    if sep_tp && rqc_mode != LiaRqcMode::Philly {
        return Err("`--sep-tp` is only supported with `--rqc philly`".to_string());
    }
    if trace_paths.is_empty() {
        return Err("at least one --trace file is required".to_string());
    }
    let formula = load_lia_formula(policy_path)?;
    match rqc_mode {
        LiaRqcMode::Window => {
            let plan = crv_core::compile_lia(&formula).map_err(format_lia_compile_error)?;
            let mut trace_reports = Vec::with_capacity(trace_paths.len());
            for trace_path in trace_paths {
                let raw_trace = fs::read_to_string(trace_path)
                    .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
                let trace = parse_int_trace_str(&raw_trace)?;
                let verdicts = match anchor {
                    None => crv_core::try_eval_lia_plan_trace(&plan, &trace, env)
                        .map_err(|e| e.to_string())?,
                    Some(a) => vec![
                        crv_core::try_eval_lia_plan(&plan, &trace, a, env)
                            .map_err(|e| e.to_string())?,
                    ],
                };
                let true_count = verdicts.iter().filter(|&&v| v).count();
                let false_count = verdicts.len() - true_count;
                trace_reports.push(CoreTraceVerdicts {
                    path: trace_path.display().to_string(),
                    base_idx: trace.base_idx(),
                    verdicts,
                    true_count,
                    false_count,
                });
            }
            Ok(EvalCoreReport {
                past_horizon: plan.past().to_string(),
                future_horizon: plan.future().to_string(),
                traces: trace_reports,
            })
        }
        LiaRqcMode::Philly => {
            let plan = crv_core::compile_lia_philly_rqc(sep_tp, &formula)
                .map_err(|e| e.to_string())?;
            let mut trace_reports = Vec::with_capacity(trace_paths.len());
            for trace_path in trace_paths {
                let raw_trace = fs::read_to_string(trace_path)
                    .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
                let trace = parse_int_trace_str(&raw_trace)?;
                let verdicts = match anchor {
                    None => {
                        let mut out = Vec::with_capacity(trace.len());
                        for a in 0..trace.len() {
                            out.push(
                                crv_core::try_eval_lia_philly_plan(&plan, &trace, a, env)
                                    .map_err(|e| e.to_string())?,
                            );
                        }
                        out
                    }
                    Some(a) => vec![
                        crv_core::try_eval_lia_philly_plan(&plan, &trace, a, env)
                            .map_err(|e| e.to_string())?,
                    ],
                };
                let true_count = verdicts.iter().filter(|&&v| v).count();
                let false_count = verdicts.len() - true_count;
                trace_reports.push(CoreTraceVerdicts {
                    path: trace_path.display().to_string(),
                    base_idx: trace.base_idx(),
                    verdicts,
                    true_count,
                    false_count,
                });
            }
            Ok(EvalCoreReport {
                past_horizon: plan.past().to_string(),
                future_horizon: plan.future().to_string(),
                traces: trace_reports,
            })
        }
    }
}

fn global_cauchy_bound_iter(phi: &crv_core::BoolNRA) -> ExactRat {
    let mut bound = ExactRat::one();
    let mut stack = vec![phi];
    while let Some(node) = stack.pop() {
        match node {
            crv_core::BoolNRA::Guard(_) => {}
            crv_core::BoolNRA::Atom { poly, .. } => {
                let candidate = poly.cauchy_bound();
                if bound.lt_rat(&candidate) {
                    bound = candidate;
                }
            }
            crv_core::BoolNRA::Neg(inner) => stack.push(inner),
            crv_core::BoolNRA::Conj(lhs, rhs) | crv_core::BoolNRA::Disj(lhs, rhs) => {
                stack.push(rhs);
                stack.push(lhs);
            }
        }
    }
    bound
}

fn uniform_cauchy_grid(bound: &ExactRat, cells: u32) -> Vec<(ExactRat, ExactRat)> {
    let lo = bound.neg();
    let span = bound.sub(&lo);
    let m = ExactRat::from_i64(i64::from(cells));
    let step = span.div_checked(&m).expect("grid_cells >= 1");
    (0..cells)
        .map(|k| {
            let a = if k == 0 {
                lo.clone_rat()
            } else {
                lo.add(&step.mul(&ExactRat::from_i64(i64::from(k))))
            };
            let b = if k + 1 == cells {
                bound.clone_rat()
            } else {
                lo.add(&step.mul(&ExactRat::from_i64(i64::from(k + 1))))
            };
            (a, b)
        })
        .collect()
}

fn filter_mode_str(mode: NraFilterMode) -> &'static str {
    match mode {
        NraFilterMode::Auto => "auto",
        NraFilterMode::Software => "software",
        NraFilterMode::CpuSim => "cpu-sim",
        NraFilterMode::CudaHw => "cuda-hw",
    }
}

fn finish_dispatcher_nra_report(
    mode: NraFilterMode,
    min_batch: usize,
    verdicts: Vec<bool>,
    breakdown: crv_cuda::NraFilterProfileBreakdown,
) -> NraFilterReport {
    let stats = breakdown.stats;
    let (backend, fallback_triggered, fallback_reason) = match stats.target {
        crv_cuda::ExecutionTarget::CpuSim => ("cpu-sim".to_string(), false, None),
        crv_cuda::ExecutionTarget::CudaHardware => ("cuda-hw".to_string(), false, None),
        crv_cuda::ExecutionTarget::CpuFallback(reason) => {
            ("cpu-fallback".to_string(), true, Some(format!("{reason:?}")))
        }
    };
    let true_count = verdicts.iter().filter(|&&b| b).count();
    let false_count = verdicts.len() - true_count;
    let gpu_phase_timings = stats.phase_timings.map(|pt| NraGpuPhaseTimingsReport {
        h2d_ms: pt.h2d_ms,
        kernel_ms: pt.kernel_ms,
        d2h_ms: pt.d2h_ms,
    });
    NraFilterReport {
        mode: filter_mode_str(mode).to_string(),
        backend,
        grid_cells: stats.grid_cells,
        min_batch,
        total_formulas: stats.total_formulas,
        definite_true_count: stats.definite_true_count,
        definite_false_count: stats.definite_false_count,
        unknown_fallback_count: stats.unknown_fallback_count,
        fallback_triggered,
        fallback_reason,
        verdicts,
        true_count,
        false_count,
        marshal_ns: Some(breakdown.marshal_ns),
        ffi_ns: Some(breakdown.ffi_ns),
        fallback_ns: Some(breakdown.fallback_ns),
        total_ns: Some(breakdown.total_ns),
        gpu_phase_timings,
    }
}

pub fn filter_nra_batch_str(
    raw: &str,
    mode: NraFilterMode,
    grid_cells_override: Option<u32>,
    min_batch: usize,
) -> Result<NraFilterReport, String> {
    let batch_spec = parse_nra_filter_batch_str(raw)?;
    if let Some(0) = batch_spec.grid_cells {
        return Err("`grid_cells` in NRA filter batch must be at least 1".to_string());
    }
    let grid_cells = grid_cells_override
        .or(batch_spec.grid_cells)
        .unwrap_or(crv_core::DEFAULT_NRA_FILTER_GRID_CELLS as u32);
    if grid_cells == 0 {
        return Err("`--grid-cells` must be at least 1".to_string());
    }
    let formulas = batch_spec.to_bool_nras()?;
    match mode {
        NraFilterMode::Software => {
            let t0 = std::time::Instant::now();
            let mut raw_verdicts = Vec::with_capacity(formulas.len());
            for phi in &formulas {
                let bound = global_cauchy_bound_iter(phi);
                let grid = uniform_cauchy_grid(&bound, grid_cells);
                let v = crv_core::filter_bool_nra_software(phi, &grid)
                    .map_err(|e| format!("software NRA filter failed: {e}"))?;
                raw_verdicts.push(v);
            }
            let definite_true_count = raw_verdicts
                .iter()
                .filter(|&&v| v == crv_core::NraFilterVerdict::DefiniteTrue)
                .count();
            let definite_false_count = raw_verdicts
                .iter()
                .filter(|&&v| v == crv_core::NraFilterVerdict::DefiniteFalse)
                .count();
            let unknown_fallback_count =
                raw_verdicts.len() - definite_true_count - definite_false_count;
            let verdicts = crv_core::resolve_nra_batch_with_fallback(&formulas, &raw_verdicts)
                .map_err(|e| format!("software NRA fallback failed: {e}"))?;
            let elapsed_ns = t0.elapsed().as_nanos();
            let true_count = verdicts.iter().filter(|&&b| b).count();
            let false_count = verdicts.len() - true_count;
            Ok(NraFilterReport {
                mode: "software".to_string(),
                backend: "software".to_string(),
                grid_cells,
                min_batch,
                total_formulas: formulas.len(),
                definite_true_count,
                definite_false_count,
                unknown_fallback_count,
                fallback_triggered: false,
                fallback_reason: None,
                verdicts,
                true_count,
                false_count,
                marshal_ns: None,
                ffi_ns: None,
                fallback_ns: None,
                total_ns: Some(elapsed_ns),
                gpu_phase_timings: None,
            })
        }
        NraFilterMode::CpuSim => {
            let disp = AdaptiveDispatcher::new(CpuSimBackend::default(), min_batch);
            let (verdicts, breakdown) = disp
                .eval_nra_filter_batch_profiled(&formulas, grid_cells)
                .map_err(|e| format!("NRA filter dispatcher error: {e:?}"))?;
            Ok(finish_dispatcher_nra_report(
                mode, min_batch, verdicts, breakdown,
            ))
        }
        NraFilterMode::CudaHw => {
            if !crv_cuda_ffi::cuda_hardware_available() {
                return Err("CUDA hardware is unavailable for `--mode cuda-hw`".to_string());
            }
            let disp = AdaptiveDispatcher::new(
                CudaHardwareBackend::new(GpuBoundsMode::BinarySearch),
                min_batch,
            );
            let (verdicts, breakdown) = disp
                .eval_nra_filter_batch_profiled(&formulas, grid_cells)
                .map_err(|e| format!("CUDA hardware NRA filter error: {e:?}"))?;
            Ok(finish_dispatcher_nra_report(
                mode, min_batch, verdicts, breakdown,
            ))
        }
        NraFilterMode::Auto => {
            let disp = AdaptiveDispatcher::new(CudaHardwareBackend::default(), min_batch);
            let (verdicts, breakdown) = disp
                .eval_nra_filter_batch_profiled(&formulas, grid_cells)
                .map_err(|e| format!("NRA filter dispatcher error: {e:?}"))?;
            Ok(finish_dispatcher_nra_report(
                mode, min_batch, verdicts, breakdown,
            ))
        }
    }
}

pub fn filter_nra_batch_file(
    batch_path: &Path,
    mode: NraFilterMode,
    grid_cells_override: Option<u32>,
    min_batch: usize,
) -> Result<NraFilterReport, String> {
    let raw = fs::read_to_string(batch_path)
        .map_err(|e| format!("failed to read `{}`: {e}", batch_path.display()))?;
    filter_nra_batch_str(&raw, mode, grid_cells_override, min_batch)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RealSqlRqcMode {
    Auto,
    Lra,
    Nra,
}

#[derive(Debug, Clone, Serialize)]
pub struct SqlTraceVerdicts {
    pub path: String,
    pub base_idx: usize,
    pub arith_tier: String,
    pub plan_mode: String,
    pub threads: usize,
    pub load_ns: u128,
    pub query_ns: u128,
    pub total_ns: u128,
    pub verdicts: Vec<bool>,
    pub true_count: usize,
    pub false_count: usize,
    pub sql_text: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct EvalSqlReport {
    pub backend_kind: String,
    pub sep_tp: bool,
    pub plan_mode: String,
    pub threads: usize,
    pub past_only: bool,
    pub event_guarded_adom: bool,
    pub past_horizon: Option<String>,
    pub future_horizon: Option<String>,
    pub duckdb_version: String,
    pub preview_sql: Option<String>,
    pub traces: Vec<SqlTraceVerdicts>,
}

fn sql_plan_mode_str(mode: crv_sql::SqlPlanMode) -> &'static str {
    match mode {
        crv_sql::SqlPlanMode::Reference => "reference",
        crv_sql::SqlPlanMode::Optimized => "optimized",
    }
}

fn sql_arith_tier_str(tier: crv_sql::SqlArithTier) -> &'static str {
    match tier {
        crv_sql::SqlArithTier::ScaledHugeInt => "scaled_hugeint",
        crv_sql::SqlArithTier::ExactBigArith => "exact_big_arith",
    }
}

pub fn eval_sql_files(
    policy_path: &Path,
    trace_paths: &[&Path],
    env_specs: &[RationalSpec],
    rqc_mode: RealSqlRqcMode,
    plan_mode: crv_sql::SqlPlanMode,
    sep_tp: bool,
    threads: usize,
    print_sql: bool,
) -> Result<EvalSqlReport, String> {
    if trace_paths.is_empty() {
        return Err("at least one --trace file is required".to_string());
    }
    if threads == 0 {
        return Err("`--threads` must be at least 1".to_string());
    }
    if sep_tp && rqc_mode == RealSqlRqcMode::Auto {
        return Err("`--sep-tp` is only supported with `--rqc lra` or `--rqc nra`".to_string());
    }

    let formula = load_core_formula(policy_path)?;
    let mut env = Vec::with_capacity(env_specs.len());
    for item in env_specs {
        env.push(item.to_exact_rat()?);
    }

    let prog = match rqc_mode {
        RealSqlRqcMode::Auto => crv_sql::compile_real(&formula, &env)
            .map_err(|e| e.to_string())?
            .ok_or_else(|| {
                "formula outside CrvBlock7.compileReal default fragment; use `--rqc lra` or `--rqc nra` if preconditions hold".to_string()
            })?,
        RealSqlRqcMode::Lra => crv_sql::lra_sql(sep_tp, &formula, &env).map_err(|e| e.to_string())?,
        RealSqlRqcMode::Nra => crv_sql::nra_sql(sep_tp, &formula, &env).map_err(|e| e.to_string())?,
    };

    let mut engine = crv_sql::DuckDbEngine::new_in_memory(threads).map_err(|e| e.to_string())?;
    let duckdb_version = engine.duckdb_version().map_err(|e| e.to_string())?;
    let preview_sql = if print_sql {
        Some(prog.preview_sql(plan_mode))
    } else {
        None
    };

    let mut trace_reports = Vec::with_capacity(trace_paths.len());
    for trace_path in trace_paths {
        let raw_trace = fs::read_to_string(trace_path)
            .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
        let trace = parse_core_trace_str(&raw_trace)?;
        let (verdicts, stats) = engine
            .eval_real_trace(&prog, &trace, plan_mode)
            .map_err(|e| e.to_string())?;
        let true_count = verdicts.iter().filter(|&&v| v).count();
        let false_count = verdicts.len() - true_count;
        trace_reports.push(SqlTraceVerdicts {
            path: trace_path.display().to_string(),
            base_idx: trace.base_idx(),
            arith_tier: sql_arith_tier_str(stats.arith_tier).to_string(),
            plan_mode: sql_plan_mode_str(stats.plan_mode).to_string(),
            threads: stats.threads,
            load_ns: stats.load_ns,
            query_ns: stats.query_ns,
            total_ns: stats.total_ns,
            verdicts,
            true_count,
            false_count,
            sql_text: if print_sql {
                Some(stats.sql_text)
            } else {
                None
            },
        });
    }

    Ok(EvalSqlReport {
        backend_kind: prog.backend_kind().to_string(),
        sep_tp: prog.sep_tp(),
        plan_mode: sql_plan_mode_str(plan_mode).to_string(),
        threads,
        past_only: prog.is_past_only(),
        event_guarded_adom: prog.event_guarded_adom(),
        past_horizon: prog.past_horizon().map(|h| h.to_string()),
        future_horizon: prog.future_horizon().map(|h| h.to_string()),
        duckdb_version,
        preview_sql,
        traces: trace_reports,
    })
}

pub fn eval_lia_sql_files(
    policy_path: &Path,
    trace_paths: &[&Path],
    env: &[crv_core::ExactInt],
    plan_mode: crv_sql::SqlPlanMode,
    sep_tp: bool,
    threads: usize,
    print_sql: bool,
) -> Result<EvalSqlReport, String> {
    if trace_paths.is_empty() {
        return Err("at least one --trace file is required".to_string());
    }
    if threads == 0 {
        return Err("`--threads` must be at least 1".to_string());
    }

    let formula = load_lia_formula(policy_path)?;
    let prog = if sep_tp {
        crv_sql::lia_sql(true, &formula, env).map_err(|e| e.to_string())?
    } else {
        crv_sql::compile_int(&formula, env)
            .map_err(|e| e.to_string())?
            .ok_or_else(|| {
                "formula outside CrvBlock7.compileInt default fragment".to_string()
            })?
    };

    let mut engine = crv_sql::DuckDbEngine::new_in_memory(threads).map_err(|e| e.to_string())?;
    let duckdb_version = engine.duckdb_version().map_err(|e| e.to_string())?;
    let preview_sql = if print_sql {
        Some(prog.preview_sql(plan_mode))
    } else {
        None
    };

    let mut trace_reports = Vec::with_capacity(trace_paths.len());
    for trace_path in trace_paths {
        let raw_trace = fs::read_to_string(trace_path)
            .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
        let trace = parse_int_trace_str(&raw_trace)?;
        let (verdicts, stats) = engine
            .eval_int_trace(&prog, &trace, plan_mode)
            .map_err(|e| e.to_string())?;
        let true_count = verdicts.iter().filter(|&&v| v).count();
        let false_count = verdicts.len() - true_count;
        trace_reports.push(SqlTraceVerdicts {
            path: trace_path.display().to_string(),
            base_idx: trace.base_idx(),
            arith_tier: sql_arith_tier_str(stats.arith_tier).to_string(),
            plan_mode: sql_plan_mode_str(stats.plan_mode).to_string(),
            threads: stats.threads,
            load_ns: stats.load_ns,
            query_ns: stats.query_ns,
            total_ns: stats.total_ns,
            verdicts,
            true_count,
            false_count,
            sql_text: if print_sql {
                Some(stats.sql_text)
            } else {
                None
            },
        });
    }

    Ok(EvalSqlReport {
        backend_kind: "lia".to_string(),
        sep_tp: prog.sep_tp(),
        plan_mode: sql_plan_mode_str(plan_mode).to_string(),
        threads,
        past_only: prog.is_past_only(),
        event_guarded_adom: prog.event_guarded_adom(),
        past_horizon: prog.past_horizon().map(|h| h.to_string()),
        future_horizon: prog.future_horizon().map(|h| h.to_string()),
        duckdb_version,
        preview_sql,
        traces: trace_reports,
    })
}
