#![forbid(unsafe_code)]

//! Prototype v0.1 CLI library for compile-once LRA verification,
//! parallel/online temporal scans, and Dogwood lifecycle evaluation.

pub mod schema;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use crv_core::{CompileError, ExactRat, compile_lra, eval_plan};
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
    CoreFormulaSpec, DogwoodPolicyFileSpec, IntervalSpec, RationalSpec, parse_core_trace_str,
    parse_dogwood_events_str, parse_temporal_trace_str,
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

pub fn check_policy_file(policy_path: &Path) -> Result<PolicyCheckReport, String> {
    let raw = fs::read_to_string(policy_path)
        .map_err(|e| format!("failed to read `{}`: {e}", policy_path.display()))?;
    let spec: CoreFormulaSpec = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid policy JSON `{}`: {e}", policy_path.display()))?;
    let formula = spec.to_core_formula()?;
    let past_only = formula.is_past_only();
    let event_guarded_adom = formula.event_guarded_adom();
    match compile_lra(&formula) {
        Ok(plan) => Ok(PolicyCheckReport {
            valid: true,
            past_only,
            event_guarded_adom,
            past_horizon: Some(plan.past.to_string()),
            future_horizon: Some(plan.future.to_string()),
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
    let raw_policy = fs::read_to_string(policy_path)
        .map_err(|e| format!("failed to read `{}`: {e}", policy_path.display()))?;
    let spec: CoreFormulaSpec = serde_json::from_str(&raw_policy)
        .map_err(|e| format!("invalid policy JSON `{}`: {e}", policy_path.display()))?;
    let formula = spec.to_core_formula()?;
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
        let mut verdicts = Vec::with_capacity(trace.ts.len());
        let mut true_count = 0usize;
        let mut false_count = 0usize;
        for i in 0..trace.ts.len() {
            let v = eval_plan(&plan, &trace, i, &env);
            if v {
                true_count += 1;
            } else {
                false_count += 1;
            }
            verdicts.push(v);
        }
        trace_reports.push(CoreTraceVerdicts {
            path: trace_path.display().to_string(),
            base_idx: trace.base_idx,
            verdicts,
            true_count,
            false_count,
        });
    }

    Ok(EvalCoreReport {
        past_horizon: plan.past.to_string(),
        future_horizon: plan.future.to_string(),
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
    let interval_spec: IntervalSpec = serde_json::from_str(interval_raw)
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
    let policy: DogwoodPolicyFileSpec = serde_json::from_str(&raw_policy)
        .map_err(|e| format!("invalid Dogwood policy JSON `{}`: {e}", policy_path.display()))?;
    let raw_trace = fs::read_to_string(trace_path)
        .map_err(|e| format!("failed to read `{}`: {e}", trace_path.display()))?;
    let events = parse_dogwood_events_str(&raw_trace)?;

    let converted_leaves: Vec<(String, crv_dogwood::DogwoodFormula)> = policy
        .leaves
        .iter()
        .map(|l| (l.id.clone(), l.formula.to_formula()))
        .collect();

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
    adapter.set_partition_keys(policy.partition_keys.clone());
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
    serde_json::from_str::<Vec<RationalSpec>>(raw).map_err(|e| format!("invalid --env JSON: {e}"))
}

pub fn env_from_strs(items: &[&str]) -> Result<Vec<ExactRat>, String> {
    items
        .iter()
        .map(|s| crate::schema::parse_rational_text(s))
        .collect()
}
