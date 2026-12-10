#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process;

use crv_bench::generators::try_gen_helly_batch;
use crv_bench::provenance::{
    collect_provenance, try_alloc_vec, write_csv_with_provenance, write_json_pretty,
};
use crv_bench::z3_oracle::{
    Z3Status, core_formula_to_smt_queries_batch, parse_core_formula_spec_iter, run_z3_queries,
};
use crv_cli::schema::{CoreFormulaSpec, parse_core_trace_str};
use crv_core::iter_json::IterJsonValue;
use crv_core::{CoreFormula, ExactRat, Interval, RightBound, compile_lra, try_eval_plan_trace};
use crv_smt_baseline::gpu_cpu_eval::{
    CsrCpuConfig, Suite2GpuConfig, Suite2GpuMode, run_bench_csr_cpu, run_bench_suite2_gpu,
};
use crv_smt_baseline::metrics::{MetricsRecorder, MonitorMetrics};
use crv_smt_baseline::paper_eval::{
    Rq2Config, Rq3Config, Rq4Config, run_bench_rq2_with_bin, run_bench_rq3_with_bin,
    run_bench_rq4_with_bin, run_rq2_mem_cell, run_rq3_mem_cell, run_rq4_rss_cell,
};
use crv_smt_baseline::suite2::{cmd_gen_dataset, run_suite2_parity};
use crv_smt_baseline::{IncrementalZ3Monitor, Z3BaselineConfig, Z3Logic, Z3Mode};

#[derive(Debug)]
struct ManifestFile {
    policies: Vec<ManifestPolicy>,
}

#[derive(Debug)]
struct ManifestPolicy {
    id: String,
    engine: String,
    policy_path: String,
    micro_traces: Vec<ManifestTrace>,
}

#[derive(Debug)]
struct ManifestTrace {
    trace_path: String,
    expected_verdicts: Option<Vec<bool>>,
}

fn parse_manifest_file_iter(raw: &str) -> Result<ManifestFile, String> {
    let root = IterJsonValue::parse_unique(raw, "ManifestFile")?;
    let pols_arr = root
        .get("policies")
        .and_then(|v| v.as_array())
        .ok_or_else(|| "parse manifest: missing `policies` array".to_string())?;
    let mut policies = Vec::with_capacity(pols_arr.len());
    for pol_val in pols_arr {
        let id = pol_val
            .get("id")
            .and_then(|v| v.as_str())
            .ok_or_else(|| "parse manifest: policy missing string `id`".to_string())?
            .to_string();
        let engine = pol_val
            .get("engine")
            .and_then(|v| v.as_str())
            .ok_or_else(|| "parse manifest: policy missing string `engine`".to_string())?
            .to_string();
        let policy_path = pol_val
            .get("policy_path")
            .and_then(|v| v.as_str())
            .ok_or_else(|| "parse manifest: policy missing string `policy_path`".to_string())?
            .to_string();
        let micro_arr = pol_val
            .get("micro_traces")
            .and_then(|v| v.as_array())
            .ok_or_else(|| "parse manifest: policy missing `micro_traces` array".to_string())?;
        let mut micro_traces = Vec::with_capacity(micro_arr.len());
        for tr_val in micro_arr {
            let trace_path = tr_val
                .get("trace_path")
                .and_then(|v| v.as_str())
                .ok_or_else(|| "parse manifest: trace missing string `trace_path`".to_string())?
                .to_string();
            let expected_verdicts = match tr_val.get("expected_verdicts") {
                None | Some(IterJsonValue::Null) => None,
                Some(arr_v) => {
                    let arr = arr_v.as_array().ok_or_else(|| {
                        "parse manifest: `expected_verdicts` must be array".to_string()
                    })?;
                    let mut out = Vec::with_capacity(arr.len());
                    for item in arr {
                        let b = item.as_bool().ok_or_else(|| {
                            "parse manifest: `expected_verdicts` element must be bool".to_string()
                        })?;
                        out.push(b);
                    }
                    Some(out)
                }
            };
            micro_traces.push(ManifestTrace {
                trace_path,
                expected_verdicts,
            });
        }
        policies.push(ManifestPolicy {
            id,
            engine,
            policy_path,
            micro_traces,
        });
    }
    Ok(ManifestFile { policies })
}

fn has_nested_or_negated_quantifier(f: &CoreFormula) -> bool {
    match f {
        CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => false,
        CoreFormula::ExR(inner) => has_any_ex_r(inner) || contains_neg_or_temporal(inner),
        CoreFormula::Neg(p)
        | CoreFormula::Prev(_, p)
        | CoreFormula::Once(_, p)
        | CoreFormula::Next(_, p)
        | CoreFormula::Eventually(_, p)
        | CoreFormula::ExAdom(p) => has_any_ex_r(p),
        CoreFormula::Conj(p, q)
        | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q)
        | CoreFormula::Until(_, p, q) => has_any_ex_r(p) || has_any_ex_r(q),
    }
}

fn has_any_ex_r(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(cur) = stack.pop() {
        match cur {
            CoreFormula::ExR(_) => return true,
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExAdom(p) => stack.push(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => {
                stack.push(q);
                stack.push(p);
            }
        }
    }
    false
}

fn contains_neg_or_temporal(f: &CoreFormula) -> bool {
    let mut stack = vec![f];
    while let Some(cur) = stack.pop() {
        match cur {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
            CoreFormula::Neg(_)
            | CoreFormula::Prev(_, _)
            | CoreFormula::Once(_, _)
            | CoreFormula::Since(_, _, _)
            | CoreFormula::Next(_, _)
            | CoreFormula::Eventually(_, _)
            | CoreFormula::Until(_, _, _) => return true,
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                stack.push(q);
                stack.push(p);
            }
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => stack.push(p),
        }
    }
    false
}

fn parse_mode(raw: &str) -> Result<Z3Mode, String> {
    match raw.to_ascii_lowercase().as_str() {
        "qf" | "inc-qf" | "z3-inc-qf" => Ok(Z3Mode::IncQf),
        "qe" | "inc-qe" | "z3-inc-qe" => Ok(Z3Mode::IncQe),
        _ => Err(format!("invalid --mode `{raw}` (expected `qf` or `qe`)")),
    }
}

fn config_for_mode(mode: Z3Mode, rebuild_factor: usize, timeout_ms: u32) -> Z3BaselineConfig {
    let logic = match mode {
        Z3Mode::IncQf => Z3Logic::QfLra,
        Z3Mode::IncQe => Z3Logic::Lra,
    };
    Z3BaselineConfig {
        mode,
        logic,
        rebuild_factor,
        min_rebuild_cap: 64,
        timeout_ms,
    }
}

fn cmd_parity(args: &[String]) -> Result<(), String> {
    let mut manifest_path = PathBuf::from("../benchmarks/policies/manifest.json");
    if !manifest_path.exists() {
        manifest_path = PathBuf::from("benchmarks/policies/manifest.json");
    }
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" => {
                i += 1;
                manifest_path = PathBuf::from(args.get(i).ok_or("--manifest requires a path")?);
            }
            other => return Err(format!("unknown parity flag `{other}`")),
        }
        i += 1;
    }

    let bench_root = manifest_path
        .parent()
        .and_then(|p| p.parent())
        .ok_or_else(|| format!("cannot resolve benchmark root from `{}`", manifest_path.display()))?;
    let raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("read `{}`: {e}", manifest_path.display()))?;
    let manifest: ManifestFile = parse_manifest_file_iter(&raw)?;
    if manifest.policies.is_empty() {
        return Err("manifest contains 0 policies".to_string());
    }

    let mut total_cases = 0usize;
    let mut total_points = 0usize;
    let mut total_mismatches = 0usize;

    let core_policies: Vec<&ManifestPolicy> =
        manifest.policies.iter().filter(|p| p.engine == "core").collect();
    if core_policies.is_empty() {
        return Err("manifest contains 0 core policies".to_string());
    }

    for pol in core_policies {
        if pol.micro_traces.is_empty() {
            return Err(format!("policy `{}` contains 0 micro_traces", pol.id));
        }
        let p_path = bench_root.join(&pol.policy_path);
        let p_raw = fs::read_to_string(&p_path)
            .map_err(|e| format!("read `{}`: {e}", p_path.display()))?;
        let spec: CoreFormulaSpec = parse_core_formula_spec_iter(&p_raw)
            .map_err(|e| format!("parse `{}`: {e}", p_path.display()))?;
        let formula = spec.to_core_formula()?;
        let plan = compile_lra(&formula).map_err(|e| format!("compile `{}`: {e:?}", pol.id))?;
        let mode = if has_nested_or_negated_quantifier(&formula) {
            Z3Mode::IncQe
        } else {
            Z3Mode::IncQf
        };

        for tr_spec in &pol.micro_traces {
            let t_path = bench_root.join(&tr_spec.trace_path);
            let t_raw = fs::read_to_string(&t_path)
                .map_err(|e| format!("read `{}`: {e}", t_path.display()))?;
            let trace = parse_core_trace_str(&t_raw)?;
            let mut monitor = IncrementalZ3Monitor::new(config_for_mode(mode, 2, 1000));
            let queries = core_formula_to_smt_queries_batch(&formula, &trace, &[])?;
            let oracle_res = run_z3_queries(&queries, 1000)?;
            let core_vs = try_eval_plan_trace(&plan, &trace, &[])
                .map_err(|e| format!("eval `{}`: {e:?}", pol.id))?;
            if core_vs.is_empty() {
                return Err(format!(
                    "empty trace `{}` in policy `{}`",
                    tr_spec.trace_path, pol.id
                ));
            }
            let inc_vs = monitor.try_eval_core_trace(&formula, &trace, &[])?;
            if oracle_res.len() != core_vs.len() || inc_vs.len() != core_vs.len() {
                return Err(format!(
                    "verdict count mismatch on `{}` / `{}`: core={}, inc={}, oracle={}",
                    pol.id,
                    tr_spec.trace_path,
                    core_vs.len(),
                    inc_vs.len(),
                    oracle_res.len()
                ));
            }
            if let Some(exp) = &tr_spec.expected_verdicts {
                if exp.len() != core_vs.len() {
                    return Err(format!(
                        "expected_verdicts length mismatch on `{}` / `{}`: expected {}, got {}",
                        pol.id,
                        tr_spec.trace_path,
                        exp.len(),
                        core_vs.len()
                    ));
                }
            }

            for idx in 0..core_vs.len() {
                let core_v = core_vs[idx];
                let inc_v = inc_vs[idx].as_bool();
                let oracle_v = match oracle_res[idx] {
                    Z3Status::Sat => Some(true),
                    Z3Status::Unsat => Some(false),
                    Z3Status::Unknown | Z3Status::Timeout => None,
                };
                total_points += 1;
                if inc_v != Some(core_v) || oracle_v != Some(core_v) {
                    total_mismatches += 1;
                    eprintln!(
                        "MISMATCH policy={} trace={} idx={} core={} inc={:?} oracle={:?}",
                        pol.id, tr_spec.trace_path, idx, core_v, inc_v, oracle_v
                    );
                }
                if let Some(exp) = &tr_spec.expected_verdicts {
                    if core_v != exp[idx] {
                        total_mismatches += 1;
                    }
                }
            }
            total_cases += 1;
        }
    }

    if total_cases == 0 || total_points == 0 {
        return Err(format!(
            "parity check evaluated 0 cases/points (cases={total_cases}, points={total_points})"
        ));
    }

    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "cases": total_cases,
            "points": total_points,
            "parity_mismatch": total_mismatches,
        }))
        .map_err(|e| e.to_string())?
    );
    if total_mismatches > 0 {
        return Err(format!("parity gate failed with {total_mismatches} mismatches"));
    }
    Ok(())
}

fn emit_metrics(out_path: Option<&Path>, rows: &[MonitorMetrics], seed: u64) -> Result<(), String> {
    if let Some(path) = out_path {
        let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
        if ext.eq_ignore_ascii_case("csv") {
            let repo_root = Path::new("..");
            let prov = collect_provenance(
                if repo_root.join(".git").exists() {
                    repo_root
                } else {
                    Path::new(".")
                },
                "release",
                seed,
                std::env::args().collect(),
            );
            let csv_rows: Vec<Vec<String>> = rows.iter().map(MonitorMetrics::to_csv_row).collect();
            write_csv_with_provenance(path, &prov, &MonitorMetrics::csv_header(), &csv_rows)?;
        } else {
            write_json_pretty(path, &rows)?;
        }
    }
    println!(
        "{}",
        serde_json::to_string_pretty(&rows).map_err(|e| e.to_string())?
    );
    Ok(())
}

fn cmd_bench_window(args: &[String]) -> Result<(), String> {
    let mut mode = Z3Mode::IncQf;
    let mut window_size = 100usize;
    let mut events = 500usize;
    let mut rebuild_factor = 2usize;
    let mut timeout_ms = 1000u32;
    let mut out_path: Option<PathBuf> = None;
    let seed = 42u64;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                i += 1;
                mode = parse_mode(args.get(i).ok_or("--mode requires value")?)?;
            }
            "--window" => {
                i += 1;
                window_size = args
                    .get(i)
                    .ok_or("--window requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --window: {e}"))?;
            }
            "--events" => {
                i += 1;
                events = args
                    .get(i)
                    .ok_or("--events requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --events: {e}"))?;
            }
            "--rebuild-factor" => {
                i += 1;
                rebuild_factor = args
                    .get(i)
                    .ok_or("--rebuild-factor requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --rebuild-factor: {e}"))?;
            }
            "--timeout-ms" => {
                i += 1;
                timeout_ms = args
                    .get(i)
                    .ok_or("--timeout-ms requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --timeout-ms: {e}"))?;
            }
            "--out" => {
                i += 1;
                out_path = Some(PathBuf::from(args.get(i).ok_or("--out requires path")?));
            }
            other => return Err(format!("unknown bench-window flag `{other}`")),
        }
        i += 1;
    }

    if window_size == 0 || events == 0 || rebuild_factor == 0 || timeout_ms == 0 {
        return Err(
            "bench-window --window, --events, --rebuild-factor, and --timeout-ms must all be > 0"
                .to_string(),
        );
    }
    i64::try_from(events)
        .map_err(|_| format!("bench-window --events ({events}) overflows i64"))?;
    i64::try_from(window_size)
        .map_err(|_| format!("bench-window --window ({window_size}) overflows i64"))?;

    let cfg = config_for_mode(mode, rebuild_factor, timeout_ms);
    cfg.validate(events)?;

    let (_seg, stream, _qs) = try_gen_helly_batch(seed, events, 1, window_size)?;
    let span = window_size.saturating_sub(1) as i128;
    let horizon = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i128(span)),
        left_open: false,
        right_open: false,
    };
    let mut monitor = IncrementalZ3Monitor::try_new(cfg)?;
    for (idx, ev) in stream.iter().enumerate() {
        let ts = ExactRat::from_i64(idx as i64);
        let _ = monitor.step_helly_event(ts, &horizon, ev)?;
    }
    let m = monitor.metrics_snapshot("helly_1d_window", window_size);
    emit_metrics(out_path.as_deref(), &[m], seed)
}

fn cmd_bench_multitenant(args: &[String]) -> Result<(), String> {
    let mut tenants = 1000usize;
    let mut events_per_tenant = 5usize;
    let mut window_size = 64usize;
    let mut mode = Z3Mode::IncQf;
    let mut rebuild_factor = 2usize;
    let mut timeout_ms = 1000u32;
    let mut out_path: Option<PathBuf> = None;
    let seed = 42u64;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--tenants" => {
                i += 1;
                tenants = args
                    .get(i)
                    .ok_or("--tenants requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --tenants: {e}"))?;
            }
            "--events" => {
                i += 1;
                events_per_tenant = args
                    .get(i)
                    .ok_or("--events requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --events: {e}"))?;
            }
            "--window" => {
                i += 1;
                window_size = args
                    .get(i)
                    .ok_or("--window requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --window: {e}"))?;
            }
            "--mode" => {
                i += 1;
                mode = parse_mode(args.get(i).ok_or("--mode requires value")?)?;
            }
            "--rebuild-factor" => {
                i += 1;
                rebuild_factor = args
                    .get(i)
                    .ok_or("--rebuild-factor requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --rebuild-factor: {e}"))?;
            }
            "--timeout-ms" => {
                i += 1;
                timeout_ms = args
                    .get(i)
                    .ok_or("--timeout-ms requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --timeout-ms: {e}"))?;
            }
            "--out" => {
                i += 1;
                out_path = Some(PathBuf::from(args.get(i).ok_or("--out requires path")?));
            }
            other => return Err(format!("unknown bench-multitenant flag `{other}`")),
        }
        i += 1;
    }

    if tenants == 0
        || events_per_tenant == 0
        || window_size == 0
        || rebuild_factor == 0
        || timeout_ms == 0
    {
        return Err(
            "bench-multitenant --tenants, --events, --window, --rebuild-factor, and --timeout-ms must all be > 0"
                .to_string(),
        );
    }
    let _total_events = tenants.checked_mul(events_per_tenant).ok_or_else(|| {
        format!("bench-multitenant tenants ({tenants}) * events ({events_per_tenant}) overflows usize")
    })?;
    i64::try_from(events_per_tenant)
        .map_err(|_| format!("bench-multitenant --events ({events_per_tenant}) overflows i64"))?;
    i64::try_from(window_size)
        .map_err(|_| format!("bench-multitenant --window ({window_size}) overflows i64"))?;

    let cfg = config_for_mode(mode, rebuild_factor, timeout_ms);
    cfg.validate(events_per_tenant)?;
    let (_seg, stream, _qs) = try_gen_helly_batch(seed, events_per_tenant, 1, window_size)?;
    let span = window_size.saturating_sub(1) as i128;
    let horizon = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i128(span)),
        left_open: false,
        right_open: false,
    };

    let mut monitors =
        try_alloc_vec::<IncrementalZ3Monitor>(tenants, "bench_multitenant.monitors")?;
    for _ in 0..tenants {
        monitors.push(IncrementalZ3Monitor::try_new(cfg)?);
    }
    for (idx, ev) in stream.iter().enumerate() {
        let ts = ExactRat::from_i64(idx as i64);
        for mon in &mut monitors {
            let _ = mon.step_helly_event(ts.clone(), &horizon, ev)?;
        }
    }

    let mut agg = MetricsRecorder::default();
    for mon in &monitors {
        agg.merge(mon.recorder());
    }
    let summary = agg.finalize(
        format!("multitenant_{tenants}"),
        window_size,
        cfg.mode.label(),
        cfg.rebuild_factor,
    );
    emit_metrics(out_path.as_deref(), &[summary], seed)
}

fn max_past_window_slots(f: &CoreFormula, ts: &[ExactRat]) -> usize {
    match f.horizon().past {
        None => ts.len(),
        Some(past_h) => {
            let mut lo = 0usize;
            let mut max_w = 0usize;
            for hi in 0..ts.len() {
                while lo < hi && past_h.lt_rat(&ts[hi].sub(&ts[lo])) {
                    lo += 1;
                }
                max_w = max_w.max(hi - lo + 1);
            }
            max_w
        }
    }
}

fn cmd_eval_policy(args: &[String]) -> Result<(), String> {
    let mut policy_path: Option<PathBuf> = None;
    let mut trace_path: Option<PathBuf> = None;
    let mut mode_opt: Option<Z3Mode> = None;
    let mut timeout_ms = 1000u32;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--policy" => {
                i += 1;
                policy_path = Some(PathBuf::from(args.get(i).ok_or("--policy requires path")?));
            }
            "--trace" => {
                i += 1;
                trace_path = Some(PathBuf::from(args.get(i).ok_or("--trace requires path")?));
            }
            "--mode" => {
                i += 1;
                mode_opt = Some(parse_mode(args.get(i).ok_or("--mode requires value")?)?);
            }
            "--timeout-ms" => {
                i += 1;
                timeout_ms = args
                    .get(i)
                    .ok_or("--timeout-ms requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --timeout-ms: {e}"))?;
            }
            other => return Err(format!("unknown eval-policy flag `{other}`")),
        }
        i += 1;
    }

    if timeout_ms == 0 {
        return Err("eval-policy --timeout-ms must be > 0".to_string());
    }
    let p_path = policy_path.ok_or("--policy is required")?;
    let t_path = trace_path.ok_or("--trace is required")?;
    let spec: CoreFormulaSpec = parse_core_formula_spec_iter(
        &fs::read_to_string(&p_path).map_err(|e| format!("read `{}`: {e}", p_path.display()))?,
    )
    .map_err(|e| format!("parse policy: {e}"))?;
    let formula = spec.to_core_formula()?;
    let needs_qe = has_nested_or_negated_quantifier(&formula);
    let mode = match mode_opt {
        Some(Z3Mode::IncQf) if needs_qe => {
            return Err(
                "formula contains non-Skolemizable ExR quantifiers (under Neg/Disj/Temporal/nesting); use --mode qe or omit --mode"
                    .to_string(),
            );
        }
        Some(m) => m,
        None => {
            if needs_qe {
                Z3Mode::IncQe
            } else {
                Z3Mode::IncQf
            }
        }
    };
    let trace = parse_core_trace_str(
        &fs::read_to_string(&t_path).map_err(|e| format!("read `{}`: {e}", t_path.display()))?,
    )?;

    let mut monitor = IncrementalZ3Monitor::new(config_for_mode(mode, 2, timeout_ms));
    let verdicts = monitor.try_eval_core_trace(&formula, &trace, &[])?;
    let window_size = max_past_window_slots(&formula, trace.ts());
    let metrics = monitor.metrics_snapshot(p_path.display().to_string(), window_size);
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "verdicts": verdicts,
            "metrics": metrics,
        }))
        .map_err(|e| e.to_string())?
    );
    Ok(())
}

fn parse_usize_list(raw: &str) -> Result<Vec<usize>, String> {
    raw.split(',')
        .filter(|s| !s.trim().is_empty())
        .map(|s| s.trim().parse::<usize>().map_err(|e| format!("invalid usize `{s}`: {e}")))
        .collect()
}

fn cmd_suite2_parity(args: &[String]) -> Result<(), String> {
    let mut manifest_path = PathBuf::from("../benchmarks/policies/suite2/manifest.json");
    if !manifest_path.exists() {
        manifest_path = PathBuf::from("benchmarks/policies/suite2/manifest.json");
    }
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" => {
                i += 1;
                manifest_path = PathBuf::from(args.get(i).ok_or("--manifest requires a path")?);
            }
            other => return Err(format!("unknown suite2-parity flag `{other}`")),
        }
        i += 1;
    }
    let (cases, points, parity_mismatch) = run_suite2_parity(&manifest_path)?;
    if cases == 0 || points == 0 {
        return Err(format!(
            "suite2-parity evaluated 0 cases/points (cases={cases}, points={points})"
        ));
    }
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "cases": cases,
            "points": points,
            "parity_mismatch": parity_mismatch,
        }))
        .map_err(|e| e.to_string())?
    );
    if parity_mismatch > 0 {
        return Err(format!("suite2-parity failed with {parity_mismatch} mismatches"));
    }
    Ok(())
}

fn cmd_gen_dataset_cli(args: &[String]) -> Result<(), String> {
    let mut out_dir: Option<PathBuf> = None;
    let mut seed = 42u64;
    let mut n = 200usize;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out-dir" => {
                i += 1;
                out_dir = Some(PathBuf::from(args.get(i).ok_or("--out-dir requires path")?));
            }
            "--seed" => {
                i += 1;
                seed = args
                    .get(i)
                    .ok_or("--seed requires u64")?
                    .parse()
                    .map_err(|e| format!("invalid --seed: {e}"))?;
            }
            "--n" => {
                i += 1;
                n = args
                    .get(i)
                    .ok_or("--n requires usize")?
                    .parse()
                    .map_err(|e| format!("invalid --n: {e}"))?;
            }
            other => return Err(format!("unknown gen-dataset flag `{other}`")),
        }
        i += 1;
    }
    if n == 0 {
        return Err("gen-dataset --n must be > 0".to_string());
    }
    let dir = out_dir.ok_or("--out-dir is required")?;
    cmd_gen_dataset(&dir, seed, n)
}

fn cmd_bench_rq2(args: &[String]) -> Result<(), String> {
    let mut cfg = Rq2Config {
        windows: vec![10, 50, 100, 500],
        events: 600,
        tail_events: 2000,
        timeout_ms: 100,
        rebuild_factor: 2,
    };
    let mut out_dir = PathBuf::from("../benchmarks/results/paper_pilot");
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--windows" => {
                i += 1;
                cfg.windows = parse_usize_list(args.get(i).ok_or("--windows requires list")?)?;
            }
            "--events" => {
                i += 1;
                cfg.events = args.get(i).ok_or("--events requires value")?.parse().map_err(|e| format!("invalid --events: {e}"))?;
            }
            "--tail-events" => {
                i += 1;
                cfg.tail_events = args.get(i).ok_or("--tail-events requires value")?.parse().map_err(|e| format!("invalid --tail-events: {e}"))?;
            }
            "--timeout-ms" => {
                i += 1;
                cfg.timeout_ms = args.get(i).ok_or("--timeout-ms requires value")?.parse().map_err(|e| format!("invalid --timeout-ms: {e}"))?;
            }
            "--rebuild-factor" => {
                i += 1;
                cfg.rebuild_factor = args.get(i).ok_or("--rebuild-factor requires value")?.parse().map_err(|e| format!("invalid --rebuild-factor: {e}"))?;
            }
            "--out-dir" => {
                i += 1;
                out_dir = PathBuf::from(args.get(i).ok_or("--out-dir requires path")?);
            }
            other => return Err(format!("unknown bench-rq2 flag `{other}`")),
        }
        i += 1;
    }
    if cfg.windows.is_empty() || cfg.windows.contains(&0) {
        return Err("--windows must be non-empty and all > 0".to_string());
    }
    if cfg.events == 0 || cfg.tail_events == 0 || cfg.timeout_ms == 0 || cfg.rebuild_factor == 0 {
        return Err("--events, --tail-events, --timeout-ms, and --rebuild-factor must all be > 0".to_string());
    }
    config_for_mode(Z3Mode::IncQf, cfg.rebuild_factor, cfg.timeout_ms)
        .validate(cfg.events.max(cfg.tail_events))?;
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    run_bench_rq2_with_bin(&cfg, &out_dir, Some(&exe))
}

fn cmd_rq2_mem_cell(args: &[String]) -> Result<(), String> {
    let mut workload: Option<String> = None;
    let mut engine: Option<String> = None;
    let mut window: Option<usize> = None;
    let mut events: Option<usize> = None;
    let mut timeout_ms = 100u32;
    let mut rebuild_factor = 2usize;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--workload" => {
                i += 1;
                workload = Some(
                    args.get(i)
                        .ok_or("--workload requires Q-FX|Q-CALIB")?
                        .clone(),
                );
            }
            "--engine" => {
                i += 1;
                engine = Some(
                    args.get(i)
                        .ok_or("--engine requires agentic-rv|Z3-Inc-QF|Z3-Inc-QE")?
                        .clone(),
                );
            }
            "--window" => {
                i += 1;
                window = Some(
                    args.get(i)
                        .ok_or("--window requires value")?
                        .parse()
                        .map_err(|e| format!("invalid --window: {e}"))?,
                );
            }
            "--events" => {
                i += 1;
                events = Some(
                    args.get(i)
                        .ok_or("--events requires value")?
                        .parse()
                        .map_err(|e| format!("invalid --events: {e}"))?,
                );
            }
            "--timeout-ms" => {
                i += 1;
                timeout_ms = args
                    .get(i)
                    .ok_or("--timeout-ms requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --timeout-ms: {e}"))?;
            }
            "--rebuild-factor" => {
                i += 1;
                rebuild_factor = args
                    .get(i)
                    .ok_or("--rebuild-factor requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --rebuild-factor: {e}"))?;
            }
            other => return Err(format!("unknown rq2-mem-cell flag `{other}`")),
        }
        i += 1;
    }
    let workload = workload.ok_or("rq2-mem-cell requires --workload")?;
    let engine = engine.ok_or("rq2-mem-cell requires --engine")?;
    let window = window.ok_or("rq2-mem-cell requires --window")?;
    let events = events.ok_or("rq2-mem-cell requires --events")?;
    if window == 0 || events == 0 || timeout_ms == 0 || rebuild_factor == 0 {
        return Err(
            "rq2-mem-cell --window, --events, --timeout-ms, and --rebuild-factor must all be > 0"
                .to_string(),
        );
    }
    config_for_mode(Z3Mode::IncQf, rebuild_factor, timeout_ms).validate(events)?;
    let res = run_rq2_mem_cell(&workload, &engine, window, events, timeout_ms, rebuild_factor)?;
    println!("{}", res.to_json_string());
    Ok(())
}

fn cmd_bench_rq3(args: &[String]) -> Result<(), String> {
    let mut cfg = Rq3Config {
        tenants: vec![100, 500, 1000],
        events_per_tenant: 10,
        z3_max_tenants: 1000,
        long_n: 100_000,
        cuda_hw: false,
    };
    let mut out_dir = PathBuf::from("../benchmarks/results/paper_pilot");
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--tenants" => {
                i += 1;
                cfg.tenants = parse_usize_list(args.get(i).ok_or("--tenants requires list")?)?;
            }
            "--events-per-tenant" => {
                i += 1;
                cfg.events_per_tenant = args.get(i).ok_or("--events-per-tenant requires value")?.parse().map_err(|e| format!("invalid --events-per-tenant: {e}"))?;
            }
            "--z3-max-tenants" => {
                i += 1;
                cfg.z3_max_tenants = args.get(i).ok_or("--z3-max-tenants requires value")?.parse().map_err(|e| format!("invalid --z3-max-tenants: {e}"))?;
            }
            "--long-n" => {
                i += 1;
                cfg.long_n = args.get(i).ok_or("--long-n requires value")?.parse().map_err(|e| format!("invalid --long-n: {e}"))?;
            }
            "--cuda-mode" => {
                i += 1;
                let m = args.get(i).ok_or("--cuda-mode requires sim|hw")?;
                cfg.cuda_hw = match m.as_str() {
                    "sim" => false,
                    "hw" => true,
                    _ => return Err(format!("invalid --cuda-mode `{m}`")),
                };
            }
            "--out-dir" => {
                i += 1;
                out_dir = PathBuf::from(args.get(i).ok_or("--out-dir requires path")?);
            }
            other => return Err(format!("unknown bench-rq3 flag `{other}`")),
        }
        i += 1;
    }
    if cfg.tenants.is_empty() || cfg.tenants.contains(&0) {
        return Err("--tenants must be non-empty and all > 0".to_string());
    }
    if cfg.events_per_tenant == 0 || cfg.long_n == 0 {
        return Err("--events-per-tenant and --long-n must be > 0".to_string());
    }
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    run_bench_rq3_with_bin(&cfg, &out_dir, Some(&exe))
}

fn cmd_rq3_mem_cell(args: &[String]) -> Result<(), String> {
    let mut engine: Option<String> = None;
    let mut tenants: Option<usize> = None;
    let mut events_per_tenant: Option<usize> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--engine" => {
                i += 1;
                engine = Some(
                    args.get(i)
                        .ok_or("--engine requires agentic-rv-csr|z3-since")?
                        .clone(),
                );
            }
            "--tenants" => {
                i += 1;
                tenants = Some(
                    args.get(i)
                        .ok_or("--tenants requires value")?
                        .parse()
                        .map_err(|e| format!("invalid --tenants: {e}"))?,
                );
            }
            "--events-per-tenant" => {
                i += 1;
                events_per_tenant = Some(
                    args.get(i)
                        .ok_or("--events-per-tenant requires value")?
                        .parse()
                        .map_err(|e| format!("invalid --events-per-tenant: {e}"))?,
                );
            }
            other => return Err(format!("unknown rq3-mem-cell flag `{other}`")),
        }
        i += 1;
    }
    let engine = engine.ok_or("rq3-mem-cell requires --engine")?;
    let tenants = tenants.ok_or("rq3-mem-cell requires --tenants")?;
    let events_per_tenant =
        events_per_tenant.ok_or("rq3-mem-cell requires --events-per-tenant")?;
    if tenants == 0 || events_per_tenant == 0 {
        return Err("rq3-mem-cell --tenants and --events-per-tenant must be > 0".to_string());
    }
    let res = run_rq3_mem_cell(&engine, tenants, events_per_tenant)?;
    println!("{}", res.to_json_string());
    Ok(())
}

fn cmd_bench_rq4(args: &[String]) -> Result<(), String> {
    let mut cfg = Rq4Config {
        events: 50_000,
        rss_events: 200_000,
        rss_checkpoints: 40,
    };
    let mut out_dir = PathBuf::from("../benchmarks/results/paper_pilot");
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--events" => {
                i += 1;
                cfg.events = args.get(i).ok_or("--events requires value")?.parse().map_err(|e| format!("invalid --events: {e}"))?;
            }
            "--rss-events" => {
                i += 1;
                cfg.rss_events = args.get(i).ok_or("--rss-events requires value")?.parse().map_err(|e| format!("invalid --rss-events: {e}"))?;
            }
            "--rss-checkpoints" => {
                i += 1;
                cfg.rss_checkpoints = args.get(i).ok_or("--rss-checkpoints requires value")?.parse().map_err(|e| format!("invalid --rss-checkpoints: {e}"))?;
            }
            "--out-dir" => {
                i += 1;
                out_dir = PathBuf::from(args.get(i).ok_or("--out-dir requires path")?);
            }
            other => return Err(format!("unknown bench-rq4 flag `{other}`")),
        }
        i += 1;
    }
    let max_ck = cfg.rss_events.min(500_000);
    if cfg.events == 0 || cfg.rss_events == 0 || cfg.rss_checkpoints == 0 || cfg.rss_checkpoints > max_ck {
        return Err(format!(
            "bench-rq4 requires --events > 0 and 1 <= --rss-checkpoints <= --rss-events.min(500_000) (got rss_checkpoints={}, rss_events={}, max={max_ck})",
            cfg.rss_checkpoints, cfg.rss_events
        ));
    }
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    run_bench_rq4_with_bin(&cfg, &out_dir, Some(&exe))
}

fn cmd_rq4_rss_cell(args: &[String]) -> Result<(), String> {
    let mut variant: Option<String> = None;
    let mut rss_events: Option<usize> = None;
    let mut rss_checkpoints: Option<usize> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--variant" => {
                i += 1;
                variant = Some(
                    args.get(i)
                        .ok_or("--variant requires window_buffer_evict|no_evict_baseline")?
                        .clone(),
                );
            }
            "--rss-events" => {
                i += 1;
                rss_events = Some(
                    args.get(i)
                        .ok_or("--rss-events requires value")?
                        .parse()
                        .map_err(|e| format!("invalid --rss-events: {e}"))?,
                );
            }
            "--rss-checkpoints" => {
                i += 1;
                rss_checkpoints = Some(
                    args.get(i)
                        .ok_or("--rss-checkpoints requires value")?
                        .parse()
                        .map_err(|e| format!("invalid --rss-checkpoints: {e}"))?,
                );
            }
            other => return Err(format!("unknown rq4-rss-cell flag `{other}`")),
        }
        i += 1;
    }
    let variant = variant.ok_or("rq4-rss-cell requires --variant")?;
    let rss_events = rss_events.ok_or("rq4-rss-cell requires --rss-events")?;
    let rss_checkpoints = rss_checkpoints.ok_or("rq4-rss-cell requires --rss-checkpoints")?;
    let max_ck = rss_events.min(500_000);
    if rss_events == 0 || rss_checkpoints == 0 || rss_checkpoints > max_ck {
        return Err(format!(
            "rq4-rss-cell requires 1 <= --rss-checkpoints <= --rss-events.min(500_000) (got rss_checkpoints={rss_checkpoints}, rss_events={rss_events}, max={max_ck})"
        ));
    }
    let res = run_rq4_rss_cell(&variant, rss_events, rss_checkpoints)?;
    println!("{}", res.to_json_string());
    Ok(())
}

fn parse_nkw_configs(raw: &str) -> Result<Vec<(usize, usize, usize)>, String> {
    let items: Vec<(usize, usize, usize)> = raw
        .split(',')
        .filter(|s| !s.trim().is_empty())
        .map(|item| {
            let parts: Vec<&str> = item.trim().split(':').collect();
            if parts.len() != 3 {
                return Err(format!("invalid N:K:W config `{item}`"));
            }
            Ok((
                parts[0].parse::<usize>().map_err(|e| format!("N: {e}"))?,
                parts[1].parse::<usize>().map_err(|e| format!("K: {e}"))?,
                parts[2].parse::<usize>().map_err(|e| format!("W: {e}"))?,
            ))
        })
        .collect::<Result<Vec<_>, String>>()?;
    if items.is_empty() {
        return Err("--configs must contain at least one N:K:W entry".to_string());
    }
    Ok(items)
}

fn parse_nk_configs(raw: &str) -> Result<Vec<(usize, usize)>, String> {
    let items: Vec<(usize, usize)> = raw
        .split(',')
        .filter(|s| !s.trim().is_empty())
        .map(|item| {
            let parts: Vec<&str> = item.trim().split(':').collect();
            if parts.len() != 2 {
                return Err(format!("invalid N:K config `{item}`"));
            }
            Ok((
                parts[0].parse::<usize>().map_err(|e| format!("N: {e}"))?,
                parts[1].parse::<usize>().map_err(|e| format!("K: {e}"))?,
            ))
        })
        .collect::<Result<Vec<_>, String>>()?;
    if items.is_empty() {
        return Err("--configs must contain at least one N:K entry".to_string());
    }
    Ok(items)
}

fn cmd_bench_suite2_gpu(args: &[String]) -> Result<(), String> {
    let mut cfg = Suite2GpuConfig::default();
    let mut out_dir = PathBuf::from("../benchmarks/results/suite2_gpu");
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                i += 1;
                let m = args.get(i).ok_or("--mode requires cpu|cuda-hw")?;
                cfg.mode = match m.as_str() {
                    "cpu" => Suite2GpuMode::CpuSim,
                    "cuda-hw" => Suite2GpuMode::CudaHw,
                    _ => return Err(format!("invalid --mode `{m}` (expected cpu or cuda-hw)")),
                };
            }
            "--threads" => {
                i += 1;
                cfg.threads = args
                    .get(i)
                    .ok_or("--threads requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --threads: {e}"))?;
            }
            "--configs" => {
                i += 1;
                cfg.configs = parse_nkw_configs(args.get(i).ok_or("--configs requires N:K:W,...")?)?;
            }
            "--out-dir" => {
                i += 1;
                out_dir = PathBuf::from(args.get(i).ok_or("--out-dir requires path")?);
            }
            other => return Err(format!("unknown bench-suite2-gpu flag `{other}`")),
        }
        i += 1;
    }
    if cfg.threads == 0 || cfg.configs.is_empty() || cfg.configs.iter().any(|&(n, k, w)| n == 0 || k == 0 || w == 0) {
        return Err("--threads and all N:K:W config dimensions must be > 0".to_string());
    }
    run_bench_suite2_gpu(&cfg, &out_dir)
}

fn cmd_bench_csr_cpu(args: &[String]) -> Result<(), String> {
    let mut cfg = CsrCpuConfig::default();
    let mut out_dir = PathBuf::from("../benchmarks/results/local_cpu");
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                cfg.threads = args
                    .get(i)
                    .ok_or("--threads requires value")?
                    .parse()
                    .map_err(|e| format!("invalid --threads: {e}"))?;
            }
            "--configs" => {
                i += 1;
                cfg.configs = parse_nk_configs(args.get(i).ok_or("--configs requires N:K,...")?)?;
            }
            "--out-dir" => {
                i += 1;
                out_dir = PathBuf::from(args.get(i).ok_or("--out-dir requires path")?);
            }
            other => return Err(format!("unknown bench-csr-cpu flag `{other}`")),
        }
        i += 1;
    }
    if cfg.threads == 0 || cfg.configs.is_empty() || cfg.configs.iter().any(|&(n, k)| n == 0 || k == 0) {
        return Err("--threads and all N:K config dimensions must be > 0".to_string());
    }
    run_bench_csr_cpu(&cfg, &out_dir)
}

fn print_usage() {
    println!(
        "usage: crv-smt-baseline <subcommand> [args]\n\
         \n\
         Subcommands:\n\
         \x20 parity [--manifest <path>]\n\
         \x20 suite2-parity [--manifest <path>]\n\
         \x20 gen-dataset --out-dir <dir> [--seed 42] [--n 200]\n\
         \x20 bench-window [--mode qf|qe] [--window <n>] [--events <n>] [--rebuild-factor <k>] [--timeout-ms <ms>] [--out <csv|json>]\n\
         \x20 bench-multitenant [--tenants <n>] [--events <n>] [--window <n>] [--mode qf|qe] [--rebuild-factor <k>] [--timeout-ms <ms>] [--out <csv|json>]\n\
         \x20 eval-policy --policy <path> --trace <path> [--mode qf|qe] [--timeout-ms <ms>]\n\
         \x20 bench-rq2 [--windows <list>] [--events <n>] [--tail-events <n>] [--timeout-ms <ms>] [--rebuild-factor <k>] [--out-dir <dir>]\n\
         \x20 rq2-mem-cell --workload <Q-FX|Q-CALIB> --engine <agentic-rv|Z3-Inc-QF|Z3-Inc-QE> --window <n> --events <n> [--timeout-ms <ms>] [--rebuild-factor <k>]\n\
         \x20 bench-rq3 [--tenants <list>] [--events-per-tenant <n>] [--z3-max-tenants <n>] [--long-n <n>] [--cuda-mode sim|hw] [--out-dir <dir>]\n\
         \x20 rq3-mem-cell --engine <agentic-rv-csr|z3-since> --tenants <n> --events-per-tenant <n>\n\
         \x20 bench-rq4 [--events <n>] [--rss-events <n>] [--rss-checkpoints <k>] [--out-dir <dir>]\n\
         \x20 rq4-rss-cell --variant <window_buffer_evict|no_evict_baseline> --rss-events <n> --rss-checkpoints <k>\n\
         \x20 bench-suite2-gpu [--mode cpu|cuda-hw] [--threads <t>] [--configs <N:K:W,...>] [--out-dir <dir>]\n\
         \x20 bench-csr-cpu [--threads <t>] [--configs <N:K,...>] [--out-dir <dir>]"
    );
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if matches!(
        args.first().map(String::as_str),
        Some("--help" | "-h" | "help")
    ) {
        print_usage();
        return;
    }
    let res = match args.first().map(String::as_str) {
        Some("parity") => cmd_parity(&args[1..]),
        Some("suite2-parity") => cmd_suite2_parity(&args[1..]),
        Some("gen-dataset") => cmd_gen_dataset_cli(&args[1..]),
        Some("bench-window") => cmd_bench_window(&args[1..]),
        Some("bench-multitenant") => cmd_bench_multitenant(&args[1..]),
        Some("eval-policy") => cmd_eval_policy(&args[1..]),
        Some("bench-rq2") => cmd_bench_rq2(&args[1..]),
        Some("rq2-mem-cell") => cmd_rq2_mem_cell(&args[1..]),
        Some("bench-rq3") => cmd_bench_rq3(&args[1..]),
        Some("rq3-mem-cell") => cmd_rq3_mem_cell(&args[1..]),
        Some("bench-rq4") => cmd_bench_rq4(&args[1..]),
        Some("rq4-rss-cell") => cmd_rq4_rss_cell(&args[1..]),
        Some("bench-suite2-gpu") => cmd_bench_suite2_gpu(&args[1..]),
        Some("bench-csr-cpu") => cmd_bench_csr_cpu(&args[1..]),
        _ => {
            print_usage();
            Err("expected valid subcommand".to_string())
        }
    };
    if let Err(err) = res {
        eprintln!("error: {err}");
        process::exit(1);
    }
}
