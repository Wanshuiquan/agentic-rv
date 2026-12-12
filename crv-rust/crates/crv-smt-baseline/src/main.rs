#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process;

use crv_bench::claim12::{ManifestPolicy, load_core_formula, load_core_trace, load_manifest_file};
use crv_bench::generators::try_gen_helly_batch;
use crv_bench::provenance::{
    collect_provenance, try_alloc_vec, write_csv_with_provenance, write_json_pretty,
};
use crv_bench::z3_oracle::{Z3Status, core_formula_to_smt_queries_batch, run_z3_queries};
use crv_core::{CoreFormula, ExactRat, Interval, RightBound, compile_lra, try_eval_plan_trace};
use crv_smt_baseline::gpu_cpu_eval::{
    CsrCpuConfig, Suite2GpuConfig, Suite2GpuMode, run_bench_csr_cpu, run_bench_suite2_gpu,
};
use crv_smt_baseline::metrics::{MetricsRecorder, MonitorMetrics};
use crv_smt_baseline::nra_eval::{
    BenchNraConfig, BenchQeCompareConfig, run_bench_nra, run_bench_qe_compare, run_nra_parity,
};
use crv_smt_baseline::paper_eval::{
    Rq2Config, Rq3Config, Rq4Config, run_bench_rq2_with_bin, run_bench_rq3_with_bin,
    run_bench_rq4_with_bin, run_rq2_mem_cell, run_rq3_mem_cell, run_rq4_rss_cell,
};
use crv_smt_baseline::suite2::{
    cmd_gen_dataset, has_nested_or_negated_quantifier, run_suite2_parity,
};
use crv_smt_baseline::{IncrementalZ3Monitor, Z3BaselineConfig, Z3Logic, Z3Mode};

struct ArgParser<'a> {
    cmd: &'static str,
    args: &'a [String],
    idx: usize,
}

impl<'a> ArgParser<'a> {
    fn new(cmd: &'static str, args: &'a [String]) -> Self {
        Self { cmd, args, idx: 0 }
    }

    fn next_flag(&mut self) -> Option<&'a str> {
        let s = self.args.get(self.idx)?;
        self.idx += 1;
        Some(s.as_str())
    }

    fn next_val(&mut self, flag: &str, what: &str) -> Result<&'a str, String> {
        let v = self
            .args
            .get(self.idx)
            .ok_or_else(|| format!("{flag} requires {what}"))?;
        self.idx += 1;
        Ok(v.as_str())
    }

    fn path(&mut self, flag: &str) -> Result<PathBuf, String> {
        Ok(PathBuf::from(self.next_val(flag, "path")?))
    }

    fn string(&mut self, flag: &str, what: &str) -> Result<String, String> {
        Ok(self.next_val(flag, what)?.to_string())
    }

    fn parse<T: std::str::FromStr>(&mut self, flag: &str) -> Result<T, String>
    where
        T::Err: std::fmt::Display,
    {
        self.next_val(flag, "value")?
            .parse::<T>()
            .map_err(|e| format!("invalid {flag}: {e}"))
    }

    fn unknown(&self, flag: &str) -> String {
        format!("unknown {} flag `{flag}`", self.cmd)
    }
}

fn require_pos(name: &str, val: usize) -> Result<usize, String> {
    if val == 0 {
        return Err(format!("{name} must be > 0"));
    }
    Ok(val)
}

fn require_pos_i64(name: &str, val: usize) -> Result<usize, String> {
    require_pos(name, val)?;
    i64::try_from(val).map_err(|_| format!("{name} ({val}) overflows i64"))?;
    Ok(val)
}

fn validate_rq4_rss(ctx: &str, rss_events: usize, rss_checkpoints: usize) -> Result<(), String> {
    require_pos_i64(&format!("{ctx} --rss-events"), rss_events)?;
    let max_ck = rss_events.min(500_000);
    if rss_checkpoints == 0 || rss_checkpoints > max_ck {
        return Err(format!(
            "{ctx} requires 1 <= --rss-checkpoints <= --rss-events.min(500_000) (got rss_checkpoints={rss_checkpoints}, rss_events={rss_events}, max={max_ck})"
        ));
    }
    Ok(())
}

fn helly_horizon(window_size: usize) -> Interval {
    Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i128(window_size.saturating_sub(1) as i128)),
        left_open: false,
        right_open: false,
    }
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

fn default_manifest_path(rel: &str) -> PathBuf {
    let p = PathBuf::from(format!("../benchmarks/policies/{rel}"));
    if p.exists() {
        p
    } else {
        PathBuf::from(format!("benchmarks/policies/{rel}"))
    }
}

fn parse_manifest_flag(cmd: &'static str, args: &[String], default_rel: &str) -> Result<PathBuf, String> {
    let mut manifest_path = default_manifest_path(default_rel);
    let mut p = ArgParser::new(cmd, args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--manifest" => manifest_path = p.path(flag)?,
            other => return Err(p.unknown(other)),
        }
    }
    Ok(manifest_path)
}

fn print_parity_summary(
    label: &str,
    cases: usize,
    points: usize,
    mismatches: usize,
) -> Result<(), String> {
    if cases == 0 || points == 0 {
        return Err(format!(
            "{label} evaluated 0 cases/points (cases={cases}, points={points})"
        ));
    }
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "cases": cases,
            "points": points,
            "parity_mismatch": mismatches,
        }))
        .map_err(|e| e.to_string())?
    );
    if mismatches > 0 {
        return Err(format!("{label} failed with {mismatches} mismatches"));
    }
    Ok(())
}

fn cmd_parity(args: &[String]) -> Result<(), String> {
    let manifest_path = parse_manifest_flag("parity", args, "manifest.json")?;
    let bench_root = manifest_path
        .parent()
        .and_then(|p| p.parent())
        .ok_or_else(|| format!("cannot resolve benchmark root from `{}`", manifest_path.display()))?;
    let manifest = load_manifest_file(&manifest_path)?;
    let core_policies: Vec<&ManifestPolicy> =
        manifest.policies.iter().filter(|p| p.engine == "core").collect();
    if core_policies.is_empty() {
        return Err("manifest contains 0 core policies".to_string());
    }

    let mut total_cases = 0usize;
    let mut total_points = 0usize;
    let mut total_mismatches = 0usize;

    for pol in core_policies {
        if pol.micro_traces.is_empty() {
            return Err(format!("policy `{}` contains 0 micro_traces", pol.id));
        }
        let formula = load_core_formula(&bench_root.join(&pol.policy_path))?;
        let plan = compile_lra(&formula).map_err(|e| format!("compile `{}`: {e:?}", pol.id))?;
        let mode = if has_nested_or_negated_quantifier(&formula) {
            Z3Mode::IncQe
        } else {
            Z3Mode::IncQf
        };

        for tr_spec in &pol.micro_traces {
            let trace = load_core_trace(&bench_root.join(&tr_spec.trace_path))?;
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

    print_parity_summary("parity", total_cases, total_points, total_mismatches)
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

    let mut p = ArgParser::new("bench-window", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--mode" => mode = parse_mode(p.next_val(flag, "value")?)?,
            "--window" => window_size = p.parse(flag)?,
            "--events" => events = p.parse(flag)?,
            "--rebuild-factor" => rebuild_factor = p.parse(flag)?,
            "--timeout-ms" => timeout_ms = p.parse(flag)?,
            "--out" => out_path = Some(p.path(flag)?),
            other => return Err(p.unknown(other)),
        }
    }

    require_pos_i64("bench-window --window", window_size)?;
    require_pos_i64("bench-window --events", events)?;
    require_pos("bench-window --rebuild-factor", rebuild_factor)?;
    require_pos("bench-window --timeout-ms", timeout_ms as usize)?;

    let cfg = config_for_mode(mode, rebuild_factor, timeout_ms);
    cfg.validate(events)?;

    let (_seg, stream, _qs) = try_gen_helly_batch(seed, events, 1, window_size)?;
    let horizon = helly_horizon(window_size);
    let mut monitor = IncrementalZ3Monitor::try_new(cfg)?;
    for (idx, ev) in stream.iter().enumerate() {
        let _ = monitor.step_helly_event(ExactRat::from_i64(idx as i64), &horizon, ev)?;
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

    let mut p = ArgParser::new("bench-multitenant", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--tenants" => tenants = p.parse(flag)?,
            "--events" => events_per_tenant = p.parse(flag)?,
            "--window" => window_size = p.parse(flag)?,
            "--mode" => mode = parse_mode(p.next_val(flag, "value")?)?,
            "--rebuild-factor" => rebuild_factor = p.parse(flag)?,
            "--timeout-ms" => timeout_ms = p.parse(flag)?,
            "--out" => out_path = Some(p.path(flag)?),
            other => return Err(p.unknown(other)),
        }
    }

    require_pos_i64("bench-multitenant --tenants", tenants)?;
    require_pos_i64("bench-multitenant --events", events_per_tenant)?;
    require_pos_i64("bench-multitenant --window", window_size)?;
    require_pos("bench-multitenant --rebuild-factor", rebuild_factor)?;
    require_pos("bench-multitenant --timeout-ms", timeout_ms as usize)?;
    tenants.checked_mul(events_per_tenant).ok_or_else(|| {
        format!("bench-multitenant tenants ({tenants}) * events ({events_per_tenant}) overflows usize")
    })?;

    let cfg = config_for_mode(mode, rebuild_factor, timeout_ms);
    cfg.validate(events_per_tenant)?;
    let (_seg, stream, _qs) = try_gen_helly_batch(seed, events_per_tenant, 1, window_size)?;
    let horizon = helly_horizon(window_size);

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

    let mut p = ArgParser::new("eval-policy", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--policy" => policy_path = Some(p.path(flag)?),
            "--trace" => trace_path = Some(p.path(flag)?),
            "--mode" => mode_opt = Some(parse_mode(p.next_val(flag, "value")?)?),
            "--timeout-ms" => timeout_ms = p.parse(flag)?,
            other => return Err(p.unknown(other)),
        }
    }

    require_pos("eval-policy --timeout-ms", timeout_ms as usize)?;
    let p_path = policy_path.ok_or("--policy is required")?;
    let t_path = trace_path.ok_or("--trace is required")?;
    let formula = load_core_formula(&p_path)?;
    let needs_qe = has_nested_or_negated_quantifier(&formula);
    let mode = match mode_opt {
        Some(Z3Mode::IncQf) if needs_qe => {
            return Err(
                "formula contains non-Skolemizable ExR quantifiers (under Neg/Disj/Temporal/nesting); use --mode qe or omit --mode"
                    .to_string(),
            );
        }
        Some(m) => m,
        None if needs_qe => Z3Mode::IncQe,
        None => Z3Mode::IncQf,
    };
    let trace = load_core_trace(&t_path)?;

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

fn parse_config_tuples<T>(
    raw: &str,
    arity: usize,
    kind: &str,
    map: impl Fn(&[usize]) -> T,
) -> Result<Vec<T>, String> {
    let items: Vec<T> = raw
        .split(',')
        .filter(|s| !s.trim().is_empty())
        .map(|item| {
            let parts: Vec<&str> = item.trim().split(':').collect();
            if parts.len() != arity {
                return Err(format!("invalid {kind} config `{item}`"));
            }
            let nums = parts
                .iter()
                .map(|p| p.parse::<usize>().map_err(|e| format!("{kind} `{item}`: {e}")))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(map(&nums))
        })
        .collect::<Result<Vec<_>, _>>()?;
    if items.is_empty() {
        return Err(format!("--configs must contain at least one {kind} entry"));
    }
    Ok(items)
}

fn cmd_suite2_parity(args: &[String]) -> Result<(), String> {
    let manifest_path = parse_manifest_flag("suite2-parity", args, "suite2/manifest.json")?;
    let (cases, points, parity_mismatch) = run_suite2_parity(&manifest_path)?;
    print_parity_summary("suite2-parity", cases, points, parity_mismatch)
}

fn cmd_gen_dataset_cli(args: &[String]) -> Result<(), String> {
    let mut out_dir: Option<PathBuf> = None;
    let mut seed = 42u64;
    let mut n = 200usize;
    let mut p = ArgParser::new("gen-dataset", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--out-dir" => out_dir = Some(p.path(flag)?),
            "--seed" => seed = p.parse(flag)?,
            "--n" => n = p.parse(flag)?,
            other => return Err(p.unknown(other)),
        }
    }
    require_pos("gen-dataset --n", n)?;
    n.checked_mul(128)
        .ok_or_else(|| format!("gen-dataset --n ({n}) overflows byte size"))?;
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
    let mut p = ArgParser::new("bench-rq2", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--windows" => cfg.windows = parse_usize_list(p.next_val(flag, "list")?)?,
            "--events" => cfg.events = p.parse(flag)?,
            "--tail-events" => cfg.tail_events = p.parse(flag)?,
            "--timeout-ms" => cfg.timeout_ms = p.parse(flag)?,
            "--rebuild-factor" => cfg.rebuild_factor = p.parse(flag)?,
            "--out-dir" => out_dir = p.path(flag)?,
            other => return Err(p.unknown(other)),
        }
    }
    if cfg.windows.is_empty() || cfg.windows.contains(&0) {
        return Err("--windows must be non-empty and all > 0".to_string());
    }
    for &w in &cfg.windows {
        require_pos_i64("bench-rq2 --windows", w)?;
    }
    require_pos_i64("bench-rq2 --events", cfg.events)?;
    require_pos_i64("bench-rq2 --tail-events", cfg.tail_events)?;
    require_pos("bench-rq2 --timeout-ms", cfg.timeout_ms as usize)?;
    require_pos("bench-rq2 --rebuild-factor", cfg.rebuild_factor)?;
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
    let mut p = ArgParser::new("rq2-mem-cell", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--workload" => workload = Some(p.string(flag, "Q-FX|Q-CALIB")?),
            "--engine" => engine = Some(p.string(flag, "agentic-rv|Z3-Inc-QF|Z3-Inc-QE")?),
            "--window" => window = Some(p.parse(flag)?),
            "--events" => events = Some(p.parse(flag)?),
            "--timeout-ms" => timeout_ms = p.parse(flag)?,
            "--rebuild-factor" => rebuild_factor = p.parse(flag)?,
            other => return Err(p.unknown(other)),
        }
    }
    let workload = workload.ok_or("rq2-mem-cell requires --workload")?;
    let engine = engine.ok_or("rq2-mem-cell requires --engine")?;
    let window = window.ok_or("rq2-mem-cell requires --window")?;
    let events = events.ok_or("rq2-mem-cell requires --events")?;
    require_pos_i64("rq2-mem-cell --window", window)?;
    require_pos_i64("rq2-mem-cell --events", events)?;
    require_pos("rq2-mem-cell --timeout-ms", timeout_ms as usize)?;
    require_pos("rq2-mem-cell --rebuild-factor", rebuild_factor)?;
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
    let mut p = ArgParser::new("bench-rq3", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--tenants" => cfg.tenants = parse_usize_list(p.next_val(flag, "list")?)?,
            "--events-per-tenant" => cfg.events_per_tenant = p.parse(flag)?,
            "--z3-max-tenants" => cfg.z3_max_tenants = p.parse(flag)?,
            "--long-n" => cfg.long_n = p.parse(flag)?,
            "--cuda-mode" => {
                let m = p.next_val(flag, "sim|hw")?;
                cfg.cuda_hw = match m {
                    "sim" => false,
                    "hw" => true,
                    _ => return Err(format!("invalid --cuda-mode `{m}`")),
                };
            }
            "--out-dir" => out_dir = p.path(flag)?,
            other => return Err(p.unknown(other)),
        }
    }
    if cfg.tenants.is_empty() || cfg.tenants.contains(&0) {
        return Err("--tenants must be non-empty and all > 0".to_string());
    }
    require_pos_i64("bench-rq3 --events-per-tenant", cfg.events_per_tenant)?;
    require_pos_i64("bench-rq3 --long-n", cfg.long_n)?;
    for &t in &cfg.tenants {
        require_pos_i64("bench-rq3 --tenants", t)?;
        t.checked_mul(cfg.events_per_tenant).ok_or_else(|| {
            format!(
                "bench-rq3 tenants ({t}) * events_per_tenant ({}) overflows usize",
                cfg.events_per_tenant
            )
        })?;
    }
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    run_bench_rq3_with_bin(&cfg, &out_dir, Some(&exe))
}

fn cmd_rq3_mem_cell(args: &[String]) -> Result<(), String> {
    let mut engine: Option<String> = None;
    let mut tenants: Option<usize> = None;
    let mut events_per_tenant: Option<usize> = None;
    let mut p = ArgParser::new("rq3-mem-cell", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--engine" => engine = Some(p.string(flag, "agentic-rv-csr|z3-since")?),
            "--tenants" => tenants = Some(p.parse(flag)?),
            "--events-per-tenant" => events_per_tenant = Some(p.parse(flag)?),
            other => return Err(p.unknown(other)),
        }
    }
    let engine = engine.ok_or("rq3-mem-cell requires --engine")?;
    let tenants = tenants.ok_or("rq3-mem-cell requires --tenants")?;
    let events_per_tenant =
        events_per_tenant.ok_or("rq3-mem-cell requires --events-per-tenant")?;
    require_pos_i64("rq3-mem-cell --tenants", tenants)?;
    require_pos_i64("rq3-mem-cell --events-per-tenant", events_per_tenant)?;
    tenants.checked_mul(events_per_tenant).ok_or_else(|| {
        format!("rq3-mem-cell tenants ({tenants}) * events_per_tenant ({events_per_tenant}) overflows usize")
    })?;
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
    let mut p = ArgParser::new("bench-rq4", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--events" => cfg.events = p.parse(flag)?,
            "--rss-events" => cfg.rss_events = p.parse(flag)?,
            "--rss-checkpoints" => cfg.rss_checkpoints = p.parse(flag)?,
            "--out-dir" => out_dir = p.path(flag)?,
            other => return Err(p.unknown(other)),
        }
    }
    require_pos_i64("bench-rq4 --events", cfg.events)?;
    validate_rq4_rss("bench-rq4", cfg.rss_events, cfg.rss_checkpoints)?;
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    run_bench_rq4_with_bin(&cfg, &out_dir, Some(&exe))
}

fn cmd_rq4_rss_cell(args: &[String]) -> Result<(), String> {
    let mut variant: Option<String> = None;
    let mut rss_events: Option<usize> = None;
    let mut rss_checkpoints: Option<usize> = None;
    let mut p = ArgParser::new("rq4-rss-cell", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--variant" => variant = Some(p.string(flag, "window_buffer_evict|no_evict_baseline")?),
            "--rss-events" => rss_events = Some(p.parse(flag)?),
            "--rss-checkpoints" => rss_checkpoints = Some(p.parse(flag)?),
            other => return Err(p.unknown(other)),
        }
    }
    let variant = variant.ok_or("rq4-rss-cell requires --variant")?;
    let rss_events = rss_events.ok_or("rq4-rss-cell requires --rss-events")?;
    let rss_checkpoints = rss_checkpoints.ok_or("rq4-rss-cell requires --rss-checkpoints")?;
    validate_rq4_rss("rq4-rss-cell", rss_events, rss_checkpoints)?;
    let res = run_rq4_rss_cell(&variant, rss_events, rss_checkpoints)?;
    println!("{}", res.to_json_string());
    Ok(())
}

fn cmd_bench_suite2_gpu(args: &[String]) -> Result<(), String> {
    let mut cfg = Suite2GpuConfig::default();
    let mut out_dir = PathBuf::from("../benchmarks/results/suite2_gpu");
    let mut p = ArgParser::new("bench-suite2-gpu", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--mode" => {
                let m = p.next_val(flag, "cpu|cuda-hw")?;
                cfg.mode = match m {
                    "cpu" => Suite2GpuMode::CpuSim,
                    "cuda-hw" => Suite2GpuMode::CudaHw,
                    _ => return Err(format!("invalid --mode `{m}` (expected cpu or cuda-hw)")),
                };
            }
            "--threads" => cfg.threads = p.parse(flag)?,
            "--configs" => {
                cfg.configs =
                    parse_config_tuples(p.next_val(flag, "N:K:W,...")?, 3, "N:K:W", |v| {
                        (v[0], v[1], v[2])
                    })?;
            }
            "--out-dir" => out_dir = p.path(flag)?,
            other => return Err(p.unknown(other)),
        }
    }
    require_pos("bench-suite2-gpu --threads", cfg.threads)?;
    if cfg.configs.is_empty() {
        return Err("--configs must contain at least one N:K:W entry".to_string());
    }
    for &(n, k, w) in &cfg.configs {
        require_pos_i64("bench-suite2-gpu --configs N", n)?;
        require_pos_i64("bench-suite2-gpu --configs K", k)?;
        k.checked_add(1)
            .ok_or_else(|| format!("bench-suite2-gpu --configs K ({k}) + 1 overflows usize"))?;
        require_pos("bench-suite2-gpu --configs W", w)?;
    }
    run_bench_suite2_gpu(&cfg, &out_dir)
}

fn cmd_bench_csr_cpu(args: &[String]) -> Result<(), String> {
    let mut cfg = CsrCpuConfig::default();
    let mut out_dir = PathBuf::from("../benchmarks/results/local_cpu");
    let mut p = ArgParser::new("bench-csr-cpu", args);
    while let Some(flag) = p.next_flag() {
        match flag {
            "--threads" => cfg.threads = p.parse(flag)?,
            "--configs" => {
                cfg.configs =
                    parse_config_tuples(p.next_val(flag, "N:K,...")?, 2, "N:K", |v| (v[0], v[1]))?;
            }
            "--out-dir" => out_dir = p.path(flag)?,
            other => return Err(p.unknown(other)),
        }
    }
    require_pos("bench-csr-cpu --threads", cfg.threads)?;
    if cfg.configs.is_empty() {
        return Err("--configs must contain at least one N:K entry".to_string());
    }
    for &(n, k) in &cfg.configs {
        require_pos_i64("bench-csr-cpu --configs N", n)?;
        require_pos_i64("bench-csr-cpu --configs K", k)?;
    }
    run_bench_csr_cpu(&cfg, &out_dir)
}

fn parse_f64_list(raw: &str) -> Result<Vec<f64>, String> {
    raw.split(',')
        .filter(|s| !s.trim().is_empty())
        .map(|s| s.trim().parse::<f64>().map_err(|e| format!("invalid f64 `{s}`: {e}")))
        .collect()
}

fn cmd_nra_parity(args: &[String]) -> Result<(), String> {
    let mut manifest_path = PathBuf::from("../benchmarks/policies/suite3_nra/manifest.json");
    if !manifest_path.exists() {
        manifest_path = PathBuf::from("benchmarks/policies/suite3_nra/manifest.json");
    }
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest" => {
                i += 1;
                manifest_path = PathBuf::from(args.get(i).ok_or("--manifest requires a path")?);
            }
            other => return Err(format!("unknown nra-parity flag `{other}`")),
        }
        i += 1;
    }
    let (t_cases, t_pts, b_cases, b_forms, parity_mismatch) = run_nra_parity(&manifest_path)?;
    println!(
        "{}",
        serde_json::to_string_pretty(&serde_json::json!({
            "temporal_cases": t_cases,
            "temporal_points": t_pts,
            "batch_cases": b_cases,
            "batch_formulas": b_forms,
            "parity_mismatch": parity_mismatch,
        }))
        .map_err(|e| e.to_string())?
    );
    if parity_mismatch > 0 {
        return Err(format!("nra-parity failed with {parity_mismatch} mismatches"));
    }
    Ok(())
}

fn cmd_bench_nra(args: &[String]) -> Result<(), String> {
    let mut cfg = BenchNraConfig {
        windows: vec![5, 10, 20],
        events: 40,
        threads: 16,
        batches: vec![64, 512, 4096],
        fallback_rates: vec![0.0, 0.05, 0.20],
        cuda_hw: false,
        timeout_ms: 500,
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
            "--threads" => {
                i += 1;
                cfg.threads = args.get(i).ok_or("--threads requires value")?.parse().map_err(|e| format!("invalid --threads: {e}"))?;
            }
            "--batches" => {
                i += 1;
                cfg.batches = parse_usize_list(args.get(i).ok_or("--batches requires list")?)?;
            }
            "--fallback-rates" => {
                i += 1;
                cfg.fallback_rates = parse_f64_list(args.get(i).ok_or("--fallback-rates requires list")?)?;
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
            "--timeout-ms" => {
                i += 1;
                cfg.timeout_ms = args.get(i).ok_or("--timeout-ms requires value")?.parse().map_err(|e| format!("invalid --timeout-ms: {e}"))?;
            }
            "--out-dir" => {
                i += 1;
                out_dir = PathBuf::from(args.get(i).ok_or("--out-dir requires path")?);
            }
            other => return Err(format!("unknown bench-nra flag `{other}`")),
        }
        i += 1;
    }
    run_bench_nra(&cfg, &out_dir)
}

fn cmd_bench_qe_compare(args: &[String]) -> Result<(), String> {
    let mut cfg = BenchQeCompareConfig {
        threads: 16,
        tenants: 64,
        events_per_tenant: 20,
        windows: vec![10, 50, 100],
        cuda_hw: false,
    };
    let mut out_dir = PathBuf::from("../benchmarks/results/paper_pilot");
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                cfg.threads = args.get(i).ok_or("--threads requires value")?.parse().map_err(|e| format!("invalid --threads: {e}"))?;
            }
            "--tenants" => {
                i += 1;
                cfg.tenants = args.get(i).ok_or("--tenants requires value")?.parse().map_err(|e| format!("invalid --tenants: {e}"))?;
            }
            "--events-per-tenant" => {
                i += 1;
                cfg.events_per_tenant = args.get(i).ok_or("--events-per-tenant requires value")?.parse().map_err(|e| format!("invalid --events-per-tenant: {e}"))?;
            }
            "--windows" => {
                i += 1;
                cfg.windows = parse_usize_list(args.get(i).ok_or("--windows requires list")?)?;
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
            other => return Err(format!("unknown bench-qe-compare flag `{other}`")),
        }
        i += 1;
    }
    run_bench_qe_compare(&cfg, &out_dir)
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
         \x20 bench-csr-cpu [--threads <t>] [--configs <N:K,...>] [--out-dir <dir>]\n\
         \x20 nra-parity [--manifest <path>]\n\
         \x20 bench-nra [--windows <list>] [--events <n>] [--batches <list>] [--fallback-rates <list>] [--threads <t>] [--timeout-ms <ms>] [--cuda-mode sim|hw] [--out-dir <dir>]\n\
         \x20 bench-qe-compare [--threads <t>] [--tenants <n>] [--events-per-tenant <n>] [--windows <list>] [--cuda-mode sim|hw] [--out-dir <dir>]"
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
        Some("nra-parity") => cmd_nra_parity(&args[1..]),
        Some("bench-nra") => cmd_bench_nra(&args[1..]),
        Some("bench-qe-compare") => cmd_bench_qe_compare(&args[1..]),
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
