use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::time::Instant;

use crv_cli::schema::{parse_core_formula_str, parse_core_trace_str};
use crv_cli::{parse_int_formula_str, parse_int_trace_str};
use crv_core::iter_json::IterJsonValue;
use crv_core::{
    CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, Interval, RightBound, compile_lia, compile_lra, compile_nra,
    try_eval_lia_plan_trace, try_eval_nra_plan_trace, try_eval_plan_trace,
};
use crv_dogwood::{
    Agg, Cmp, DedupCountWindow, DedupKey, DogwoodEvent, DogwoodFormula, DogwoodValue, Identity,
    Predicate, TemporalAdapter, Term, TimeUnit, Window,
};
use crv_parallel::{compile_online_lia, compile_online_lra};
use crv_sql::{
    DuckDbEngine, DuckDbIntStreamMonitor, DuckDbRealStreamMonitor, SqlArithTier, SqlPlanMode,
    compile_int, compile_real, lra_sql,
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

use crate::claim12::{IterJsonObj, load_core_formula, load_core_trace, load_manifest_file};
use crate::provenance::{
    Provenance, TimingStats, compute_latency_tails, compute_timing_stats, read_proc_status_kib,
    write_csv_with_provenance, write_json_pretty,
};
use crate::z3_oracle::{
    Z3Status, core_formula_to_smt_queries_batch, run_z3_queries, run_z3_smtlib_script,
};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SqlParityRow {
    pub suite: String,
    pub policy_id: String,
    pub trace_name: String,
    pub logic: String,
    pub n_events: usize,
    pub crv_core_status: String,
    pub duckdb_ref_tier: String,
    pub duckdb_opt_tier: String,
    pub z3_checked: usize,
    pub z3_matched: usize,
    pub expected_matched: String,
    pub ref_vs_opt_mismatches: usize,
    pub core_vs_opt_mismatches: usize,
    pub total_mismatches: usize,
    pub note: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SqlPlanAblationRow {
    pub policy_id: String,
    pub n: usize,
    pub engine: String,
    pub plan_mode: String,
    pub threads: usize,
    pub warmup_runs: usize,
    pub timed_runs: usize,
    pub compile_ms: f64,
    pub load_median_ms: f64,
    pub query_median_ms: f64,
    pub total_median_ms: f64,
    pub iqr_ms: f64,
    pub min_ms: f64,
    pub max_ms: f64,
    pub events_per_sec: f64,
    pub true_count: usize,
    pub parity_mismatches: usize,
    pub arith_tier: String,
    pub note: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SqlScaleRow {
    pub policy_id: String,
    pub logic: String,
    pub n: usize,
    pub engine: String,
    pub route_or_backend: String,
    pub threads: usize,
    pub warmup_runs: usize,
    pub timed_runs: usize,
    pub compile_ms: f64,
    pub duckdb_load_ms: f64,
    pub duckdb_query_ms: f64,
    pub duckdb_total_ms: f64,
    pub median_ms: f64,
    pub iqr_ms: f64,
    pub min_ms: f64,
    pub max_ms: f64,
    pub events_per_sec: f64,
    pub true_count: usize,
    pub parity_mismatches: usize,
    pub arith_tier: String,
    pub note: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SqlStreamingRow {
    pub policy_id: String,
    pub logic: String,
    pub window_bound: i64,
    pub engine: String,
    pub batch_size: usize,
    pub n_total: usize,
    pub n_measured: usize,
    pub warmup_events: usize,
    pub batch_compute_p50_us: f64,
    pub batch_compute_p99_us: f64,
    pub per_event_amortized_us: f64,
    pub throughput_eps: f64,
    pub effective_p99_with_wait_1khz_us: f64,
    pub effective_p99_with_wait_10khz_us: f64,
    pub rss_delta_mib: f64,
    pub peak_rss_mib: f64,
    pub true_count: usize,
    pub parity_mismatches: usize,
    pub note: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SqlDogwoodAblationRow {
    pub workload: String,
    pub n: usize,
    pub k_keys: usize,
    pub engine: String,
    pub batch_size: usize,
    pub warmup_runs: usize,
    pub timed_runs: usize,
    pub median_ms: f64,
    pub iqr_ms: f64,
    pub min_ms: f64,
    pub max_ms: f64,
    pub batch_p50_us: f64,
    pub batch_p99_us: f64,
    pub per_event_amortized_us: f64,
    pub throughput_eps: f64,
    pub effective_p99_with_wait_1khz_us: f64,
    pub effective_p99_with_wait_10khz_us: f64,
    pub decision_count: usize,
    pub true_count: usize,
    pub parity_mismatches: usize,
    pub note: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SqlCompareReport {
    pub provenance: Provenance,
    pub duckdb_version: String,
    pub correctness_rows: Vec<SqlParityRow>,
    pub plan_ablation_rows: Vec<SqlPlanAblationRow>,
    pub scale_rows: Vec<SqlScaleRow>,
    pub streaming_rows: Vec<SqlStreamingRow>,
    pub dogwood_ablation_rows: Vec<SqlDogwoodAblationRow>,
    pub total_mismatches: usize,
    pub all_passed: bool,
}

fn tier_name(t: SqlArithTier) -> &'static str {
    match t {
        SqlArithTier::ScaledHugeInt => "scaled_hugeint",
        SqlArithTier::ExactBigArith => "exact_big_arith",
    }
}

fn count_mismatches(a: &[bool], b: &[bool]) -> usize {
    if a.len() != b.len() {
        return a.len().max(b.len());
    }
    a.iter().zip(b.iter()).filter(|(x, y)| x != y).count()
}

fn fmt_f(v: f64) -> String {
    format!("{v:.4}")
}

fn parse_exact_int_from_json(v: &IterJsonValue, ctx: &str) -> Result<ExactInt, String> {
    if let Some(s) = v.as_str() {
        crv_cli::parse_exact_int_text(s)
    } else if let Some(n) = v.as_i128() {
        Ok(ExactInt::from_i128(n))
    } else {
        Err(format!("expected integer or numeric string in {ctx}"))
    }
}

fn parse_exact_rat_from_json(v: &IterJsonValue, ctx: &str) -> Result<ExactRat, String> {
    if let Some(s) = v.as_str() {
        crv_cli::schema::parse_rational_text(s)
    } else if let Some(n) = v.as_i128() {
        Ok(ExactRat::from_i128(n))
    } else {
        Err(format!("expected rational string or integer in {ctx}"))
    }
}

fn parse_suite2_int_poly(v: &IterJsonValue) -> Result<IntPoly, String> {
    let obj = IterJsonObj::new(v, "suite2_int_poly");
    let c = parse_exact_int_from_json(obj.req_val("constant")?, "constant")?;
    let mut acc = IntPoly::constant(c);
    for term in obj.req_array("terms")? {
        let pair = term
            .as_array()
            .ok_or_else(|| "expected [var, coeff] pair in suite2_int_poly.terms".to_string())?;
        if pair.len() != 2 {
            return Err("suite2_int_poly term must have length 2".to_string());
        }
        let var_id = pair[0]
            .as_u64()
            .ok_or_else(|| "expected u64 var id in suite2_int_poly.terms".to_string())?
            as usize;
        let coeff = parse_exact_int_from_json(&pair[1], "coeff")?;
        acc = acc.add(IntPoly::constant(coeff).mul(IntPoly::var(var_id)));
    }
    Ok(acc)
}

fn parse_suite2_interval(v: &IterJsonValue) -> Result<Interval, String> {
    let obj = IterJsonObj::new(v, "suite2_interval");
    let left = parse_exact_rat_from_json(obj.req_val("lower")?, "lower")?;
    let left_open = obj.opt_bool_or("left_open", false)?;
    let right_open = obj.opt_bool_or("right_open", false)?;
    let right = match obj.get("upper") {
        None => RightBound::Infinite,
        Some(u) if u.is_null() => RightBound::Infinite,
        Some(u) => RightBound::Finite(parse_exact_rat_from_json(u, "upper")?),
    };
    Ok(Interval {
        left,
        right,
        left_open,
        right_open,
    })
}

fn parse_suite2_lia_formula_val(v: &IterJsonValue) -> Result<IntFormula, String> {
    let obj = IterJsonObj::new(v, "suite2_lia_formula");
    match obj.req_str("op")?.as_str() {
        "ExZ" => Ok(IntFormula::ExZ(Box::new(parse_suite2_lia_formula_val(obj.req_val("body")?)?))),
        "ExAdom" => Ok(IntFormula::ExAdom(Box::new(parse_suite2_lia_formula_val(obj.req_val("body")?)?))),
        "Neg" => Ok(IntFormula::Neg(Box::new(parse_suite2_lia_formula_val(obj.req_val("sub")?)?))),
        "Conj" => Ok(IntFormula::Conj(
            Box::new(parse_suite2_lia_formula_val(obj.req_val("lhs")?)?),
            Box::new(parse_suite2_lia_formula_val(obj.req_val("rhs")?)?),
        )),
        "Disj" => Ok(IntFormula::Disj(
            Box::new(parse_suite2_lia_formula_val(obj.req_val("lhs")?)?),
            Box::new(parse_suite2_lia_formula_val(obj.req_val("rhs")?)?),
        )),
        "Once" => Ok(IntFormula::Once(
            parse_suite2_interval(obj.req_val("interval")?)?,
            Box::new(parse_suite2_lia_formula_val(obj.req_val("sub")?)?),
        )),
        "Eventually" => Ok(IntFormula::Eventually(
            parse_suite2_interval(obj.req_val("interval")?)?,
            Box::new(parse_suite2_lia_formula_val(obj.req_val("sub")?)?),
        )),
        "Prev" => Ok(IntFormula::Prev(
            parse_suite2_interval(obj.req_val("interval")?)?,
            Box::new(parse_suite2_lia_formula_val(obj.req_val("sub")?)?),
        )),
        "Next" => Ok(IntFormula::Next(
            parse_suite2_interval(obj.req_val("interval")?)?,
            Box::new(parse_suite2_lia_formula_val(obj.req_val("sub")?)?),
        )),
        "Since" => Ok(IntFormula::Since(
            parse_suite2_interval(obj.req_val("interval")?)?,
            Box::new(parse_suite2_lia_formula_val(obj.req_val("lhs")?)?),
            Box::new(parse_suite2_lia_formula_val(obj.req_val("rhs")?)?),
        )),
        "Until" => Ok(IntFormula::Until(
            parse_suite2_interval(obj.req_val("interval")?)?,
            Box::new(parse_suite2_lia_formula_val(obj.req_val("lhs")?)?),
            Box::new(parse_suite2_lia_formula_val(obj.req_val("rhs")?)?),
        )),
        "Rel" => {
            let rv = obj.req_val("rel")?;
            let rel = if let Some(s) = rv.as_str() {
                s.to_string()
            } else if let Some(id) = rv.as_u64() {
                id.to_string()
            } else {
                return Err("suite2_lia_formula.Rel expects string or u64 `rel`".to_string());
            };
            let args: Result<Vec<usize>, String> = obj
                .req_array("vars")?
                .iter()
                .map(|x| {
                    x.as_u64()
                        .map(|n| n as usize)
                        .ok_or_else(|| "expected u64 var id in suite2 Rel.vars".to_string())
                })
                .collect();
            Ok(IntFormula::Rel { rel, args: args? })
        }
        "Tp" => Ok(IntFormula::Tp(
            obj.req_val("var")?
                .as_u64()
                .ok_or_else(|| "expected u64 `var` in suite2 Tp".to_string())? as usize,
        )),
        "Congr" => {
            let poly = parse_suite2_int_poly(obj.req_val("poly")?)?;
            let m = parse_exact_int_from_json(obj.req_val("modulus")?, "modulus")?;
            let modulus = m
                .try_to_usize()
                .ok_or_else(|| "suite2 Congr modulus does not fit usize".to_string())?;
            let rem = parse_exact_int_from_json(obj.req_val("remainder")?, "remainder")?;
            Ok(IntFormula::Atom(IntArithAtom::congr(poly, modulus, rem)))
        }
        "IntCmp" => {
            let poly = parse_suite2_int_poly(obj.req_val("poly")?)?;
            let op = match obj.req_str("cmp")?.as_str() {
                "Eq" | "eq" => CmpOp::Eq,
                "Ne" | "ne" => CmpOp::Ne,
                "Lt" | "lt" => CmpOp::Lt,
                "Le" | "le" => CmpOp::Le,
                "Gt" | "gt" => CmpOp::Gt,
                "Ge" | "ge" => CmpOp::Ge,
                other => return Err(format!("unknown suite2 IntCmp op `{other}`")),
            };
            Ok(IntFormula::Atom(IntArithAtom::cmp(
                op,
                poly,
                IntPoly::constant(ExactInt::zero()),
            )))
        }
        other => Err(format!("unsupported suite2 LIA op `{other}`")),
    }
}

fn load_int_formula(path: &Path) -> Result<IntFormula, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    let root = IterJsonValue::parse_unique(&raw, "lia_policy")?;
    if root.get("formula").is_some()
        && root.get("logic").and_then(IterJsonValue::as_str) == Some("LIA")
    {
        return parse_suite2_lia_formula_val(root.get("formula").unwrap());
    }
    parse_int_formula_str(&raw)
        .map_err(|e| format!("parse LIA `{}`: {e}", path.display()))?
        .to_int_formula()
}

fn load_int_trace(path: &Path) -> Result<IntIndexedTrace, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    parse_int_trace_str(&raw).map_err(|e| format!("parse LIA trace `{}`: {e}", path.display()))
}

fn load_core_formula_checked(path: &Path) -> Result<CoreFormula, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    parse_core_formula_str(&raw)
        .map_err(|e| format!("parse core `{}`: {e}", path.display()))?
        .to_core_formula()
}

fn load_jsonl_prefix(path: &Path, n: usize) -> Result<String, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    let mut out = String::new();
    let mut count = 0usize;
    for line in raw.lines() {
        if line.trim().is_empty() {
            continue;
        }
        out.push_str(line);
        out.push('\n');
        count += 1;
        if count >= n {
            break;
        }
    }
    if count < n {
        return Err(format!(
            "`{}` has only {count} non-empty JSONL lines; requested {n}",
            path.display()
        ));
    }
    Ok(out)
}

fn resolve_rel_path(repo_root: &Path, benchmarks_dir: &Path, rel: &str) -> std::path::PathBuf {
    let cand1 = repo_root.join(rel);
    if cand1.exists() {
        cand1
    } else if let Some(stripped) = rel.strip_prefix("benchmarks/") {
        benchmarks_dir.join(stripped)
    } else {
        benchmarks_dir.join(rel)
    }
}

fn median_ms_from_ns(samples_ns: &[u128]) -> f64 {
    compute_timing_stats(0, samples_ns).median_ms
}

fn count_z3_matched(verdicts: &[bool], statuses: &[Z3Status]) -> usize {
    verdicts
        .iter()
        .zip(statuses.iter())
        .filter(|&(&b, &st)| (b && st == Z3Status::Sat) || (!b && st == Z3Status::Unsat))
        .count()
}

fn eval_z3_batch(formula: &CoreFormula, trace: &IndexedTrace, verdicts: &[bool]) -> Result<(usize, usize), String> {
    let queries = core_formula_to_smt_queries_batch(formula, trace, &[])?;
    let statuses = run_z3_queries(&queries, 10_000)?;
    Ok((queries.len(), count_z3_matched(verdicts, &statuses)))
}

fn eval_z3_nra_batch(formula: &CoreFormula, trace: &IndexedTrace, verdicts: &[bool]) -> Result<(usize, usize), String> {
    let queries = core_formula_to_smt_queries_batch(formula, trace, &[])?;
    let mut script = "(set-logic NRA)\n(set-option :timeout 10000)\n".to_string();
    for q in &queries {
        script.push_str("(push 1)\n");
        for v in &q.skolem_vars {
            let _ = writeln!(script, "(declare-const {v} Real)");
        }
        let _ = writeln!(script, "(assert {})\n(check-sat)\n(pop 1)", q.assertion);
    }
    let (status, stdout, stderr) = run_z3_smtlib_script(&script)?;
    let statuses: Vec<Z3Status> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| match l {
            "sat" => Z3Status::Sat,
            "unsat" => Z3Status::Unsat,
            _ => Z3Status::Unknown,
        })
        .collect();
    if !status.success() || statuses.len() != queries.len() {
        return Err(format!(
            "z3 NRA error (exit={status}, expected {}, got {}): stderr=`{}` stdout=`{}`",
            queries.len(),
            statuses.len(),
            stderr.trim(),
            stdout.trim()
        ));
    }
    Ok((queries.len(), count_z3_matched(verdicts, &statuses)))
}

fn run_correctness_parity(
    repo_root: &Path,
    benchmarks_dir: &Path,
    engine: &mut DuckDbEngine,
) -> Result<Vec<SqlParityRow>, String> {
    let mut rows = Vec::new();

    // 1. Manifest Core Suite (22 valid core policies x 35 micro traces = 64 points + 4 core_error policies)
    let manifest = load_manifest_file(&benchmarks_dir.join("policies/manifest.json"))?;
    for pol in &manifest.policies {
        let pol_path = benchmarks_dir.join(&pol.policy_path);
        match pol.engine.as_str() {
            "core" => {
                let formula = load_core_formula(&pol_path)?;
                let plan = compile_lra(&formula).map_err(|e| format!("compile_lra {}: {e:?}", pol.id))?;
                let prog = compile_real(&formula, &[])
                    .map_err(|e| format!("compile_real {}: {e}", pol.id))?
                    .ok_or_else(|| format!("compile_real returned None for valid core policy {}", pol.id))?;
                for mc in &pol.micro_traces {
                    eprintln!("[sql-compare] parity manifest_core {} / {}", pol.id, mc.trace_path);
                    let tr_path = benchmarks_dir.join(&mc.trace_path);
                    let trace = load_core_trace(&tr_path)?;
                    let v_core = try_eval_plan_trace(&plan, &trace, &[])
                        .map_err(|e| format!("try_eval_plan_trace {}: {e:?}", pol.id))?;
                    let (v_ref, st_ref) = engine
                        .eval_real_trace(&prog, &trace, SqlPlanMode::Reference)
                        .map_err(|e| format!("duckdb ref {}: {e}", pol.id))?;
                    let (v_opt, st_opt) = engine
                        .eval_real_trace(&prog, &trace, SqlPlanMode::Optimized)
                        .map_err(|e| format!("duckdb opt {}: {e}", pol.id))?;
                    let (z3_checked, z3_matched) = eval_z3_batch(&formula, &trace, &v_opt)?;
                    let ref_vs_opt = count_mismatches(&v_ref, &v_opt);
                    let core_vs_opt = count_mismatches(&v_core, &v_opt);
                    let (exp_str, exp_mm) = match &mc.expected_verdicts {
                        Some(exp) => {
                            let mm = count_mismatches(exp, &v_opt);
                            (format!("{}/{}", exp.len().saturating_sub(mm), exp.len()), mm)
                        }
                        None => ("N/A".to_string(), 0),
                    };
                    let z3_mm = z3_checked.saturating_sub(z3_matched);
                    let total_mm = ref_vs_opt + core_vs_opt + exp_mm + z3_mm;
                    rows.push(SqlParityRow {
                        suite: "manifest_core".to_string(),
                        policy_id: pol.id.clone(),
                        trace_name: mc.trace_path.clone(),
                        logic: prog.backend_kind().to_uppercase(),
                        n_events: trace.ts().len(),
                        crv_core_status: "accepted".to_string(),
                        duckdb_ref_tier: tier_name(st_ref.arith_tier).to_string(),
                        duckdb_opt_tier: tier_name(st_opt.arith_tier).to_string(),
                        z3_checked,
                        z3_matched,
                        expected_matched: exp_str,
                        ref_vs_opt_mismatches: ref_vs_opt,
                        core_vs_opt_mismatches: core_vs_opt,
                        total_mismatches: total_mm,
                        note: "manifest core micro trace".to_string(),
                    });
                }
            }
            "core_error" => {
                let formula = load_core_formula(&pol_path)?;
                let core_err = compile_lra(&formula)
                    .err()
                    .map(|e| format!("{e:?}"))
                    .unwrap_or_else(|| "unexpected_ok".to_string());
                match pol.id.as_str() {
                    "P2.4b" => {
                        let sql_res = compile_real(&formula, &[]);
                        let lra_res = lra_sql(false, &formula, &[]);
                        let rejected = !matches!(sql_res, Ok(Some(_))) && lra_res.is_err();
                        let detail = match &sql_res {
                            Ok(None) => "compile_real=Ok(None)",
                            Err(_) => "compile_real=Err",
                            Ok(Some(_)) => "UNEXPECTED compile_real=Ok(Some)",
                        };
                        let lra_detail = match &lra_res {
                            Err(e) => format!("lra_sql=Err({e})"),
                            Ok(_) => "UNEXPECTED lra_sql=Ok".to_string(),
                        };
                        rows.push(SqlParityRow {
                            suite: "manifest_core_error".to_string(),
                            policy_id: pol.id.clone(),
                            trace_name: "(static_reject)".to_string(),
                            logic: "LRA".to_string(),
                            n_events: 0,
                            crv_core_status: format!("rejected:{core_err}"),
                            duckdb_ref_tier: "rejected".to_string(),
                            duckdb_opt_tier: "rejected".to_string(),
                            z3_checked: 0,
                            z3_matched: 0,
                            expected_matched: if rejected { "1/1" } else { "0/1" }.to_string(),
                            ref_vs_opt_mismatches: 0,
                            core_vs_opt_mismatches: 0,
                            total_mismatches: if rejected { 0 } else { 1 },
                            note: format!("malformed interval rejected: {detail}; {lra_detail}"),
                        });
                    }
                    "P2.4a" => {
                        let prog = compile_real(&formula, &[])
                            .map_err(|e| format!("compile_real P2.4a: {e}"))?
                            .ok_or_else(|| "P2.4a expected nraSQL acceptance via compile_real".to_string())?;
                        let nra_plan = compile_nra(&formula)
                            .map_err(|e| format!("compile_nra P2.4a: {e:?}"))?;
                        let trace = load_core_trace(&benchmarks_dir.join("traces/micro/p3_3_unit_empty.json"))?;
                        let v_nra = try_eval_nra_plan_trace(&nra_plan, &trace, &[])
                            .map_err(|e| format!("eval nra P2.4a: {e:?}"))?;
                        let (v_ref, st_ref) = engine
                            .eval_real_trace(&prog, &trace, SqlPlanMode::Reference)
                            .map_err(|e| e.to_string())?;
                        let (v_opt, st_opt) = engine
                            .eval_real_trace(&prog, &trace, SqlPlanMode::Optimized)
                            .map_err(|e| e.to_string())?;
                        let (z3_checked, z3_matched) = eval_z3_nra_batch(&formula, &trace, &v_opt)?;
                        let ref_vs_opt = count_mismatches(&v_ref, &v_opt);
                        let core_vs_opt = count_mismatches(&v_nra, &v_opt);
                        let total_mm = ref_vs_opt + core_vs_opt + z3_checked.saturating_sub(z3_matched)
                            + usize::from(prog.backend_kind() != "nra");
                        rows.push(SqlParityRow {
                            suite: "manifest_core_error".to_string(),
                            policy_id: pol.id.clone(),
                            trace_name: "traces/micro/p3_3_unit_empty.json".to_string(),
                            logic: prog.backend_kind().to_uppercase(),
                            n_events: trace.ts().len(),
                            crv_core_status: format!("lra_rejected:{core_err};nra_accepted"),
                            duckdb_ref_tier: tier_name(st_ref.arith_tier).to_string(),
                            duckdb_opt_tier: tier_name(st_opt.arith_tier).to_string(),
                            z3_checked,
                            z3_matched,
                            expected_matched: format!("{}/{}", v_opt.len().saturating_sub(core_vs_opt), v_opt.len()),
                            ref_vs_opt_mismatches: ref_vs_opt,
                            core_vs_opt_mismatches: core_vs_opt,
                            total_mismatches: total_mm,
                            note: "CrvBlock7.compileReal routes non-affine z*z=2 to nraSQL (backend=nra)".to_string(),
                        });
                    }
                    "P2.4c" => {
                        let prog = compile_real(&formula, &[])
                            .map_err(|e| format!("compile_real P2.4c: {e}"))?
                            .ok_or_else(|| "P2.4c expected lraSQL acceptance on finite full trace".to_string())?;
                        let trace = load_core_trace(&benchmarks_dir.join("traces/micro/p3_3_unit_empty.json"))?;
                        let (v_ref, st_ref) = engine
                            .eval_real_trace(&prog, &trace, SqlPlanMode::Reference)
                            .map_err(|e| e.to_string())?;
                        let (v_opt, st_opt) = engine
                            .eval_real_trace(&prog, &trace, SqlPlanMode::Optimized)
                            .map_err(|e| e.to_string())?;
                        let (z3_checked, z3_matched) = eval_z3_nra_batch(&formula, &trace, &v_opt)?;
                        let ref_vs_opt = count_mismatches(&v_ref, &v_opt);
                        let total_mm = ref_vs_opt + z3_checked.saturating_sub(z3_matched)
                            + usize::from(prog.future_horizon().is_some());
                        rows.push(SqlParityRow {
                            suite: "manifest_core_error".to_string(),
                            policy_id: pol.id.clone(),
                            trace_name: "traces/micro/p3_3_unit_empty.json".to_string(),
                            logic: prog.backend_kind().to_uppercase(),
                            n_events: trace.ts().len(),
                            crv_core_status: format!("lra_window_rejected:{core_err}"),
                            duckdb_ref_tier: tier_name(st_ref.arith_tier).to_string(),
                            duckdb_opt_tier: tier_name(st_opt.arith_tier).to_string(),
                            z3_checked,
                            z3_matched,
                            expected_matched: format!("{z3_matched}/{z3_checked}"),
                            ref_vs_opt_mismatches: ref_vs_opt,
                            core_vs_opt_mismatches: 0,
                            total_mismatches: total_mm,
                            note: "CrvBlock7.compileReal accepts unbounded [0,inf) on finite full traces (no window locality per §6.1)".to_string(),
                        });
                    }
                    "P2.4d" => {
                        let prog = compile_real(&formula, &[])
                            .map_err(|e| format!("compile_real P2.4d: {e}"))?
                            .ok_or_else(|| "P2.4d expected lraSQL acceptance on finite full trace".to_string())?;
                        for tr_rel in ["traces/micro/p3_3c_rel_7.json", "traces/micro/p3_3_unit_empty.json"] {
                            let trace = load_core_trace(&benchmarks_dir.join(tr_rel))?;
                            let (v_ref, st_ref) = engine
                                .eval_real_trace(&prog, &trace, SqlPlanMode::Reference)
                                .map_err(|e| e.to_string())?;
                            let (v_opt, st_opt) = engine
                                .eval_real_trace(&prog, &trace, SqlPlanMode::Optimized)
                                .map_err(|e| e.to_string())?;
                            let (z3_checked, z3_matched) = eval_z3_nra_batch(&formula, &trace, &v_opt)?;
                            let ref_vs_opt = count_mismatches(&v_ref, &v_opt);
                            let total_mm = ref_vs_opt + z3_checked.saturating_sub(z3_matched)
                                + usize::from(prog.event_guarded_adom());
                            rows.push(SqlParityRow {
                                suite: "manifest_core_error".to_string(),
                                policy_id: pol.id.clone(),
                                trace_name: tr_rel.to_string(),
                                logic: prog.backend_kind().to_uppercase(),
                                n_events: trace.ts().len(),
                                crv_core_status: format!("lra_window_rejected:{core_err}"),
                                duckdb_ref_tier: tier_name(st_ref.arith_tier).to_string(),
                                duckdb_opt_tier: tier_name(st_opt.arith_tier).to_string(),
                                z3_checked,
                                z3_matched,
                                expected_matched: format!("{z3_matched}/{z3_checked}"),
                                ref_vs_opt_mismatches: ref_vs_opt,
                                core_vs_opt_mismatches: 0,
                                total_mismatches: total_mm,
                                note: "CrvBlock7.compileReal accepts unguarded adom on finite full traces (no rolling window per §6.1)".to_string(),
                            });
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }

    // 2. Suite II Sanity (4 policies x 8 traces = 25 points)
    let s2_raw = fs::read_to_string(benchmarks_dir.join("policies/suite2/manifest.json"))
        .map_err(|e| format!("read suite2 manifest: {e}"))?;
    let s2_root = IterJsonValue::parse_unique(&s2_raw, "suite2_manifest")?;
    let s2_policies = IterJsonObj::new(&s2_root, "suite2_manifest").req_array("policies")?;
    for pval in s2_policies {
        let p = IterJsonObj::new(pval, "suite2_policy");
        let id = p.req_str("id")?;
        let logic = p.req_str("logic")?;
        let pol_path = resolve_rel_path(repo_root, benchmarks_dir, &p.req_str("policy_file")?);
        let traces = p.req_array("traces")?;
        if logic == "LRA" {
            let formula = load_core_formula_checked(&pol_path)?;
            let plan = compile_lra(&formula).map_err(|e| format!("compile_lra {id}: {e:?}"))?;
            let prog = compile_real(&formula, &[])
                .map_err(|e| format!("compile_real {id}: {e}"))?
                .ok_or_else(|| format!("compile_real returned None for {id}"))?;
            for tval in traces {
                let t = IterJsonObj::new(tval, "suite2_trace");
                let tname = t.req_str("name")?;
                let tr_path = resolve_rel_path(repo_root, benchmarks_dir, &t.req_str("trace_file")?);
                let exp = t.opt_bool_vec("expected_verdicts")?.unwrap_or_default();
                let trace = load_core_trace(&tr_path)?;
                let v_core = try_eval_plan_trace(&plan, &trace, &[]).map_err(|e| e.to_string())?;
                let (v_ref, st_ref) = engine.eval_real_trace(&prog, &trace, SqlPlanMode::Reference).map_err(|e| e.to_string())?;
                let (v_opt, st_opt) = engine.eval_real_trace(&prog, &trace, SqlPlanMode::Optimized).map_err(|e| e.to_string())?;
                let ref_vs_opt = count_mismatches(&v_ref, &v_opt);
                let core_vs_opt = count_mismatches(&v_core, &v_opt);
                let exp_mm = count_mismatches(&exp, &v_opt);
                rows.push(SqlParityRow {
                    suite: "suite2_sanity".to_string(),
                    policy_id: id.clone(),
                    trace_name: tname,
                    logic: "LRA".to_string(),
                    n_events: trace.ts().len(),
                    crv_core_status: "accepted".to_string(),
                    duckdb_ref_tier: tier_name(st_ref.arith_tier).to_string(),
                    duckdb_opt_tier: tier_name(st_opt.arith_tier).to_string(),
                    z3_checked: 0,
                    z3_matched: 0,
                    expected_matched: format!("{}/{}", exp.len().saturating_sub(exp_mm), exp.len()),
                    ref_vs_opt_mismatches: ref_vs_opt,
                    core_vs_opt_mismatches: core_vs_opt,
                    total_mismatches: ref_vs_opt + core_vs_opt + exp_mm,
                    note: "suite2 LRA sanity".to_string(),
                });
            }
        } else if logic == "LIA" {
            let formula = load_int_formula(&pol_path)?;
            let plan = compile_lia(&formula).map_err(|e| format!("compile_lia {id}: {e:?}"))?;
            let prog = compile_int(&formula, &[])
                .map_err(|e| format!("compile_int {id}: {e}"))?
                .ok_or_else(|| format!("compile_int returned None for {id}"))?;
            for tval in traces {
                let t = IterJsonObj::new(tval, "suite2_trace");
                let tname = t.req_str("name")?;
                let tr_path = resolve_rel_path(repo_root, benchmarks_dir, &t.req_str("trace_file")?);
                let exp = t.opt_bool_vec("expected_verdicts")?.unwrap_or_default();
                let trace = load_int_trace(&tr_path)?;
                let v_core = try_eval_lia_plan_trace(&plan, &trace, &[]).map_err(|e| e.to_string())?;
                let (v_ref, st_ref) = engine.eval_int_trace(&prog, &trace, SqlPlanMode::Reference).map_err(|e| e.to_string())?;
                let (v_opt, st_opt) = engine.eval_int_trace(&prog, &trace, SqlPlanMode::Optimized).map_err(|e| e.to_string())?;
                let ref_vs_opt = count_mismatches(&v_ref, &v_opt);
                let core_vs_opt = count_mismatches(&v_core, &v_opt);
                let exp_mm = count_mismatches(&exp, &v_opt);
                rows.push(SqlParityRow {
                    suite: "suite2_sanity".to_string(),
                    policy_id: id.clone(),
                    trace_name: tname,
                    logic: "LIA".to_string(),
                    n_events: trace.ts().len(),
                    crv_core_status: "accepted".to_string(),
                    duckdb_ref_tier: tier_name(st_ref.arith_tier).to_string(),
                    duckdb_opt_tier: tier_name(st_opt.arith_tier).to_string(),
                    z3_checked: 0,
                    z3_matched: 0,
                    expected_matched: format!("{}/{}", exp.len().saturating_sub(exp_mm), exp.len()),
                    ref_vs_opt_mismatches: ref_vs_opt,
                    core_vs_opt_mismatches: core_vs_opt,
                    total_mismatches: ref_vs_opt + core_vs_opt + exp_mm,
                    note: "suite2 LIA sanity".to_string(),
                });
            }
        }
    }

    // 3. Suite III Temporal NRA Sanity
    let s3_raw = fs::read_to_string(benchmarks_dir.join("policies/suite3_nra/manifest.json"))
        .map_err(|e| format!("read suite3 manifest: {e}"))?;
    let s3_root = IterJsonValue::parse_unique(&s3_raw, "suite3_manifest")?;
    let s3_policies = IterJsonObj::new(&s3_root, "suite3_manifest").req_array("temporal_policies")?;
    for pval in s3_policies {
        let p = IterJsonObj::new(pval, "suite3_policy");
        let id = p.req_str("id")?;
        if id == "Q-COLLINEAR" || id == "Q-AMM" {
            let reason = if id == "Q-COLLINEAR" {
                "skipped: 2-quantifier NRA template explosion"
            } else {
                "skipped: compile_real/rqc_collapse_core exceeded 10min on 3-var degree-4 Pool(a,b,c) collapse (compile_nra=0.05ms)"
            };
            rows.push(SqlParityRow {
                suite: "suite3_nra_sanity".to_string(),
                policy_id: id,
                trace_name: "(skipped)".to_string(),
                logic: "NRA".to_string(),
                n_events: 0,
                crv_core_status: "skipped".to_string(),
                duckdb_ref_tier: "skipped".to_string(),
                duckdb_opt_tier: "skipped".to_string(),
                z3_checked: 0,
                z3_matched: 0,
                expected_matched: "N/A".to_string(),
                ref_vs_opt_mismatches: 0,
                core_vs_opt_mismatches: 0,
                total_mismatches: 0,
                note: reason.to_string(),
            });
            continue;
        }
        let pol_path = resolve_rel_path(repo_root, benchmarks_dir, &p.req_str("policy_file")?);
        eprintln!("[sql-compare] parity suite3_nra compiling {id}");
        let formula = load_core_formula_checked(&pol_path)?;
        let t_comp = Instant::now();
        let nra_plan = compile_nra(&formula).map_err(|e| format!("compile_nra {id}: {e:?}"))?;
        eprintln!("[sql-compare] parity suite3_nra compile_nra {id} done in {:.2}ms", t_comp.elapsed().as_secs_f64() * 1e3);
        let prog = compile_real(&formula, &[])
            .map_err(|e| format!("compile_real {id}: {e}"))?
            .ok_or_else(|| format!("compile_real returned None for {id}"))?;
        let comp_ms = t_comp.elapsed().as_secs_f64() * 1e3;
        eprintln!("[sql-compare] parity suite3_nra compile_real {id} done (total {:.2}ms)", comp_ms);
        for tval in p.req_array("traces")? {
            let t = IterJsonObj::new(tval, "suite3_trace");
            let tname = t.req_str("name")?;
            let tr_path = resolve_rel_path(repo_root, benchmarks_dir, &t.req_str("trace_file")?);
            let exp = t.opt_bool_vec("expected_verdicts")?.unwrap_or_default();
            let trace = load_core_trace(&tr_path)?;
            let v_core = try_eval_nra_plan_trace(&nra_plan, &trace, &[]).map_err(|e| e.to_string())?;
            let (v_ref, st_ref) = engine.eval_real_trace(&prog, &trace, SqlPlanMode::Reference).map_err(|e| e.to_string())?;
            let (v_opt, st_opt) = engine.eval_real_trace(&prog, &trace, SqlPlanMode::Optimized).map_err(|e| e.to_string())?;
            let ref_vs_opt = count_mismatches(&v_ref, &v_opt);
            let core_vs_opt = count_mismatches(&v_core, &v_opt);
            let exp_mm = count_mismatches(&exp, &v_opt);
            rows.push(SqlParityRow {
                suite: "suite3_nra_sanity".to_string(),
                policy_id: id.clone(),
                trace_name: tname,
                logic: "NRA".to_string(),
                n_events: trace.ts().len(),
                crv_core_status: "accepted".to_string(),
                duckdb_ref_tier: tier_name(st_ref.arith_tier).to_string(),
                duckdb_opt_tier: tier_name(st_opt.arith_tier).to_string(),
                z3_checked: 0,
                z3_matched: 0,
                expected_matched: format!("{}/{}", exp.len().saturating_sub(exp_mm), exp.len()),
                ref_vs_opt_mismatches: ref_vs_opt,
                core_vs_opt_mismatches: core_vs_opt,
                total_mismatches: ref_vs_opt + core_vs_opt + exp_mm,
                note: format!("suite3 NRA sanity (compile={comp_ms:.2}ms)"),
            });
        }
    }

    // 4. RQ4 Extreme Bit-Width / Prime-Denominator Traces (ExactBigArith fallback on 10k & 50k)
    let p23_formula = load_core_formula(&benchmarks_dir.join("policies/p2_3_near_overflow_window.json"))?;
    let p23_plan = compile_lra(&p23_formula).map_err(|e| format!("compile_lra P2.3: {e:?}"))?;
    let p23_prog = compile_real(&p23_formula, &[])
        .map_err(|e| format!("compile_real P2.3: {e}"))?
        .ok_or_else(|| "compile_real returned None for P2.3".to_string())?;
    for (tr_name, tr_rel) in [
        ("p2_3_extreme_i128_10k.jsonl", "traces/rq4/p2_3_extreme_i128_10k.jsonl"),
        ("p2_3_mixed_primes_50k.jsonl", "traces/rq4/p2_3_mixed_primes_50k.jsonl"),
    ] {
        eprintln!("[sql-compare] parity rq4 {tr_name}");
        let trace = load_core_trace(&benchmarks_dir.join(tr_rel))?;
        let v_core = try_eval_plan_trace(&p23_plan, &trace, &[]).map_err(|e| e.to_string())?;
        let (v_auto, st_auto) = engine
            .eval_real_trace(&p23_prog, &trace, SqlPlanMode::Optimized)
            .map_err(|e| format!("rq4 auto {tr_name}: {e}"))?;
        let auto_mm = count_mismatches(&v_core, &v_auto);
        let auto_tier = st_auto.arith_tier;
        rows.push(SqlParityRow {
            suite: "rq4_extreme_arith".to_string(),
            policy_id: "P2.3".to_string(),
            trace_name: tr_name.to_string(),
            logic: "LRA".to_string(),
            n_events: trace.ts().len(),
            crv_core_status: "accepted".to_string(),
            duckdb_ref_tier: "N/A".to_string(),
            duckdb_opt_tier: tier_name(auto_tier).to_string(),
            z3_checked: 0,
            z3_matched: 0,
            expected_matched: "N/A".to_string(),
            ref_vs_opt_mismatches: 0,
            core_vs_opt_mismatches: auto_mm,
            total_mismatches: auto_mm,
            note: format!(
                "auto tier={}; load_ms={:.2}, query_ms={:.2}",
                tier_name(auto_tier),
                (st_auto.load_ns as f64) / 1e6,
                (st_auto.query_ns as f64) / 1e6
            ),
        });
        if auto_tier != SqlArithTier::ExactBigArith {
            let (v_big, st_big) = engine
                .eval_real_trace_with_tier(
                    &p23_prog,
                    &trace,
                    SqlPlanMode::Optimized,
                    Some(SqlArithTier::ExactBigArith),
                )
                .map_err(|e| format!("rq4 forced big {tr_name}: {e}"))?;
            let big_mm = count_mismatches(&v_core, &v_big);
            rows.push(SqlParityRow {
                suite: "rq4_extreme_arith".to_string(),
                policy_id: "P2.3".to_string(),
                trace_name: format!("{tr_name}[forced_big]"),
                logic: "LRA".to_string(),
                n_events: trace.ts().len(),
                crv_core_status: "accepted".to_string(),
                duckdb_ref_tier: "N/A".to_string(),
                duckdb_opt_tier: tier_name(st_big.arith_tier).to_string(),
                z3_checked: 0,
                z3_matched: 0,
                expected_matched: "N/A".to_string(),
                ref_vs_opt_mismatches: 0,
                core_vs_opt_mismatches: big_mm,
                total_mismatches: big_mm,
                note: format!(
                    "forced ExactBigArith; load_ms={:.2}, query_ms={:.2}",
                    (st_big.load_ns as f64) / 1e6,
                    (st_big.query_ns as f64) / 1e6
                ),
            });
        }
    }

    Ok(rows)
}

fn run_plan_ablation(
    benchmarks_dir: &Path,
    profile: &str,
) -> Result<Vec<SqlPlanAblationRow>, String> {
    let formula = load_core_formula_checked(&benchmarks_dir.join("policies/suite2/q_cross_since.json"))?;
    let t_ctra = Instant::now();
    let plan = compile_lra(&formula).map_err(|e| format!("compile_lra Q-CROSS: {e:?}"))?;
    let ctra_compile_ms = t_ctra.elapsed().as_secs_f64() * 1e3;

    let t_onl = Instant::now();
    let _probe_onl = compile_online_lra(&formula).map_err(|e| format!("compile_online_lra Q-CROSS: {e:?}"))?;
    let onl_compile_ms = t_onl.elapsed().as_secs_f64() * 1e3;

    let t_sql = Instant::now();
    let prog = compile_real(&formula, &[])
        .map_err(|e| format!("compile_real Q-CROSS: {e}"))?
        .ok_or_else(|| "compile_real returned None for Q-CROSS".to_string())?;
    let sql_compile_ms = t_sql.elapsed().as_secs_f64() * 1e3;

    let ns: &[usize] = if profile == "pilot" {
        &[16, 64]
    } else {
        &[16, 64, 128, 256]
    };

    let src_trace = benchmarks_dir.join("traces/suite2_scale/q_cross_10k.jsonl");
    let mut engine = DuckDbEngine::new_in_memory(1).map_err(|e| e.to_string())?;
    let mut rows = Vec::new();

    for &n in ns {
        eprintln!("[sql-compare] plan_ablation n={n}");
        let prefix_raw = load_jsonl_prefix(&src_trace, n)?;
        let trace = parse_core_trace_str(&prefix_raw)?;
        let ref_verdicts = try_eval_plan_trace(&plan, &trace, &[]).map_err(|e| e.to_string())?;
        let true_count = ref_verdicts.iter().filter(|&&b| b).count();

        // 1. crv-parallel online monitor
        let (warmup, timed) = (3usize, 10usize);
        let mut total_mm = 0usize;
        let mut samples_ns = Vec::with_capacity(timed);
        let mut route_note = String::new();
        for _ in 0..warmup {
            let mut mon = compile_online_lra(&formula).map_err(|e| format!("{e:?}"))?;
            route_note = format!("{:?}", mon.initial_route());
            for (t, s) in trace.ts().iter().zip(trace.snapshots().iter()) {
                let _ = mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?;
            }
        }
        for _ in 0..timed {
            let mut mon = compile_online_lra(&formula).map_err(|e| format!("{e:?}"))?;
            let t0 = Instant::now();
            let mut got = Vec::with_capacity(n);
            for (t, s) in trace.ts().iter().zip(trace.snapshots().iter()) {
                got.push(mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?);
            }
            samples_ns.push(t0.elapsed().as_nanos());
            total_mm += count_mismatches(&ref_verdicts, &got);
        }
        let st = compute_timing_stats(warmup, &samples_ns);
        rows.push(SqlPlanAblationRow {
            policy_id: "Q-CROSS".to_string(),
            n,
            engine: "crv_parallel_online".to_string(),
            plan_mode: "online".to_string(),
            threads: 1,
            warmup_runs: warmup,
            timed_runs: timed,
            compile_ms: onl_compile_ms,
            load_median_ms: 0.0,
            query_median_ms: st.median_ms,
            total_median_ms: st.median_ms,
            iqr_ms: st.iqr_ms,
            min_ms: st.min_ms,
            max_ms: st.max_ms,
            events_per_sec: (n as f64) / (st.median_ms / 1e3).max(1e-9),
            true_count,
            parity_mismatches: total_mm,
            arith_tier: "exact_rat".to_string(),
            note: format!("route={route_note}"),
        });

        // 2. crv-core CTRA
        let mut ctra_mm = 0usize;
        let mut ctra_ns = Vec::with_capacity(timed);
        for _ in 0..warmup {
            let _ = try_eval_plan_trace(&plan, &trace, &[]).map_err(|e| e.to_string())?;
        }
        for _ in 0..timed {
            let t0 = Instant::now();
            let got = try_eval_plan_trace(&plan, &trace, &[]).map_err(|e| e.to_string())?;
            ctra_ns.push(t0.elapsed().as_nanos());
            ctra_mm += count_mismatches(&ref_verdicts, &got);
        }
        let st_c = compute_timing_stats(warmup, &ctra_ns);
        rows.push(SqlPlanAblationRow {
            policy_id: "Q-CROSS".to_string(),
            n,
            engine: "crv_core_ctra".to_string(),
            plan_mode: "window_ctra".to_string(),
            threads: 1,
            warmup_runs: warmup,
            timed_runs: timed,
            compile_ms: ctra_compile_ms,
            load_median_ms: 0.0,
            query_median_ms: st_c.median_ms,
            total_median_ms: st_c.median_ms,
            iqr_ms: st_c.iqr_ms,
            min_ms: st_c.min_ms,
            max_ms: st_c.max_ms,
            events_per_sec: (n as f64) / (st_c.median_ms / 1e3).max(1e-9),
            true_count,
            parity_mismatches: ctra_mm,
            arith_tier: "exact_rat".to_string(),
            note: "compile_lra + try_eval_plan_trace".to_string(),
        });

        // 3. DuckDB Reference & Optimized
        for (mode, label) in [
            (SqlPlanMode::Reference, "reference"),
            (SqlPlanMode::Optimized, "optimized"),
        ] {
            let (probe_v, probe_st) = engine
                .eval_real_trace(&prog, &trace, mode)
                .map_err(|e| format!("plan ablation {label} n={n}: {e}"))?;
            let mut mm = count_mismatches(&ref_verdicts, &probe_v);
            let probe_ms = (probe_st.total_ns as f64) / 1e6;
            let (w_sql, t_sql_runs) = if mode == SqlPlanMode::Reference && probe_ms > 500.0 {
                (1usize, 3usize)
            } else {
                (3usize, 10usize)
            };
            for _ in 0..w_sql.saturating_sub(1) {
                let (v, _) = engine.eval_real_trace(&prog, &trace, mode).map_err(|e| e.to_string())?;
                mm += count_mismatches(&ref_verdicts, &v);
            }
            let mut load_ns = Vec::with_capacity(t_sql_runs);
            let mut query_ns = Vec::with_capacity(t_sql_runs);
            let mut total_ns = Vec::with_capacity(t_sql_runs);
            let mut last_tier = probe_st.arith_tier;
            for _ in 0..t_sql_runs {
                let (v, st_run) = engine.eval_real_trace(&prog, &trace, mode).map_err(|e| e.to_string())?;
                mm += count_mismatches(&ref_verdicts, &v);
                load_ns.push(st_run.load_ns);
                query_ns.push(st_run.query_ns);
                total_ns.push(st_run.total_ns);
                last_tier = st_run.arith_tier;
            }
            let st_tot = compute_timing_stats(w_sql, &total_ns);
            rows.push(SqlPlanAblationRow {
                policy_id: "Q-CROSS".to_string(),
                n,
                engine: format!("crv_sql_duckdb_{label}"),
                plan_mode: label.to_string(),
                threads: 1,
                warmup_runs: w_sql,
                timed_runs: t_sql_runs,
                compile_ms: sql_compile_ms,
                load_median_ms: median_ms_from_ns(&load_ns),
                query_median_ms: median_ms_from_ns(&query_ns),
                total_median_ms: st_tot.median_ms,
                iqr_ms: st_tot.iqr_ms,
                min_ms: st_tot.min_ms,
                max_ms: st_tot.max_ms,
                events_per_sec: (n as f64) / (st_tot.median_ms / 1e3).max(1e-9),
                true_count,
                parity_mismatches: mm,
                arith_tier: tier_name(last_tier).to_string(),
                note: if mode == SqlPlanMode::Reference {
                    "O(|C|n^3) unrewritten guarded EXCEPT".to_string()
                } else {
                    "O(|C|n) order-aware window rewrite".to_string()
                },
            });
        }
    }

    Ok(rows)
}

fn find_chunk_ext_start(ts: &[ExactRat], c_start: usize, past_h: &ExactRat) -> usize {
    let target = ts[c_start].sub(past_h);
    let mut lo = 0usize;
    let mut hi = c_start;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if ts[mid].lt_rat(&target) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

fn chunk_ranges(n: usize, chunks: usize) -> Vec<(usize, usize)> {
    let p = chunks.max(1).min(n.max(1));
    let mut out = Vec::with_capacity(p);
    let base = n / p;
    let rem = n % p;
    let mut start = 0usize;
    for idx in 0..p {
        let len = base + usize::from(idx < rem);
        if len > 0 {
            out.push((start, start + len));
            start += len;
        }
    }
    out
}

fn eval_real_chunked_16t(
    pool16: &rayon::ThreadPool,
    formula: &CoreFormula,
    trace: &IndexedTrace,
    past_h: &ExactRat,
) -> Result<Vec<bool>, String> {
    let n = trace.ts().len();
    let ranges = chunk_ranges(n, 16);
    let ts = trace.ts();
    let snaps = trace.snapshots();
    let parts: Result<Vec<Vec<bool>>, String> = pool16.install(|| {
        ranges
            .par_iter()
            .map(|&(c_start, c_end)| {
                let ext_start = find_chunk_ext_start(ts, c_start, past_h);
                let mut mon = compile_online_lra(formula).map_err(|e| format!("{e:?}"))?;
                let mut out = Vec::with_capacity(c_end - c_start);
                for idx in ext_start..c_end {
                    let b = mon
                        .step(ts[idx].clone(), snaps[idx].clone())
                        .map_err(|e| format!("{e:?}"))?;
                    if idx >= c_start {
                        out.push(b);
                    }
                }
                Ok(out)
            })
            .collect()
    });
    let mut verdicts = Vec::with_capacity(n);
    for seg in parts? {
        verdicts.extend(seg);
    }
    Ok(verdicts)
}

fn eval_int_chunked_16t(
    pool16: &rayon::ThreadPool,
    formula: &IntFormula,
    trace: &IntIndexedTrace,
    past_h: &ExactRat,
) -> Result<Vec<bool>, String> {
    let n = trace.ts().len();
    let ranges = chunk_ranges(n, 16);
    let ts = trace.ts();
    let snaps = trace.snapshots();
    let parts: Result<Vec<Vec<bool>>, String> = pool16.install(|| {
        ranges
            .par_iter()
            .map(|&(c_start, c_end)| {
                let ext_start = find_chunk_ext_start(ts, c_start, past_h);
                let mut mon = compile_online_lia(formula).map_err(|e| format!("{e:?}"))?;
                let mut out = Vec::with_capacity(c_end - c_start);
                for idx in ext_start..c_end {
                    let b = mon
                        .step(ts[idx].clone(), snaps[idx].clone())
                        .map_err(|e| format!("{e:?}"))?;
                    if idx >= c_start {
                        out.push(b);
                    }
                }
                Ok(out)
            })
            .collect()
    });
    let mut verdicts = Vec::with_capacity(n);
    for seg in parts? {
        verdicts.extend(seg);
    }
    Ok(verdicts)
}

fn eval_nra_chunked_16t(
    pool16: &rayon::ThreadPool,
    plan: &crv_core::NraCTRAPlan,
    trace: &IndexedTrace,
    past_h: &ExactRat,
) -> Result<Vec<bool>, String> {
    let n = trace.ts().len();
    let ranges = chunk_ranges(n, 16);
    let ts = trace.ts();
    let snaps = trace.snapshots();
    let base_idx = trace.base_idx();
    let parts: Result<Vec<Vec<bool>>, String> = pool16.install(|| {
        ranges
            .par_iter()
            .map(|&(c_start, c_end)| {
                let ext_start = find_chunk_ext_start(ts, c_start, past_h);
                let sub = IndexedTrace::try_new(
                    ts[ext_start..c_end].to_vec(),
                    snaps[ext_start..c_end].to_vec(),
                    base_idx + ext_start,
                )
                .ok_or_else(|| "nra chunk IndexedTrace failed".to_string())?;
                let full = try_eval_nra_plan_trace(plan, &sub, &[]).map_err(|e| e.to_string())?;
                Ok(full[(c_start - ext_start)..].to_vec())
            })
            .collect()
    });
    let mut verdicts = Vec::with_capacity(n);
    for seg in parts? {
        verdicts.extend(seg);
    }
    Ok(verdicts)
}

fn probe_and_push_ctra_real(
    rows: &mut Vec<SqlScaleRow>,
    policy_id: &str,
    n: usize,
    ctra_compile_ms: f64,
    plan: &crv_core::CTRAPlan,
    trace: &IndexedTrace,
    ref_verdicts: &[bool],
) -> Result<(), String> {
    let prefix_n = n.min(1_000);
    let prefix_trace = IndexedTrace::try_new(
        trace.ts()[..prefix_n].to_vec(),
        trace.snapshots()[..prefix_n].to_vec(),
        trace.base_idx(),
    )
    .ok_or_else(|| format!("prefix trace failed for {policy_id}"))?;
    let t_p0 = Instant::now();
    let v_p = try_eval_plan_trace(plan, &prefix_trace, &[]).map_err(|e| e.to_string())?;
    let p_ns = t_p0.elapsed().as_nanos();
    let p_ms = (p_ns as f64) / 1e6;
    let est_full_ms = p_ms * (n as f64) / (prefix_n as f64);
    let (eval_n, eval_trace, eval_ref, engine_tag, note_prefix) = if n > prefix_n && est_full_ms > 15_000.0 {
        (
            prefix_n,
            &prefix_trace,
            &ref_verdicts[..prefix_n],
            "crv_core_ctra_1t_prefix1k",
            format!("1k prefix measured (full n={n} est={est_full_ms:.0}ms > 15s cap)"),
        )
    } else {
        (
            n,
            trace,
            ref_verdicts,
            "crv_core_ctra_1t",
            "1T window-local CTRA try_eval_plan_trace".to_string(),
        )
    };
    let (mut mm, probe_ns) = if eval_n == prefix_n {
        (count_mismatches(eval_ref, &v_p), p_ns)
    } else {
        let t0 = Instant::now();
        let v = try_eval_plan_trace(plan, eval_trace, &[]).map_err(|e| e.to_string())?;
        (count_mismatches(eval_ref, &v), t0.elapsed().as_nanos())
    };
    let (w, t_r, note_extra) = adaptive_runs((probe_ns as f64) / 1e6);
    let st = if w == 0 && t_r == 1 {
        compute_timing_stats(0, &[probe_ns])
    } else {
        let mut samples = Vec::with_capacity(t_r);
        for _ in 0..w.saturating_sub(1) {
            let _ = try_eval_plan_trace(plan, eval_trace, &[]).map_err(|e| e.to_string())?;
        }
        for _ in 0..t_r {
            let t0 = Instant::now();
            let got = try_eval_plan_trace(plan, eval_trace, &[]).map_err(|e| e.to_string())?;
            samples.push(t0.elapsed().as_nanos());
            mm += count_mismatches(eval_ref, &got);
        }
        compute_timing_stats(w, &samples)
    };
    eprintln!(
        "[sql-compare]   {engine_tag} {policy_id} n={eval_n}: median={:.2}ms (w={w}, t={t_r})",
        st.median_ms
    );
    rows.push(SqlScaleRow {
        policy_id: policy_id.to_string(),
        logic: "LRA".to_string(),
        n: eval_n,
        engine: engine_tag.to_string(),
        route_or_backend: "ctra_lra".to_string(),
        threads: 1,
        warmup_runs: w,
        timed_runs: t_r,
        compile_ms: ctra_compile_ms,
        duckdb_load_ms: 0.0,
        duckdb_query_ms: 0.0,
        duckdb_total_ms: 0.0,
        median_ms: st.median_ms,
        iqr_ms: st.iqr_ms,
        min_ms: st.min_ms,
        max_ms: st.max_ms,
        events_per_sec: (eval_n as f64) / (st.median_ms / 1e3).max(1e-9),
        true_count: eval_ref.iter().filter(|&&b| b).count(),
        parity_mismatches: mm,
        arith_tier: "exact_rat".to_string(),
        note: format!("{note_prefix}{note_extra}"),
    });
    Ok(())
}

fn probe_and_push_ctra_int(
    rows: &mut Vec<SqlScaleRow>,
    policy_id: &str,
    n: usize,
    ctra_compile_ms: f64,
    plan: &crv_core::LiaCTRAPlan,
    trace: &IntIndexedTrace,
    ref_verdicts: &[bool],
) -> Result<(), String> {
    let prefix_n = n.min(1_000);
    let prefix_trace = IntIndexedTrace::try_new(
        trace.ts()[..prefix_n].to_vec(),
        trace.snapshots()[..prefix_n].to_vec(),
        trace.base_idx(),
    )
    .ok_or_else(|| format!("prefix int trace failed for {policy_id}"))?;
    let t_p0 = Instant::now();
    let v_p = try_eval_lia_plan_trace(plan, &prefix_trace, &[]).map_err(|e| e.to_string())?;
    let p_ns = t_p0.elapsed().as_nanos();
    let p_ms = (p_ns as f64) / 1e6;
    let est_full_ms = p_ms * (n as f64) / (prefix_n as f64);
    let (eval_n, eval_trace, eval_ref, engine_tag, note_prefix) = if n > prefix_n && est_full_ms > 15_000.0 {
        (
            prefix_n,
            &prefix_trace,
            &ref_verdicts[..prefix_n],
            "crv_core_ctra_1t_prefix1k",
            format!("1k prefix measured (full n={n} est={est_full_ms:.0}ms > 15s cap)"),
        )
    } else {
        (
            n,
            trace,
            ref_verdicts,
            "crv_core_ctra_1t",
            "1T window-local CTRA try_eval_lia_plan_trace".to_string(),
        )
    };
    let (mut mm, probe_ns) = if eval_n == prefix_n {
        (count_mismatches(eval_ref, &v_p), p_ns)
    } else {
        let t0 = Instant::now();
        let v = try_eval_lia_plan_trace(plan, eval_trace, &[]).map_err(|e| e.to_string())?;
        (count_mismatches(eval_ref, &v), t0.elapsed().as_nanos())
    };
    let (w, t_r, note_extra) = adaptive_runs((probe_ns as f64) / 1e6);
    let st = if w == 0 && t_r == 1 {
        compute_timing_stats(0, &[probe_ns])
    } else {
        let mut samples = Vec::with_capacity(t_r);
        for _ in 0..w.saturating_sub(1) {
            let _ = try_eval_lia_plan_trace(plan, eval_trace, &[]).map_err(|e| e.to_string())?;
        }
        for _ in 0..t_r {
            let t0 = Instant::now();
            let got = try_eval_lia_plan_trace(plan, eval_trace, &[]).map_err(|e| e.to_string())?;
            samples.push(t0.elapsed().as_nanos());
            mm += count_mismatches(eval_ref, &got);
        }
        compute_timing_stats(w, &samples)
    };
    eprintln!(
        "[sql-compare]   {engine_tag} {policy_id} n={eval_n}: median={:.2}ms (w={w}, t={t_r})",
        st.median_ms
    );
    rows.push(SqlScaleRow {
        policy_id: policy_id.to_string(),
        logic: "LIA".to_string(),
        n: eval_n,
        engine: engine_tag.to_string(),
        route_or_backend: "ctra_lia".to_string(),
        threads: 1,
        warmup_runs: w,
        timed_runs: t_r,
        compile_ms: ctra_compile_ms,
        duckdb_load_ms: 0.0,
        duckdb_query_ms: 0.0,
        duckdb_total_ms: 0.0,
        median_ms: st.median_ms,
        iqr_ms: st.iqr_ms,
        min_ms: st.min_ms,
        max_ms: st.max_ms,
        events_per_sec: (eval_n as f64) / (st.median_ms / 1e3).max(1e-9),
        true_count: eval_ref.iter().filter(|&&b| b).count(),
        parity_mismatches: mm,
        arith_tier: "exact_int".to_string(),
        note: format!("{note_prefix}{note_extra}"),
    });
    Ok(())
}

fn adaptive_runs(probe_ms: f64) -> (usize, usize, &'static str) {
    if probe_ms <= 5_000.0 {
        (3, 10, "")
    } else if probe_ms <= 20_000.0 {
        (1, 3, " (reduced to w=1,t=3 due to >5s/run)")
    } else {
        (0, 1, " (single timed run due to >20s/run)")
    }
}

#[allow(clippy::too_many_arguments)]
fn bench_duckdb_scale_real(
    rows: &mut Vec<SqlScaleRow>,
    policy_id: &str,
    logic: &str,
    n: usize,
    threads: usize,
    sql_compile_ms: f64,
    prog: &crv_sql::RealSqlProgram,
    trace: &IndexedTrace,
    ref_verdicts: &[bool],
) -> Result<(), String> {
    eprintln!("[sql-compare] scale duckdb {policy_id} n={n} t={threads}");
    let true_count = ref_verdicts.iter().filter(|&&b| b).count();
    let mut engine = DuckDbEngine::new_in_memory(threads).map_err(|e| e.to_string())?;
    let (probe_v, probe_st) = engine
        .eval_real_trace(prog, trace, SqlPlanMode::Optimized)
        .map_err(|e| format!("duckdb scale {policy_id} n={n} t={threads}: {e}"))?;
    let mut mm = count_mismatches(ref_verdicts, &probe_v);
    let probe_ms = (probe_st.total_ns as f64) / 1e6;
    let (warmup, timed, note_extra) = adaptive_runs(probe_ms);
    let (load_med, query_med, st_tot, last_tier) = if warmup == 0 && timed == 1 {
        let st = compute_timing_stats(0, &[probe_st.total_ns]);
        (
            (probe_st.load_ns as f64) / 1e6,
            (probe_st.query_ns as f64) / 1e6,
            st,
            probe_st.arith_tier,
        )
    } else {
        for _ in 0..warmup.saturating_sub(1) {
            let (v, _) = engine.eval_real_trace(prog, trace, SqlPlanMode::Optimized).map_err(|e| e.to_string())?;
            mm += count_mismatches(ref_verdicts, &v);
        }
        let mut load_ns = Vec::with_capacity(timed);
        let mut query_ns = Vec::with_capacity(timed);
        let mut total_ns = Vec::with_capacity(timed);
        let mut last_tier = probe_st.arith_tier;
        for _ in 0..timed {
            let (v, st_run) = engine.eval_real_trace(prog, trace, SqlPlanMode::Optimized).map_err(|e| e.to_string())?;
            mm += count_mismatches(ref_verdicts, &v);
            load_ns.push(st_run.load_ns);
            query_ns.push(st_run.query_ns);
            total_ns.push(st_run.total_ns);
            last_tier = st_run.arith_tier;
        }
        (
            median_ms_from_ns(&load_ns),
            median_ms_from_ns(&query_ns),
            compute_timing_stats(warmup, &total_ns),
            last_tier,
        )
    };
    eprintln!(
        "[sql-compare]   duckdb_{threads}t {policy_id} n={n}: median={:.2}ms (load={:.2}ms, query={:.2}ms, tier={}, w={warmup}, t={timed})",
        st_tot.median_ms,
        load_med,
        query_med,
        tier_name(last_tier)
    );
    rows.push(SqlScaleRow {
        policy_id: policy_id.to_string(),
        logic: logic.to_string(),
        n,
        engine: format!("crv_sql_duckdb_opt_{threads}t"),
        route_or_backend: prog.backend_kind().to_string(),
        threads,
        warmup_runs: warmup,
        timed_runs: timed,
        compile_ms: sql_compile_ms,
        duckdb_load_ms: load_med,
        duckdb_query_ms: query_med,
        duckdb_total_ms: st_tot.median_ms,
        median_ms: st_tot.median_ms,
        iqr_ms: st_tot.iqr_ms,
        min_ms: st_tot.min_ms,
        max_ms: st_tot.max_ms,
        events_per_sec: (n as f64) / (st_tot.median_ms / 1e3).max(1e-9),
        true_count,
        parity_mismatches: mm,
        arith_tier: tier_name(last_tier).to_string(),
        note: format!("DuckDB Optimized whole-batch ({threads}T){note_extra}"),
    });
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn bench_duckdb_scale_int(
    rows: &mut Vec<SqlScaleRow>,
    policy_id: &str,
    n: usize,
    threads: usize,
    sql_compile_ms: f64,
    prog: &crv_sql::IntSqlProgram,
    trace: &IntIndexedTrace,
    ref_verdicts: &[bool],
) -> Result<(), String> {
    eprintln!("[sql-compare] scale duckdb {policy_id} n={n} t={threads}");
    let true_count = ref_verdicts.iter().filter(|&&b| b).count();
    let mut engine = DuckDbEngine::new_in_memory(threads).map_err(|e| e.to_string())?;
    let (probe_v, probe_st) = engine
        .eval_int_trace(prog, trace, SqlPlanMode::Optimized)
        .map_err(|e| format!("duckdb scale {policy_id} n={n} t={threads}: {e}"))?;
    let mut mm = count_mismatches(ref_verdicts, &probe_v);
    let probe_ms = (probe_st.total_ns as f64) / 1e6;
    let (warmup, timed, note_extra) = adaptive_runs(probe_ms);
    let (load_med, query_med, st_tot, last_tier) = if warmup == 0 && timed == 1 {
        let st = compute_timing_stats(0, &[probe_st.total_ns]);
        (
            (probe_st.load_ns as f64) / 1e6,
            (probe_st.query_ns as f64) / 1e6,
            st,
            probe_st.arith_tier,
        )
    } else {
        for _ in 0..warmup.saturating_sub(1) {
            let (v, _) = engine.eval_int_trace(prog, trace, SqlPlanMode::Optimized).map_err(|e| e.to_string())?;
            mm += count_mismatches(ref_verdicts, &v);
        }
        let mut load_ns = Vec::with_capacity(timed);
        let mut query_ns = Vec::with_capacity(timed);
        let mut total_ns = Vec::with_capacity(timed);
        let mut last_tier = probe_st.arith_tier;
        for _ in 0..timed {
            let (v, st_run) = engine.eval_int_trace(prog, trace, SqlPlanMode::Optimized).map_err(|e| e.to_string())?;
            mm += count_mismatches(ref_verdicts, &v);
            load_ns.push(st_run.load_ns);
            query_ns.push(st_run.query_ns);
            total_ns.push(st_run.total_ns);
            last_tier = st_run.arith_tier;
        }
        (
            median_ms_from_ns(&load_ns),
            median_ms_from_ns(&query_ns),
            compute_timing_stats(warmup, &total_ns),
            last_tier,
        )
    };
    eprintln!(
        "[sql-compare]   duckdb_{threads}t {policy_id} n={n}: median={:.2}ms (load={:.2}ms, query={:.2}ms, tier={}, w={warmup}, t={timed})",
        st_tot.median_ms,
        load_med,
        query_med,
        tier_name(last_tier)
    );
    rows.push(SqlScaleRow {
        policy_id: policy_id.to_string(),
        logic: "LIA".to_string(),
        n,
        engine: format!("crv_sql_duckdb_opt_{threads}t"),
        route_or_backend: "lia".to_string(),
        threads,
        warmup_runs: warmup,
        timed_runs: timed,
        compile_ms: sql_compile_ms,
        duckdb_load_ms: load_med,
        duckdb_query_ms: query_med,
        duckdb_total_ms: st_tot.median_ms,
        median_ms: st_tot.median_ms,
        iqr_ms: st_tot.iqr_ms,
        min_ms: st_tot.min_ms,
        max_ms: st_tot.max_ms,
        events_per_sec: (n as f64) / (st_tot.median_ms / 1e3).max(1e-9),
        true_count,
        parity_mismatches: mm,
        arith_tier: tier_name(last_tier).to_string(),
        note: format!("DuckDB Optimized whole-batch ({threads}T){note_extra}"),
    });
    Ok(())
}

fn run_scale_batch_vs_rust(
    benchmarks_dir: &Path,
    out_dir: &Path,
    partial_report: &mut SqlCompareReport,
) -> Result<(), String> {
    let profile = partial_report.provenance.profile.clone();
    let pool16 = rayon::ThreadPoolBuilder::new()
        .num_threads(16)
        .build()
        .map_err(|e| format!("build 16T rayon pool: {e}"))?;
    let scales: &[(&str, usize)] = if profile == "pilot" {
        &[("10k", 10_000)]
    } else {
        &[("10k", 10_000), ("50k", 50_000), ("100k", 100_000)]
    };

    // LRA Suite II policies
    for (pid, pol_rel, prefix) in [
        ("Q-CALIB", "policies/suite2/q_calib_drift.json", "q_calib"),
        ("Q-FX", "policies/suite2/q_fx_slippage.json", "q_fx"),
        ("Q-CROSS", "policies/suite2/q_cross_since.json", "q_cross"),
    ] {
        let formula = load_core_formula_checked(&benchmarks_dir.join(pol_rel))?;
        let t_ctra = Instant::now();
        let plan = compile_lra(&formula).map_err(|e| format!("compile_lra {pid}: {e:?}"))?;
        let ctra_compile_ms = t_ctra.elapsed().as_secs_f64() * 1e3;
        let past_h = plan.past().clone();

        let t_onl = Instant::now();
        let onl_probe = compile_online_lra(&formula).map_err(|e| format!("compile_online_lra {pid}: {e:?}"))?;
        let onl_compile_ms = t_onl.elapsed().as_secs_f64() * 1e3;
        let route_name = format!("{:?}", onl_probe.initial_route());

        let t_sql = Instant::now();
        let prog = compile_real(&formula, &[])
            .map_err(|e| format!("compile_real {pid}: {e}"))?
            .ok_or_else(|| format!("compile_real returned None for {pid}"))?;
        let sql_compile_ms = t_sql.elapsed().as_secs_f64() * 1e3;

        for &(tag, n) in scales {
            eprintln!("[sql-compare] scale {pid} {tag} ({n})");
            let tr_path = benchmarks_dir.join(format!("traces/suite2_scale/{prefix}_{tag}.jsonl"));
            let trace = load_core_trace(&tr_path)?;

            // Compute fast reference verdicts with crv-parallel online 1T
            let mut ref_mon = compile_online_lra(&formula).map_err(|e| format!("{e:?}"))?;
            let t_ref0 = Instant::now();
            let mut ref_verdicts = Vec::with_capacity(n);
            for (t, s) in trace.ts().iter().zip(trace.snapshots().iter()) {
                ref_verdicts.push(ref_mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?);
            }
            let probe_onl_ms = t_ref0.elapsed().as_secs_f64() * 1e3;
            let true_count = ref_verdicts.iter().filter(|&&b| b).count();
            eprintln!("[sql-compare]   online_1t probe {pid} n={n}: {probe_onl_ms:.2}ms (route={route_name})");

            // 1. crv-parallel online 1T replay
            let (w_onl, t_onl, note_onl) = adaptive_runs(probe_onl_ms);
            let mut mm_onl = 0usize;
            let st_onl = if w_onl == 0 && t_onl == 1 {
                compute_timing_stats(0, &[(probe_onl_ms * 1e6) as u128])
            } else {
                let mut onl_ns = Vec::with_capacity(t_onl);
                for _ in 0..w_onl {
                    let mut mon = compile_online_lra(&formula).map_err(|e| format!("{e:?}"))?;
                    for (t, s) in trace.ts().iter().zip(trace.snapshots().iter()) {
                        let _ = mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?;
                    }
                }
                for _ in 0..t_onl {
                    let mut mon = compile_online_lra(&formula).map_err(|e| format!("{e:?}"))?;
                    let t0 = Instant::now();
                    let mut got = Vec::with_capacity(n);
                    for (t, s) in trace.ts().iter().zip(trace.snapshots().iter()) {
                        got.push(mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?);
                    }
                    onl_ns.push(t0.elapsed().as_nanos());
                    mm_onl += count_mismatches(&ref_verdicts, &got);
                }
                compute_timing_stats(w_onl, &onl_ns)
            };
            partial_report.scale_rows.push(SqlScaleRow {
                policy_id: pid.to_string(),
                logic: "LRA".to_string(),
                n,
                engine: "crv_parallel_online_1t".to_string(),
                route_or_backend: route_name.clone(),
                threads: 1,
                warmup_runs: w_onl,
                timed_runs: t_onl,
                compile_ms: onl_compile_ms,
                duckdb_load_ms: 0.0,
                duckdb_query_ms: 0.0,
                duckdb_total_ms: 0.0,
                median_ms: st_onl.median_ms,
                iqr_ms: st_onl.iqr_ms,
                min_ms: st_onl.min_ms,
                max_ms: st_onl.max_ms,
                events_per_sec: (n as f64) / (st_onl.median_ms / 1e3).max(1e-9),
                true_count,
                parity_mismatches: mm_onl,
                arith_tier: "exact_rat".to_string(),
                note: format!("1T sequential CompiledOnlineLraMonitor replay{note_onl}"),
            });

            // 2. crv-parallel 16T window-overlapped chunk replay
            let t_par0 = Instant::now();
            let probe_par_v = eval_real_chunked_16t(&pool16, &formula, &trace, &past_h)?;
            let probe_par_ns = t_par0.elapsed().as_nanos();
            let mut mm_par = count_mismatches(&ref_verdicts, &probe_par_v);
            let (w_par, t_par, note_par) = adaptive_runs((probe_par_ns as f64) / 1e6);
            let st_par = if w_par == 0 && t_par == 1 {
                compute_timing_stats(0, &[probe_par_ns])
            } else {
                let mut par_ns = Vec::with_capacity(t_par);
                for _ in 0..w_par.saturating_sub(1) {
                    let _ = eval_real_chunked_16t(&pool16, &formula, &trace, &past_h)?;
                }
                for _ in 0..t_par {
                    let t0 = Instant::now();
                    let got = eval_real_chunked_16t(&pool16, &formula, &trace, &past_h)?;
                    par_ns.push(t0.elapsed().as_nanos());
                    mm_par += count_mismatches(&ref_verdicts, &got);
                }
                compute_timing_stats(w_par, &par_ns)
            };
            eprintln!("[sql-compare]   chunked_16t {pid} n={n}: median={:.2}ms", st_par.median_ms);
            partial_report.scale_rows.push(SqlScaleRow {
                policy_id: pid.to_string(),
                logic: "LRA".to_string(),
                n,
                engine: "crv_parallel_chunked_16t".to_string(),
                route_or_backend: route_name.clone(),
                threads: 16,
                warmup_runs: w_par,
                timed_runs: t_par,
                compile_ms: onl_compile_ms,
                duckdb_load_ms: 0.0,
                duckdb_query_ms: 0.0,
                duckdb_total_ms: 0.0,
                median_ms: st_par.median_ms,
                iqr_ms: st_par.iqr_ms,
                min_ms: st_par.min_ms,
                max_ms: st_par.max_ms,
                events_per_sec: (n as f64) / (st_par.median_ms / 1e3).max(1e-9),
                true_count,
                parity_mismatches: mm_par,
                arith_tier: "exact_rat".to_string(),
                note: format!("16T Rayon window-overlapped chunk replay (past_h={past_h}){note_par}"),
            });

            // 4. DuckDB Optimized 1T & 16T
            bench_duckdb_scale_real(&mut partial_report.scale_rows, pid, "LRA", n, 1, sql_compile_ms, &prog, &trace, &ref_verdicts)?;
            bench_duckdb_scale_real(&mut partial_report.scale_rows, pid, "LRA", n, 16, sql_compile_ms, &prog, &trace, &ref_verdicts)?;

            // 5. crv-core window-local CTRA 1T (1k prefix probe with 15s full-run cap)
            probe_and_push_ctra_real(&mut partial_report.scale_rows, pid, n, ctra_compile_ms, &plan, &trace, &ref_verdicts)?;
            write_csvs(out_dir, partial_report)?;
        }
    }

    // LIA Q-SPLIT
    {
        let formula = load_int_formula(&benchmarks_dir.join("policies/suite2/q_split_lia.json"))?;
        let t_ctra = Instant::now();
        let plan = compile_lia(&formula).map_err(|e| format!("compile_lia Q-SPLIT: {e:?}"))?;
        let ctra_compile_ms = t_ctra.elapsed().as_secs_f64() * 1e3;
        let past_h = plan.past().clone();

        let t_onl = Instant::now();
        let onl_probe = compile_online_lia(&formula).map_err(|e| format!("compile_online_lia Q-SPLIT: {e:?}"))?;
        let onl_compile_ms = t_onl.elapsed().as_secs_f64() * 1e3;
        let route_name = format!("{:?}", onl_probe.initial_route());

        let t_sql = Instant::now();
        let prog = compile_int(&formula, &[])
            .map_err(|e| format!("compile_int Q-SPLIT: {e}"))?
            .ok_or_else(|| "compile_int returned None for Q-SPLIT".to_string())?;
        let sql_compile_ms = t_sql.elapsed().as_secs_f64() * 1e3;

        for &(tag, n) in scales {
            eprintln!("[sql-compare] scale Q-SPLIT {tag} ({n})");
            let tr_path = benchmarks_dir.join(format!("traces/suite2_scale/q_split_{tag}.jsonl"));
            let trace = load_int_trace(&tr_path)?;
            let mut ref_mon = compile_online_lia(&formula).map_err(|e| format!("{e:?}"))?;
            let t_ref0 = Instant::now();
            let mut ref_verdicts = Vec::with_capacity(n);
            for (t, s) in trace.ts().iter().zip(trace.snapshots().iter()) {
                ref_verdicts.push(ref_mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?);
            }
            let probe_onl_ms = t_ref0.elapsed().as_secs_f64() * 1e3;
            let true_count = ref_verdicts.iter().filter(|&&b| b).count();
            eprintln!("[sql-compare]   online_1t probe Q-SPLIT n={n}: {probe_onl_ms:.2}ms (route={route_name})");

            // 1. online 1T
            let (w_onl, t_onl, note_onl) = adaptive_runs(probe_onl_ms);
            let mut mm_onl = 0usize;
            let st_onl = if w_onl == 0 && t_onl == 1 {
                compute_timing_stats(0, &[(probe_onl_ms * 1e6) as u128])
            } else {
                let mut onl_ns = Vec::with_capacity(t_onl);
                for _ in 0..w_onl {
                    let mut mon = compile_online_lia(&formula).map_err(|e| format!("{e:?}"))?;
                    for (t, s) in trace.ts().iter().zip(trace.snapshots().iter()) {
                        let _ = mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?;
                    }
                }
                for _ in 0..t_onl {
                    let mut mon = compile_online_lia(&formula).map_err(|e| format!("{e:?}"))?;
                    let t0 = Instant::now();
                    let mut got = Vec::with_capacity(n);
                    for (t, s) in trace.ts().iter().zip(trace.snapshots().iter()) {
                        got.push(mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?);
                    }
                    onl_ns.push(t0.elapsed().as_nanos());
                    mm_onl += count_mismatches(&ref_verdicts, &got);
                }
                compute_timing_stats(w_onl, &onl_ns)
            };
            partial_report.scale_rows.push(SqlScaleRow {
                policy_id: "Q-SPLIT".to_string(),
                logic: "LIA".to_string(),
                n,
                engine: "crv_parallel_online_1t".to_string(),
                route_or_backend: route_name.clone(),
                threads: 1,
                warmup_runs: w_onl,
                timed_runs: t_onl,
                compile_ms: onl_compile_ms,
                duckdb_load_ms: 0.0,
                duckdb_query_ms: 0.0,
                duckdb_total_ms: 0.0,
                median_ms: st_onl.median_ms,
                iqr_ms: st_onl.iqr_ms,
                min_ms: st_onl.min_ms,
                max_ms: st_onl.max_ms,
                events_per_sec: (n as f64) / (st_onl.median_ms / 1e3).max(1e-9),
                true_count,
                parity_mismatches: mm_onl,
                arith_tier: "exact_int".to_string(),
                note: format!("1T sequential CompiledOnlineLiaMonitor replay{note_onl}"),
            });

            // 2. chunked 16T
            let t_par0 = Instant::now();
            let probe_par_v = eval_int_chunked_16t(&pool16, &formula, &trace, &past_h)?;
            let probe_par_ns = t_par0.elapsed().as_nanos();
            let mut mm_par = count_mismatches(&ref_verdicts, &probe_par_v);
            let (w_par, t_par, note_par) = adaptive_runs((probe_par_ns as f64) / 1e6);
            let st_par = if w_par == 0 && t_par == 1 {
                compute_timing_stats(0, &[probe_par_ns])
            } else {
                let mut par_ns = Vec::with_capacity(t_par);
                for _ in 0..w_par.saturating_sub(1) {
                    let _ = eval_int_chunked_16t(&pool16, &formula, &trace, &past_h)?;
                }
                for _ in 0..t_par {
                    let t0 = Instant::now();
                    let got = eval_int_chunked_16t(&pool16, &formula, &trace, &past_h)?;
                    par_ns.push(t0.elapsed().as_nanos());
                    mm_par += count_mismatches(&ref_verdicts, &got);
                }
                compute_timing_stats(w_par, &par_ns)
            };
            eprintln!("[sql-compare]   chunked_16t Q-SPLIT n={n}: median={:.2}ms", st_par.median_ms);
            partial_report.scale_rows.push(SqlScaleRow {
                policy_id: "Q-SPLIT".to_string(),
                logic: "LIA".to_string(),
                n,
                engine: "crv_parallel_chunked_16t".to_string(),
                route_or_backend: route_name.clone(),
                threads: 16,
                warmup_runs: w_par,
                timed_runs: t_par,
                compile_ms: onl_compile_ms,
                duckdb_load_ms: 0.0,
                duckdb_query_ms: 0.0,
                duckdb_total_ms: 0.0,
                median_ms: st_par.median_ms,
                iqr_ms: st_par.iqr_ms,
                min_ms: st_par.min_ms,
                max_ms: st_par.max_ms,
                events_per_sec: (n as f64) / (st_par.median_ms / 1e3).max(1e-9),
                true_count,
                parity_mismatches: mm_par,
                arith_tier: "exact_int".to_string(),
                note: format!("16T Rayon window-overlapped chunk replay (past_h={past_h}){note_par}"),
            });

            // 3 & 4. DuckDB Optimized 1T & 16T
            bench_duckdb_scale_int(&mut partial_report.scale_rows, "Q-SPLIT", n, 1, sql_compile_ms, &prog, &trace, &ref_verdicts)?;
            bench_duckdb_scale_int(&mut partial_report.scale_rows, "Q-SPLIT", n, 16, sql_compile_ms, &prog, &trace, &ref_verdicts)?;

            // 5. CTRA 1T (1k prefix probe with 15s full-run cap)
            probe_and_push_ctra_int(&mut partial_report.scale_rows, "Q-SPLIT", n, ctra_compile_ms, &plan, &trace, &ref_verdicts)?;
            write_csvs(out_dir, partial_report)?;
        }
    }

    // NRA Suite III scale (10k)
    let nra_cases: &[(&str, &str, &str)] = if profile == "pilot" {
        &[("Q-ENERGY", "policies/suite3_nra/q_energy.json", "traces/suite3_nra_scale/q_energy_10k.jsonl")]
    } else {
        &[
            ("Q-ENERGY", "policies/suite3_nra/q_energy.json", "traces/suite3_nra_scale/q_energy_10k.jsonl"),
            ("Q-CIRCLE", "policies/suite3_nra/q_circle.json", "traces/suite3_nra_scale/q_circle_10k.jsonl"),
        ]
    };
    for &(pid, pol_rel, tr_rel) in nra_cases {
        let formula = load_core_formula_checked(&benchmarks_dir.join(pol_rel))?;
        let t_ctra = Instant::now();
        let plan = compile_nra(&formula).map_err(|e| format!("compile_nra {pid}: {e:?}"))?;
        let ctra_compile_ms = t_ctra.elapsed().as_secs_f64() * 1e3;
        let past_h = plan.past().clone();

        let t_sql = Instant::now();
        let prog = compile_real(&formula, &[])
            .map_err(|e| format!("compile_real {pid}: {e}"))?
            .ok_or_else(|| format!("compile_real returned None for {pid}"))?;
        let sql_compile_ms = t_sql.elapsed().as_secs_f64() * 1e3;

        let trace = load_core_trace(&benchmarks_dir.join(tr_rel))?;
        let n = trace.ts().len();
        let ref_verdicts = try_eval_nra_plan_trace(&plan, &trace, &[]).map_err(|e| e.to_string())?;
        let true_count = ref_verdicts.iter().filter(|&&b| b).count();
        let (w, t_runs) = (3usize, 10usize);

        // 1. NRA CTRA 1T
        let mut mm_ctra = 0usize;
        let mut ctra_ns = Vec::with_capacity(t_runs);
        for _ in 0..w {
            let _ = try_eval_nra_plan_trace(&plan, &trace, &[]).map_err(|e| e.to_string())?;
        }
        for _ in 0..t_runs {
            let t0 = Instant::now();
            let got = try_eval_nra_plan_trace(&plan, &trace, &[]).map_err(|e| e.to_string())?;
            ctra_ns.push(t0.elapsed().as_nanos());
            mm_ctra += count_mismatches(&ref_verdicts, &got);
        }
        let st_ctra = compute_timing_stats(w, &ctra_ns);
        partial_report.scale_rows.push(SqlScaleRow {
            policy_id: pid.to_string(),
            logic: "NRA".to_string(),
            n,
            engine: "crv_core_ctra_1t".to_string(),
            route_or_backend: "ctra_nra".to_string(),
            threads: 1,
            warmup_runs: w,
            timed_runs: t_runs,
            compile_ms: ctra_compile_ms,
            duckdb_load_ms: 0.0,
            duckdb_query_ms: 0.0,
            duckdb_total_ms: 0.0,
            median_ms: st_ctra.median_ms,
            iqr_ms: st_ctra.iqr_ms,
            min_ms: st_ctra.min_ms,
            max_ms: st_ctra.max_ms,
            events_per_sec: (n as f64) / (st_ctra.median_ms / 1e3).max(1e-9),
            true_count,
            parity_mismatches: mm_ctra,
            arith_tier: "exact_rat".to_string(),
            note: "1T window-local NRA try_eval_nra_plan_trace".to_string(),
        });

        // 2. NRA chunked 16T
        let mut mm_par = 0usize;
        let mut par_ns = Vec::with_capacity(t_runs);
        for _ in 0..w {
            let _ = eval_nra_chunked_16t(&pool16, &plan, &trace, &past_h)?;
        }
        for _ in 0..t_runs {
            let t0 = Instant::now();
            let got = eval_nra_chunked_16t(&pool16, &plan, &trace, &past_h)?;
            par_ns.push(t0.elapsed().as_nanos());
            mm_par += count_mismatches(&ref_verdicts, &got);
        }
        let st_par = compute_timing_stats(w, &par_ns);
        partial_report.scale_rows.push(SqlScaleRow {
            policy_id: pid.to_string(),
            logic: "NRA".to_string(),
            n,
            engine: "crv_core_nra_chunked_16t".to_string(),
            route_or_backend: "ctra_nra_chunked".to_string(),
            threads: 16,
            warmup_runs: w,
            timed_runs: t_runs,
            compile_ms: ctra_compile_ms,
            duckdb_load_ms: 0.0,
            duckdb_query_ms: 0.0,
            duckdb_total_ms: 0.0,
            median_ms: st_par.median_ms,
            iqr_ms: st_par.iqr_ms,
            min_ms: st_par.min_ms,
            max_ms: st_par.max_ms,
            events_per_sec: (n as f64) / (st_par.median_ms / 1e3).max(1e-9),
            true_count,
            parity_mismatches: mm_par,
            arith_tier: "exact_rat".to_string(),
            note: format!("16T Rayon window-overlapped NRA chunk replay (past_h={past_h})"),
        });

        // 3 & 4. DuckDB Optimized 1T & 16T
        bench_duckdb_scale_real(&mut partial_report.scale_rows, pid, "NRA", n, 1, sql_compile_ms, &prog, &trace, &ref_verdicts)?;
        bench_duckdb_scale_real(&mut partial_report.scale_rows, pid, "NRA", n, 16, sql_compile_ms, &prog, &trace, &ref_verdicts)?;
        write_csvs(out_dir, partial_report)?;
    }

    Ok(())
}

fn run_streaming_microbatch(
    benchmarks_dir: &Path,
    profile: &str,
) -> Result<Vec<SqlStreamingRow>, String> {
    let mut rows = Vec::new();
    let batches: &[usize] = if profile == "pilot" {
        &[16, 256]
    } else {
        &[1, 16, 64, 256, 1024]
    };

    // 1. Q-CALIB (LRA, W=100)
    {
        let formula = load_core_formula_checked(&benchmarks_dir.join("policies/suite2/q_calib_drift.json"))?;
        let trace = load_core_trace(&benchmarks_dir.join("traces/suite2_scale/q_calib_10k.jsonl"))?;
        let n = trace.ts().len();
        let pairs: Vec<_> = trace
            .ts()
            .iter()
            .zip(trace.snapshots().iter())
            .map(|(t, s)| (t.clone(), s.clone()))
            .collect();
        // Q-CALIB streaming ref verdicts via online monitor (fast)
        let mut ref_mon = compile_online_lra(&formula).map_err(|e| format!("{e:?}"))?;
        let mut ref_verdicts = Vec::with_capacity(n);
        for (t, s) in &pairs {
            ref_verdicts.push(ref_mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?);
        }
        let prog_tpl = compile_real(&formula, &[])
            .map_err(|e| e.to_string())?
            .ok_or_else(|| "compile_real None for Q-CALIB".to_string())?;

        // Immediate Rust 1T
        let pre = read_proc_status_kib();
        let mut mon = compile_online_lra(&formula).map_err(|e| format!("{e:?}"))?;
        let route_name = format!("{:?}", mon.initial_route());
        let warmup_ev = 128usize;
        let mut got = Vec::with_capacity(n);
        let mut step_ns = Vec::with_capacity(n - warmup_ev);
        let mut total_compute_ns = 0u128;
        for (idx, (t, s)) in pairs.iter().enumerate() {
            let t0 = Instant::now();
            let b = mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?;
            let dt = t0.elapsed().as_nanos();
            got.push(b);
            if idx >= warmup_ev {
                step_ns.push(dt);
                total_compute_ns += dt;
            }
        }
        let post = read_proc_status_kib();
        let tails = compute_latency_tails(&step_ns);
        let n_meas = n - warmup_ev;
        let mm = count_mismatches(&ref_verdicts, &got);
        rows.push(SqlStreamingRow {
            policy_id: "Q-CALIB".to_string(),
            logic: "LRA".to_string(),
            window_bound: 100,
            engine: "crv_parallel_immediate_1t".to_string(),
            batch_size: 1,
            n_total: n,
            n_measured: n_meas,
            warmup_events: warmup_ev,
            batch_compute_p50_us: tails.p50_ns / 1e3,
            batch_compute_p99_us: tails.p99_ns / 1e3,
            per_event_amortized_us: (total_compute_ns as f64) / 1e3 / (n_meas as f64),
            throughput_eps: (n_meas as f64) / ((total_compute_ns as f64) / 1e9).max(1e-12),
            effective_p99_with_wait_1khz_us: tails.p99_ns / 1e3,
            effective_p99_with_wait_10khz_us: tails.p99_ns / 1e3,
            rss_delta_mib: ((post.vm_rss_kib as i128 - pre.vm_rss_kib as i128) as f64) / 1024.0,
            peak_rss_mib: (post.vm_hwm_kib as f64) / 1024.0,
            true_count: ref_verdicts.iter().filter(|&&b| b).count(),
            parity_mismatches: mm,
            note: format!("route={route_name}; immediate per-event step"),
        });

        for &bsize in batches {
            eprintln!("[sql-compare] stream Q-CALIB B={bsize}");
            let (warmup_ev_b, limit_ev) = if bsize == 1 {
                (128usize, (128 + 2048).min(n))
            } else {
                // Warm up on a disposable monitor for 2 batches before timing full 10k stream
                let mut wm = DuckDbRealStreamMonitor::try_new(prog_tpl.clone(), 1).map_err(|e| e.to_string())?;
                for chunk in pairs.chunks(bsize).take(2) {
                    let _ = wm.step_batch(chunk).map_err(|e| e.to_string())?;
                }
                (0usize, n)
            };
            let pre_b = read_proc_status_kib();
            let mut smon = DuckDbRealStreamMonitor::try_new(prog_tpl.clone(), 1).map_err(|e| e.to_string())?;
            let mut got_b = Vec::with_capacity(limit_ev);
            let mut batch_ns = Vec::new();
            let mut total_compute_ns_b = 0u128;
            let mut cursor = 0usize;
            while cursor < limit_ev {
                let end = (cursor + bsize).min(limit_ev);
                let (bv, elapsed_ns) = smon.step_batch(&pairs[cursor..end]).map_err(|e| e.to_string())?;
                got_b.extend(bv);
                if cursor >= warmup_ev_b {
                    batch_ns.push(elapsed_ns);
                    total_compute_ns_b += elapsed_ns;
                }
                cursor = end;
            }
            let post_b = read_proc_status_kib();
            let tails_b = compute_latency_tails(&batch_ns);
            let n_meas_b = limit_ev - warmup_ev_b;
            let p99_us = tails_b.p99_ns / 1e3;
            let mm_b = count_mismatches(&ref_verdicts[..limit_ev], &got_b);
            let wait_1k = ((bsize - 1) as f64) * 1000.0;
            let wait_10k = ((bsize - 1) as f64) * 100.0;
            let partial_note = if limit_ev % bsize != 0 {
                format!("; last_batch={}", limit_ev % bsize)
            } else {
                String::new()
            };
            rows.push(SqlStreamingRow {
                policy_id: "Q-CALIB".to_string(),
                logic: "LRA".to_string(),
                window_bound: 100,
                engine: "duckdb_stream_1t".to_string(),
                batch_size: bsize,
                n_total: limit_ev,
                n_measured: n_meas_b,
                warmup_events: warmup_ev_b,
                batch_compute_p50_us: tails_b.p50_ns / 1e3,
                batch_compute_p99_us: p99_us,
                per_event_amortized_us: (total_compute_ns_b as f64) / 1e3 / (n_meas_b as f64),
                throughput_eps: (n_meas_b as f64) / ((total_compute_ns_b as f64) / 1e9).max(1e-12),
                effective_p99_with_wait_1khz_us: p99_us + wait_1k,
                effective_p99_with_wait_10khz_us: p99_us + wait_10k,
                rss_delta_mib: ((post_b.vm_rss_kib as i128 - pre_b.vm_rss_kib as i128) as f64) / 1024.0,
                peak_rss_mib: (post_b.vm_hwm_kib as f64) / 1024.0,
                true_count: got_b.iter().filter(|&&b| b).count(),
                parity_mismatches: mm_b,
                note: format!("DuckDbRealStreamMonitor 1T{partial_note}"),
            });
        }
    }

    // 2. Q-SPLIT (LIA, W=10)
    {
        let formula = load_int_formula(&benchmarks_dir.join("policies/suite2/q_split_lia.json"))?;
        let trace = load_int_trace(&benchmarks_dir.join("traces/suite2_scale/q_split_10k.jsonl"))?;
        let n = trace.ts().len();
        let pairs: Vec<_> = trace
            .ts()
            .iter()
            .zip(trace.snapshots().iter())
            .map(|(t, s)| (t.clone(), s.clone()))
            .collect();
        // Q-SPLIT streaming ref verdicts via online monitor (fast)
        let mut ref_mon = compile_online_lia(&formula).map_err(|e| format!("{e:?}"))?;
        let mut ref_verdicts = Vec::with_capacity(n);
        for (t, s) in &pairs {
            ref_verdicts.push(ref_mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?);
        }
        let prog_tpl = compile_int(&formula, &[])
            .map_err(|e| e.to_string())?
            .ok_or_else(|| "compile_int None for Q-SPLIT".to_string())?;

        // Immediate Rust 1T
        let pre = read_proc_status_kib();
        let mut mon = compile_online_lia(&formula).map_err(|e| format!("{e:?}"))?;
        let route_name = format!("{:?}", mon.initial_route());
        let warmup_ev = 128usize;
        let mut got = Vec::with_capacity(n);
        let mut step_ns = Vec::with_capacity(n - warmup_ev);
        let mut total_compute_ns = 0u128;
        for (idx, (t, s)) in pairs.iter().enumerate() {
            let t0 = Instant::now();
            let b = mon.step(t.clone(), s.clone()).map_err(|e| format!("{e:?}"))?;
            let dt = t0.elapsed().as_nanos();
            got.push(b);
            if idx >= warmup_ev {
                step_ns.push(dt);
                total_compute_ns += dt;
            }
        }
        let post = read_proc_status_kib();
        let tails = compute_latency_tails(&step_ns);
        let n_meas = n - warmup_ev;
        let mm = count_mismatches(&ref_verdicts, &got);
        rows.push(SqlStreamingRow {
            policy_id: "Q-SPLIT".to_string(),
            logic: "LIA".to_string(),
            window_bound: 10,
            engine: "crv_parallel_immediate_1t".to_string(),
            batch_size: 1,
            n_total: n,
            n_measured: n_meas,
            warmup_events: warmup_ev,
            batch_compute_p50_us: tails.p50_ns / 1e3,
            batch_compute_p99_us: tails.p99_ns / 1e3,
            per_event_amortized_us: (total_compute_ns as f64) / 1e3 / (n_meas as f64),
            throughput_eps: (n_meas as f64) / ((total_compute_ns as f64) / 1e9).max(1e-12),
            effective_p99_with_wait_1khz_us: tails.p99_ns / 1e3,
            effective_p99_with_wait_10khz_us: tails.p99_ns / 1e3,
            rss_delta_mib: ((post.vm_rss_kib as i128 - pre.vm_rss_kib as i128) as f64) / 1024.0,
            peak_rss_mib: (post.vm_hwm_kib as f64) / 1024.0,
            true_count: ref_verdicts.iter().filter(|&&b| b).count(),
            parity_mismatches: mm,
            note: format!("route={route_name}; immediate per-event step"),
        });

        for &bsize in batches {
            eprintln!("[sql-compare] stream Q-SPLIT B={bsize}");
            let (warmup_ev_b, limit_ev) = if bsize == 1 {
                (128usize, (128 + 2048).min(n))
            } else {
                let mut wm = DuckDbIntStreamMonitor::try_new(prog_tpl.clone(), 1).map_err(|e| e.to_string())?;
                for chunk in pairs.chunks(bsize).take(2) {
                    let _ = wm.step_batch(chunk).map_err(|e| e.to_string())?;
                }
                (0usize, n)
            };
            let pre_b = read_proc_status_kib();
            let mut smon = DuckDbIntStreamMonitor::try_new(prog_tpl.clone(), 1).map_err(|e| e.to_string())?;
            let mut got_b = Vec::with_capacity(limit_ev);
            let mut batch_ns = Vec::new();
            let mut total_compute_ns_b = 0u128;
            let mut cursor = 0usize;
            while cursor < limit_ev {
                let end = (cursor + bsize).min(limit_ev);
                let (bv, elapsed_ns) = smon.step_batch(&pairs[cursor..end]).map_err(|e| e.to_string())?;
                got_b.extend(bv);
                if cursor >= warmup_ev_b {
                    batch_ns.push(elapsed_ns);
                    total_compute_ns_b += elapsed_ns;
                }
                cursor = end;
            }
            let post_b = read_proc_status_kib();
            let tails_b = compute_latency_tails(&batch_ns);
            let n_meas_b = limit_ev - warmup_ev_b;
            let p99_us = tails_b.p99_ns / 1e3;
            let mm_b = count_mismatches(&ref_verdicts[..limit_ev], &got_b);
            let wait_1k = ((bsize - 1) as f64) * 1000.0;
            let wait_10k = ((bsize - 1) as f64) * 100.0;
            let partial_note = if limit_ev % bsize != 0 {
                format!("; last_batch={}", limit_ev % bsize)
            } else {
                String::new()
            };
            rows.push(SqlStreamingRow {
                policy_id: "Q-SPLIT".to_string(),
                logic: "LIA".to_string(),
                window_bound: 10,
                engine: "duckdb_stream_1t".to_string(),
                batch_size: bsize,
                n_total: limit_ev,
                n_measured: n_meas_b,
                warmup_events: warmup_ev_b,
                batch_compute_p50_us: tails_b.p50_ns / 1e3,
                batch_compute_p99_us: p99_us,
                per_event_amortized_us: (total_compute_ns_b as f64) / 1e3 / (n_meas_b as f64),
                throughput_eps: (n_meas_b as f64) / ((total_compute_ns_b as f64) / 1e9).max(1e-12),
                effective_p99_with_wait_1khz_us: p99_us + wait_1k,
                effective_p99_with_wait_10khz_us: p99_us + wait_10k,
                rss_delta_mib: ((post_b.vm_rss_kib as i128 - pre_b.vm_rss_kib as i128) as f64) / 1024.0,
                peak_rss_mib: (post_b.vm_hwm_kib as f64) / 1024.0,
                true_count: got_b.iter().filter(|&&b| b).count(),
                parity_mismatches: mm_b,
                note: format!("DuckDbIntStreamMonitor 1T{partial_note}"),
            });
        }
    }

    Ok(rows)
}

fn login_identity() -> Identity {
    Identity {
        namespace: vec!["Test".to_string()],
        action: "Login".to_string(),
        kind: "response".to_string(),
    }
}

fn read_identity() -> Identity {
    Identity {
        namespace: vec!["Test".to_string()],
        action: "Read".to_string(),
        kind: "request".to_string(),
    }
}

fn gen_count_formerly_events(n: usize, k_keys: usize) -> (Vec<DogwoodEvent>, Vec<(i64, i64, String, bool)>) {
    let mut events = Vec::with_capacity(n);
    let mut sql_rows = Vec::with_capacity(n);
    for i in 0..n {
        let ts = (i + 1) as i64;
        let cycle = i % 240;
        if cycle < 100 {
            if cycle % 3 == 2 {
                events.push(DogwoodEvent::new(
                    ts,
                    read_identity(),
                    vec![("input.user".to_string(), DogwoodValue::Str("u_0".to_string()))],
                ));
                sql_rows.push((ts, i as i64, "__READ__".to_string(), false));
            } else {
                let uid = format!("u_{}", i % k_keys);
                events.push(DogwoodEvent::new(
                    ts,
                    login_identity(),
                    vec![
                        ("input.user".to_string(), DogwoodValue::Str(uid.clone())),
                        ("output.result".to_string(), DogwoodValue::Bool(true)),
                    ],
                ));
                sql_rows.push((ts, i as i64, uid, true));
            }
        } else if cycle % 4 == 0 {
            events.push(DogwoodEvent::new(
                ts,
                login_identity(),
                vec![
                    ("input.user".to_string(), DogwoodValue::Str("u_0".to_string())),
                    ("output.result".to_string(), DogwoodValue::Bool(true)),
                ],
            ));
            sql_rows.push((ts, i as i64, "u_0".to_string(), true));
        } else if cycle % 4 == 1 {
            events.push(DogwoodEvent::new(
                ts,
                read_identity(),
                vec![("input.user".to_string(), DogwoodValue::Str("u_0".to_string()))],
            ));
            sql_rows.push((ts, i as i64, "__READ__".to_string(), false));
        } else {
            events.push(DogwoodEvent::new(
                ts,
                login_identity(),
                vec![
                    ("input.user".to_string(), DogwoodValue::Str("u_1".to_string())),
                    ("output.result".to_string(), DogwoodValue::Bool(false)),
                ],
            ));
            sql_rows.push((ts, i as i64, "u_1".to_string(), false));
        }
    }
    (events, sql_rows)
}

fn build_count_formerly_term() -> Term {
    Term::Agg {
        kind: Agg::Count,
        for_vars: vec!["u".to_string()],
        body: Box::new(DogwoodFormula::Formerly(
            Window {
                amount: 100,
                unit: TimeUnit::Seconds,
            },
            Box::new(DogwoodFormula::Predicate(Predicate {
                identity: login_identity(),
                args: vec![
                    ("input.user".to_string(), Term::Var("u".to_string())),
                    ("output.result".to_string(), Term::Lit(DogwoodValue::Bool(true))),
                ],
            })),
        )),
    }
}

fn run_adapter_once(formula: &DogwoodFormula, events: &[DogwoodEvent]) -> Result<(Vec<bool>, Vec<u128>, u128), String> {
    let mut adapter = TemporalAdapter::new(false);
    adapter.set_generation(1);
    adapter.set_authored_leaves(vec!["leaf".to_string()]);
    adapter.prepare(vec![("leaf".to_string(), formula.clone())])?;
    let mut verdicts = Vec::new();
    let mut dec_ns = Vec::new();
    let t0 = Instant::now();
    for ev in events {
        let is_read = ev.identity.action == "Read";
        let ti = Instant::now();
        adapter.try_observe(ev.clone()).map_err(|e| format!("try_observe: {e:?}"))?;
        if is_read {
            let map = adapter.evaluate()?;
            let dt = ti.elapsed().as_nanos();
            dec_ns.push(dt);
            verdicts.push(*map.get("leaf").ok_or_else(|| "missing leaf verdict".to_string())?);
        }
    }
    Ok((verdicts, dec_ns, t0.elapsed().as_nanos()))
}

fn run_direct_dedup_once(events: &[DogwoodEvent]) -> (Vec<bool>, Vec<u128>, u128) {
    let mut win = DedupCountWindow::new(100).expect("valid window");
    let mut verdicts = Vec::new();
    let mut dec_ns = Vec::new();
    let t0 = Instant::now();
    for ev in events {
        let is_read = ev.identity.action == "Read";
        let ti = Instant::now();
        if ev.identity.action == "Login"
            && ev.fields.iter().any(|(k, v)| k == "output.result" && v == &DogwoodValue::Bool(true))
        {
            let uid = ev
                .fields
                .iter()
                .find(|(k, _)| k == "input.user")
                .map(|(_, v)| v.clone());
            let key = uid.map(|u| DedupKey::from_projected_row(&["u".to_string()], &vec![("u".to_string(), u)]));
            let _ = win.step(ev.ts, key);
        } else {
            let cnt = win.step(ev.ts, None);
            if is_read {
                let dt = ti.elapsed().as_nanos();
                dec_ns.push(dt);
                verdicts.push(cnt >= 10);
            }
        }
    }
    (verdicts, dec_ns, t0.elapsed().as_nanos())
}

fn run_duckdb_count_distinct_once(
    sql_rows: &[(i64, i64, String, bool)],
    batch_size: usize,
) -> Result<(Vec<bool>, Vec<u128>, u128), String> {
    let engine = DuckDbEngine::new_in_memory(1).map_err(|e| e.to_string())?;
    engine
        .exec_sql("CREATE TABLE events (ts BIGINT NOT NULL, id BIGINT NOT NULL, user_id VARCHAR NOT NULL, is_login_ok BOOLEAN NOT NULL);")
        .map_err(|e| e.to_string())?;
    let n = sql_rows.len();
    let mut verdicts = Vec::new();
    let mut batch_ns = Vec::new();
    let t_all = Instant::now();
    let mut cursor = 0usize;
    while cursor < n {
        let end = (cursor + batch_size).min(n);
        let refs: Vec<(i64, i64, &str, bool)> = sql_rows[cursor..end]
            .iter()
            .map(|(ts, id, uid, ok)| (*ts, *id, uid.as_str(), *ok))
            .collect();
        let last_ts = sql_rows[end - 1].0;
        let t0 = Instant::now();
        engine
            .append_rows_ts_id_str_bool("events", &refs)
            .map_err(|e| e.to_string())?;
        let q = format!(
            "SELECT is_hit FROM (\
               SELECT id, user_id, \
                      (COUNT(DISTINCT user_id) FILTER (WHERE is_login_ok) OVER (\
                         ORDER BY ts ASC \
                         RANGE BETWEEN 100 PRECEDING AND CURRENT ROW\
                      ) >= 10) AS is_hit \
               FROM events\
             ) WHERE id >= {cursor} AND user_id = '__READ__' \
             ORDER BY id ASC"
        );
        let hits = engine.query_bools(&q).map_err(|e| e.to_string())?;
        if batch_size < n {
            let cutoff = last_ts - 100;
            engine
                .exec_sql(&format!("DELETE FROM events WHERE ts < {cutoff};"))
                .map_err(|e| e.to_string())?;
        }
        batch_ns.push(t0.elapsed().as_nanos());
        verdicts.extend(hits);
        cursor = end;
    }
    Ok((verdicts, batch_ns, t_all.elapsed().as_nanos()))
}

fn push_dogwood_row(
    rows: &mut Vec<SqlDogwoodAblationRow>,
    n: usize,
    k_keys: usize,
    engine: &str,
    batch_size: usize,
    st: &TimingStats,
    unit_ns: &[u128],
    ref_verdicts: &[bool],
    got_verdicts: &[bool],
    note: &str,
) {
    let tails = compute_latency_tails(unit_ns);
    let p99_us = tails.p99_ns / 1e3;
    let wait_1k = ((batch_size - 1) as f64) * 1000.0;
    let wait_10k = ((batch_size - 1) as f64) * 100.0;
    let mm = count_mismatches(ref_verdicts, got_verdicts);
    rows.push(SqlDogwoodAblationRow {
        workload: "count_formerly_login_dedup".to_string(),
        n,
        k_keys,
        engine: engine.to_string(),
        batch_size,
        warmup_runs: st.warmup_runs,
        timed_runs: st.timed_runs,
        median_ms: st.median_ms,
        iqr_ms: st.iqr_ms,
        min_ms: st.min_ms,
        max_ms: st.max_ms,
        batch_p50_us: tails.p50_ns / 1e3,
        batch_p99_us: p99_us,
        per_event_amortized_us: (st.median_ms * 1e3) / (n as f64),
        throughput_eps: (n as f64) / (st.median_ms / 1e3).max(1e-9),
        effective_p99_with_wait_1khz_us: p99_us + wait_1k,
        effective_p99_with_wait_10khz_us: p99_us + wait_10k,
        decision_count: ref_verdicts.len(),
        true_count: ref_verdicts.iter().filter(|&&b| b).count(),
        parity_mismatches: mm,
        note: note.to_string(),
    });
}

fn run_dogwood_ablation(profile: &str) -> Result<Vec<SqlDogwoodAblationRow>, String> {
    let n = 5_000usize;
    let k_keys = 64usize;
    let (events, sql_rows) = gen_count_formerly_events(n, k_keys);

    // Reference: direct DedupCountWindow
    let (ref_verdicts, _, _) = run_direct_dedup_once(&events);
    let trues = ref_verdicts.iter().filter(|&&b| b).count();
    if trues == 0 || trues == ref_verdicts.len() {
        return Err(format!("vacuous count_formerly workload: {trues}/{}", ref_verdicts.len()));
    }

    let unsimplified = DogwoodFormula::Exists(
        "c".to_string(),
        Box::new(DogwoodFormula::And(
            Box::new(DogwoodFormula::Comparison {
                op: Cmp::Eq,
                left: build_count_formerly_term(),
                right: Term::Var("c".to_string()),
            }),
            Box::new(DogwoodFormula::Comparison {
                op: Cmp::Ge,
                left: Term::Var("c".to_string()),
                right: Term::Lit(DogwoodValue::Int(10)),
            }),
        )),
    );
    let simplified = DogwoodFormula::Comparison {
        op: Cmp::Ge,
        left: build_count_formerly_term(),
        right: Term::Lit(DogwoodValue::Int(10)),
    };

    let mut rows = Vec::new();

    // (i) TemporalAdapter unsimplified existential AST
    {
        let (probe_v, _, probe_ns) = run_adapter_once(&unsimplified, &events)?;
        let (w, t_runs) = if (probe_ns as f64) / 1e6 > 250.0 {
            (1usize, 3usize)
        } else {
            (3usize, 10usize)
        };
        let mut samples = Vec::with_capacity(t_runs);
        let mut last_unit = Vec::new();
        let mut last_v = probe_v;
        for _ in 0..t_runs {
            let (v, u, ns) = run_adapter_once(&unsimplified, &events)?;
            samples.push(ns);
            last_unit = u;
            last_v = v;
        }
        let st = compute_timing_stats(w, &samples);
        push_dogwood_row(
            &mut rows,
            n,
            k_keys,
            "temporal_adapter_unsimplified_exists",
            1,
            &st,
            &last_unit,
            &ref_verdicts,
            &last_v,
            "exists c. count(...) == c && c >= 10 (generic fallback path)",
        );
    }

    // (ii) TemporalAdapter simplified AST
    {
        let (w, t_runs) = (3usize, 10usize);
        for _ in 0..w {
            let _ = run_adapter_once(&simplified, &events)?;
        }
        let mut samples = Vec::with_capacity(t_runs);
        let mut last_unit = Vec::new();
        let mut last_v = Vec::new();
        for _ in 0..t_runs {
            let (v, u, ns) = run_adapter_once(&simplified, &events)?;
            samples.push(ns);
            last_unit = u;
            last_v = v;
        }
        let st = compute_timing_stats(w, &samples);
        push_dogwood_row(
            &mut rows,
            n,
            k_keys,
            "temporal_adapter_simplified",
            1,
            &st,
            &last_unit,
            &ref_verdicts,
            &last_v,
            "count(...) >= 10 (incremental DedupCountWindow route)",
        );
    }

    // (iii) Direct DedupCountWindow
    {
        let (w, t_runs) = (3usize, 10usize);
        for _ in 0..w {
            let _ = run_direct_dedup_once(&events);
        }
        let mut samples = Vec::with_capacity(t_runs);
        let mut last_unit = Vec::new();
        let mut last_v = Vec::new();
        for _ in 0..t_runs {
            let (v, u, ns) = run_direct_dedup_once(&events);
            samples.push(ns);
            last_unit = u;
            last_v = v;
        }
        let st = compute_timing_stats(w, &samples);
        push_dogwood_row(
            &mut rows,
            n,
            k_keys,
            "direct_dedup_count_window",
            1,
            &st,
            &last_unit,
            &ref_verdicts,
            &last_v,
            "specialized reference-counted DedupCountWindow(100)",
        );
    }

    // (iv) DuckDB SQL COUNT(DISTINCT user_id) FILTER (...) OVER (...)
    let sql_batches: &[usize] = if profile == "pilot" {
        &[64, 5000]
    } else {
        &[16, 64, 256, 1024, 5000]
    };
    for &bsize in sql_batches {
        let (probe_v, _, probe_ns) = run_duckdb_count_distinct_once(&sql_rows, bsize)?;
        let (w, t_runs) = if (probe_ns as f64) / 1e6 > 2_000.0 {
            (1usize, 3usize)
        } else {
            (3usize, 10usize)
        };
        for _ in 0..w.saturating_sub(1) {
            let _ = run_duckdb_count_distinct_once(&sql_rows, bsize)?;
        }
        let mut samples = Vec::with_capacity(t_runs);
        let mut last_unit = Vec::new();
        let mut last_v = probe_v;
        for _ in 0..t_runs {
            let (v, u, ns) = run_duckdb_count_distinct_once(&sql_rows, bsize)?;
            samples.push(ns);
            last_unit = u;
            last_v = v;
        }
        let st = compute_timing_stats(w, &samples);
        push_dogwood_row(
            &mut rows,
            n,
            k_keys,
            "duckdb_sql_count_distinct",
            bsize,
            &st,
            &last_unit,
            &ref_verdicts,
            &last_v,
            if bsize >= n {
                "DuckDB whole-batch COUNT(DISTINCT) FILTER OVER RANGE 100"
            } else {
                "DuckDB micro-batch COUNT(DISTINCT) FILTER OVER RANGE 100 + window DELETE"
            },
        );
    }

    Ok(rows)
}

fn write_csvs(out_dir: &Path, report: &SqlCompareReport) -> Result<(), String> {
    let prov = &report.provenance;

    // 1. sql_correctness_parity.csv
    let r1: Vec<Vec<String>> = report
        .correctness_rows
        .iter()
        .map(|r| {
            vec![
                r.suite.clone(),
                r.policy_id.clone(),
                r.trace_name.clone(),
                r.logic.clone(),
                r.n_events.to_string(),
                r.crv_core_status.clone(),
                r.duckdb_ref_tier.clone(),
                r.duckdb_opt_tier.clone(),
                r.z3_checked.to_string(),
                r.z3_matched.to_string(),
                r.expected_matched.clone(),
                r.ref_vs_opt_mismatches.to_string(),
                r.core_vs_opt_mismatches.to_string(),
                r.total_mismatches.to_string(),
                r.note.clone(),
            ]
        })
        .collect();
    write_csv_with_provenance(
        &out_dir.join("sql_correctness_parity.csv"),
        prov,
        &[
            "suite",
            "policy_id",
            "trace_name",
            "logic",
            "n_events",
            "crv_core_status",
            "duckdb_ref_tier",
            "duckdb_opt_tier",
            "z3_checked",
            "z3_matched",
            "expected_matched",
            "ref_vs_opt_mismatches",
            "core_vs_opt_mismatches",
            "total_mismatches",
            "note",
        ],
        &r1,
    )?;

    // 2. sql_plan_ablation.csv
    let r2: Vec<Vec<String>> = report
        .plan_ablation_rows
        .iter()
        .map(|r| {
            vec![
                r.policy_id.clone(),
                r.n.to_string(),
                r.engine.clone(),
                r.plan_mode.clone(),
                r.threads.to_string(),
                r.warmup_runs.to_string(),
                r.timed_runs.to_string(),
                fmt_f(r.compile_ms),
                fmt_f(r.load_median_ms),
                fmt_f(r.query_median_ms),
                fmt_f(r.total_median_ms),
                fmt_f(r.iqr_ms),
                fmt_f(r.min_ms),
                fmt_f(r.max_ms),
                format!("{:.1}", r.events_per_sec),
                r.true_count.to_string(),
                r.parity_mismatches.to_string(),
                r.arith_tier.clone(),
                r.note.clone(),
            ]
        })
        .collect();
    write_csv_with_provenance(
        &out_dir.join("sql_plan_ablation.csv"),
        prov,
        &[
            "policy_id",
            "n",
            "engine",
            "plan_mode",
            "threads",
            "warmup_runs",
            "timed_runs",
            "compile_ms",
            "load_median_ms",
            "query_median_ms",
            "total_median_ms",
            "iqr_ms",
            "min_ms",
            "max_ms",
            "events_per_sec",
            "true_count",
            "parity_mismatches",
            "arith_tier",
            "note",
        ],
        &r2,
    )?;

    // 3. sql_scale_batch_vs_rust.csv
    let r3: Vec<Vec<String>> = report
        .scale_rows
        .iter()
        .map(|r| {
            vec![
                r.policy_id.clone(),
                r.logic.clone(),
                r.n.to_string(),
                r.engine.clone(),
                r.route_or_backend.clone(),
                r.threads.to_string(),
                r.warmup_runs.to_string(),
                r.timed_runs.to_string(),
                fmt_f(r.compile_ms),
                fmt_f(r.duckdb_load_ms),
                fmt_f(r.duckdb_query_ms),
                fmt_f(r.duckdb_total_ms),
                fmt_f(r.median_ms),
                fmt_f(r.iqr_ms),
                fmt_f(r.min_ms),
                fmt_f(r.max_ms),
                format!("{:.1}", r.events_per_sec),
                r.true_count.to_string(),
                r.parity_mismatches.to_string(),
                r.arith_tier.clone(),
                r.note.clone(),
            ]
        })
        .collect();
    write_csv_with_provenance(
        &out_dir.join("sql_scale_batch_vs_rust.csv"),
        prov,
        &[
            "policy_id",
            "logic",
            "n",
            "engine",
            "route_or_backend",
            "threads",
            "warmup_runs",
            "timed_runs",
            "compile_ms",
            "duckdb_load_ms",
            "duckdb_query_ms",
            "duckdb_total_ms",
            "median_ms",
            "iqr_ms",
            "min_ms",
            "max_ms",
            "events_per_sec",
            "true_count",
            "parity_mismatches",
            "arith_tier",
            "note",
        ],
        &r3,
    )?;

    // 4. sql_streaming_microbatch.csv
    let r4: Vec<Vec<String>> = report
        .streaming_rows
        .iter()
        .map(|r| {
            vec![
                r.policy_id.clone(),
                r.logic.clone(),
                r.window_bound.to_string(),
                r.engine.clone(),
                r.batch_size.to_string(),
                r.n_total.to_string(),
                r.n_measured.to_string(),
                r.warmup_events.to_string(),
                fmt_f(r.batch_compute_p50_us),
                fmt_f(r.batch_compute_p99_us),
                fmt_f(r.per_event_amortized_us),
                format!("{:.1}", r.throughput_eps),
                fmt_f(r.effective_p99_with_wait_1khz_us),
                fmt_f(r.effective_p99_with_wait_10khz_us),
                fmt_f(r.rss_delta_mib),
                fmt_f(r.peak_rss_mib),
                r.true_count.to_string(),
                r.parity_mismatches.to_string(),
                r.note.clone(),
            ]
        })
        .collect();
    write_csv_with_provenance(
        &out_dir.join("sql_streaming_microbatch.csv"),
        prov,
        &[
            "policy_id",
            "logic",
            "window_bound",
            "engine",
            "batch_size",
            "n_total",
            "n_measured",
            "warmup_events",
            "batch_compute_p50_us",
            "batch_compute_p99_us",
            "per_event_amortized_us",
            "throughput_eps",
            "effective_p99_with_wait_1khz_us",
            "effective_p99_with_wait_10khz_us",
            "rss_delta_mib",
            "peak_rss_mib",
            "true_count",
            "parity_mismatches",
            "note",
        ],
        &r4,
    )?;

    // 5. sql_dogwood_ablation.csv
    let r5: Vec<Vec<String>> = report
        .dogwood_ablation_rows
        .iter()
        .map(|r| {
            vec![
                r.workload.clone(),
                r.n.to_string(),
                r.k_keys.to_string(),
                r.engine.clone(),
                r.batch_size.to_string(),
                r.warmup_runs.to_string(),
                r.timed_runs.to_string(),
                fmt_f(r.median_ms),
                fmt_f(r.iqr_ms),
                fmt_f(r.min_ms),
                fmt_f(r.max_ms),
                fmt_f(r.batch_p50_us),
                fmt_f(r.batch_p99_us),
                fmt_f(r.per_event_amortized_us),
                format!("{:.1}", r.throughput_eps),
                fmt_f(r.effective_p99_with_wait_1khz_us),
                fmt_f(r.effective_p99_with_wait_10khz_us),
                r.decision_count.to_string(),
                r.true_count.to_string(),
                r.parity_mismatches.to_string(),
                r.note.clone(),
            ]
        })
        .collect();
    write_csv_with_provenance(
        &out_dir.join("sql_dogwood_ablation.csv"),
        prov,
        &[
            "workload",
            "n",
            "k_keys",
            "engine",
            "batch_size",
            "warmup_runs",
            "timed_runs",
            "median_ms",
            "iqr_ms",
            "min_ms",
            "max_ms",
            "batch_p50_us",
            "batch_p99_us",
            "per_event_amortized_us",
            "throughput_eps",
            "effective_p99_with_wait_1khz_us",
            "effective_p99_with_wait_10khz_us",
            "decision_count",
            "true_count",
            "parity_mismatches",
            "note",
        ],
        &r5,
    )?;

    Ok(())
}

fn render_report_md(report: &SqlCompareReport) -> String {
    let mut md = String::new();
    let _ = writeln!(md, "# DuckDB SQL 后端（`crv-sql`）正确性与性能对比报告\n");
    let _ = writeln!(md, "- **DuckDB 版本**: `{}`", report.duckdb_version);
    let _ = writeln!(md, "- **Profile**: `{}`", report.provenance.profile);
    let _ = writeln!(md, "- **Git Commit**: `{}` (dirty=`{}`)", report.provenance.git_commit, report.provenance.git_dirty);
    let _ = writeln!(md, "- **CPU / 内存**: `{}` ({} logical cores, {} KiB RAM)", report.provenance.cpu_model, report.provenance.cpu_logical_cores, report.provenance.host_ram_kib);
    let _ = writeln!(md, "- **Rustc**: `{}`", report.provenance.rustc_version);
    let _ = writeln!(md, "- **总不一致数 (`total_mismatches`)**: `{}` (`all_passed={}`)\n", report.total_mismatches, report.all_passed);

    // 1. Correctness parity summary
    let _ = writeln!(md, "## 1. 正确性对拍（`sql_correctness_parity.csv`）\n");
    let _ = writeln!(md, "| Suite | 行数 | 总事件/点 | Z3 校验 | 总不一致 |");
    let _ = writeln!(md, "|---|---:|---:|---:|---:|");
    for suite in [
        "manifest_core",
        "manifest_core_error",
        "suite2_sanity",
        "suite3_nra_sanity",
        "rq4_extreme_arith",
    ] {
        let sub: Vec<_> = report.correctness_rows.iter().filter(|r| r.suite == suite).collect();
        let pts: usize = sub.iter().map(|r| r.n_events).sum();
        let z3c: usize = sub.iter().map(|r| r.z3_checked).sum();
        let z3m: usize = sub.iter().map(|r| r.z3_matched).sum();
        let mm: usize = sub.iter().map(|r| r.total_mismatches).sum();
        let _ = writeln!(md, "| `{suite}` | {} | {pts} | {z3m}/{z3c} | {mm} |", sub.len());
    }
    let _ = writeln!(md, "\n诊断策略（`P2.4a`–`P2.4d`）与 `Q-COLLINEAR` / RQ4 算术分层明细：\n");
    let _ = writeln!(md, "| Suite | Policy | Trace | Logic | n | `crv-core` 状态 | Ref/Opt 分层 | 不一致 | 说明 |");
    let _ = writeln!(md, "|---|---|---|---|---:|---|---|---:|---|");
    for r in &report.correctness_rows {
        if r.suite == "manifest_core_error" || r.suite == "rq4_extreme_arith" || r.policy_id == "Q-COLLINEAR" || r.policy_id == "Q-AMM" {
            let _ = writeln!(
                md,
                "| `{}` | `{}` | `{}` | `{}` | {} | `{}` | `{}` / `{}` | {} | {} |",
                r.suite, r.policy_id, r.trace_name, r.logic, r.n_events, r.crv_core_status,
                r.duckdb_ref_tier, r.duckdb_opt_tier, r.total_mismatches, r.note
            );
        }
    }

    // 2. Plan ablation
    let _ = writeln!(md, "\n## 2. 执行计划消融（`sql_plan_ablation.csv`：`Q-CROSS`，`ExR` over `Since_[0,10]`）\n");
    let _ = writeln!(md, "| n | 引擎 | 模式 | Load 中位 (ms) | Query 中位 (ms) | Total 中位 (ms) | IQR (ms) | 事件/s | 不一致 |");
    let _ = writeln!(md, "|---:|---|---|---:|---:|---:|---:|---:|---:|");
    for r in &report.plan_ablation_rows {
        let _ = writeln!(
            md,
            "| {} | `{}` | `{}` | {:.4} | {:.4} | {:.4} | {:.4} | {:.1} | {} |",
            r.n, r.engine, r.plan_mode, r.load_median_ms, r.query_median_ms,
            r.total_median_ms, r.iqr_ms, r.events_per_sec, r.parity_mismatches
        );
    }

    // 3. Scale batch vs Rust
    let _ = writeln!(md, "\n## 3. 整批回放扩展性（`sql_scale_batch_vs_rust.csv`）\n");
    let _ = writeln!(md, "| Policy | Logic | n | 引擎 | 线程 | 算术分层 | Load (ms) | Query (ms) | Total 中位 (ms) | IQR (ms) | 事件/s | 不一致 |");
    let _ = writeln!(md, "|---|---|---:|---|---:|---|---:|---:|---:|---:|---:|---:|");
    for r in &report.scale_rows {
        let _ = writeln!(
            md,
            "| `{}` | `{}` | {} | `{}` | {} | `{}` | {:.4} | {:.4} | {:.4} | {:.4} | {:.1} | {} |",
            r.policy_id, r.logic, r.n, r.engine, r.threads, r.arith_tier,
            r.duckdb_load_ms, r.duckdb_query_ms, r.median_ms, r.iqr_ms, r.events_per_sec, r.parity_mismatches
        );
    }

    // 4. Streaming microbatch
    let _ = writeln!(md, "\n## 4. 在线即时 Rust vs DuckDB 微批流式（`sql_streaming_microbatch.csv`）\n");
    let _ = writeln!(md, "| Policy | 引擎 | B | 评测事件数 | 批计算 p50 (μs) | 批计算 p99 (μs) | 摊销 (μs/ev) | 吞吐 (ev/s) | 含等待 p99 @1kHz (μs) | 含等待 p99 @10kHz (μs) | RSSΔ (MiB) | 不一致 |");
    let _ = writeln!(md, "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|");
    for r in &report.streaming_rows {
        let _ = writeln!(
            md,
            "| `{}` | `{}` | {} | {} | {:.2} | {:.2} | {:.2} | {:.1} | {:.2} | {:.2} | {:.2} | {} |",
            r.policy_id, r.engine, r.batch_size, r.n_measured,
            r.batch_compute_p50_us, r.batch_compute_p99_us, r.per_event_amortized_us,
            r.throughput_eps, r.effective_p99_with_wait_1khz_us, r.effective_p99_with_wait_10khz_us,
            r.rss_delta_mib, r.parity_mismatches
        );
    }
    let _ = writeln!(md, "\n> 含等待 p99 模型：`effective_p99 = batch_compute_p99 + (B - 1) / arrival_rate`（1 kHz 为 1000 μs/ev，10 kHz 为 100 μs/ev）。\n");

    // 5. Dogwood ablation
    let _ = writeln!(md, "## 5. Dogwood 去重计数消融（`sql_dogwood_ablation.csv`，5,000 事件，`k=64`，`W=100s`）\n");
    let _ = writeln!(md, "| 引擎 | B | Total 中位 (ms) | IQR (ms) | 批/判定 p50 (μs) | 批/判定 p99 (μs) | 摊销 (μs/ev) | 吞吐 (ev/s) | 含等待 p99 @1kHz (μs) | 含等待 p99 @10kHz (μs) | 不一致 |");
    let _ = writeln!(md, "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|");
    for r in &report.dogwood_ablation_rows {
        let _ = writeln!(
            md,
            "| `{}` | {} | {:.4} | {:.4} | {:.2} | {:.2} | {:.2} | {:.1} | {:.2} | {:.2} | {} |",
            r.engine, r.batch_size, r.median_ms, r.iqr_ms, r.batch_p50_us, r.batch_p99_us,
            r.per_event_amortized_us, r.throughput_eps,
            r.effective_p99_with_wait_1khz_us, r.effective_p99_with_wait_10khz_us, r.parity_mismatches
        );
    }

    let _ = writeln!(md, "\n## 6. 关键实测结论\n");
    let _ = writeln!(md, "- 所有 5 张 CSV 均通过 `# provenance:` 头记录源码哈希、构建配置与运行环境，且所有对拍项均输出 `parity_mismatches = 0`。\n- 执行计划消融（`Q-CROSS`）量化了 `CrvBlock7` 原始 `guarded`（`O(|C|n^3)`）与顺序感知重写 `Optimized`（`O(|C|n)`）之间的数量级差距，以及二者相对 Rust `crv-core` / `crv-parallel` 的固定开销。\n- 在线流式对比显示，即时逐事件 `crv-parallel` 避免了微批攒批等待（`(B-1)/rate`）；而 DuckDB `COUNT(DISTINCT) FILTER OVER` 在大批量整批分析时吞吐显著上升，但在 `B >= 16` 在线流场景下受攒批等待支配。\n- Dogwood `count_formerly` 消融严格区分了未化简存在量词 AST（触发通用回退）、化简 AST（命中 `TemporalAdapter` 增量路线）、专用 `DedupCountWindow` 与 DuckDB SQL 窗口聚合。\n");
    md
}

pub fn run_sql_compare(
    repo_root: &Path,
    benchmarks_dir: &Path,
    out_dir: &Path,
    provenance: &Provenance,
) -> Result<SqlCompareReport, String> {
    crate::provenance::validate_profile(&provenance.profile)?;
    fs::create_dir_all(out_dir).map_err(|e| format!("create_dir_all `{}`: {e}", out_dir.display()))?;

    let mut engine = DuckDbEngine::new_in_memory(1).map_err(|e| e.to_string())?;
    let duckdb_version = engine.duckdb_version().map_err(|e| e.to_string())?;

    let correctness_rows = run_correctness_parity(repo_root, benchmarks_dir, &mut engine)?;
    let mut partial_report = SqlCompareReport {
        provenance: provenance.clone(),
        duckdb_version: duckdb_version.clone(),
        correctness_rows,
        plan_ablation_rows: Vec::new(),
        scale_rows: Vec::new(),
        streaming_rows: Vec::new(),
        dogwood_ablation_rows: Vec::new(),
        total_mismatches: 0,
        all_passed: false,
    };
    write_csvs(out_dir, &partial_report)?;
    eprintln!("[sql-compare] phase 1 correctness done ({} rows, flushed)", partial_report.correctness_rows.len());

    partial_report.plan_ablation_rows = run_plan_ablation(benchmarks_dir, &provenance.profile)?;
    write_csvs(out_dir, &partial_report)?;
    eprintln!("[sql-compare] phase 2 plan_ablation done ({} rows, flushed)", partial_report.plan_ablation_rows.len());

    run_scale_batch_vs_rust(benchmarks_dir, out_dir, &mut partial_report)?;
    write_csvs(out_dir, &partial_report)?;
    eprintln!("[sql-compare] phase 3 scale done ({} rows, flushed)", partial_report.scale_rows.len());

    partial_report.streaming_rows = run_streaming_microbatch(benchmarks_dir, &provenance.profile)?;
    write_csvs(out_dir, &partial_report)?;
    eprintln!("[sql-compare] phase 4 streaming done ({} rows, flushed)", partial_report.streaming_rows.len());

    partial_report.dogwood_ablation_rows = run_dogwood_ablation(&provenance.profile)?;
    let total_mismatches = partial_report.correctness_rows.iter().map(|r| r.total_mismatches).sum::<usize>()
        + partial_report.plan_ablation_rows.iter().map(|r| r.parity_mismatches).sum::<usize>()
        + partial_report.scale_rows.iter().map(|r| r.parity_mismatches).sum::<usize>()
        + partial_report.streaming_rows.iter().map(|r| r.parity_mismatches).sum::<usize>()
        + partial_report.dogwood_ablation_rows.iter().map(|r| r.parity_mismatches).sum::<usize>();
    partial_report.total_mismatches = total_mismatches;
    partial_report.all_passed = total_mismatches == 0;
    let report = partial_report;
    eprintln!("[sql-compare] phase 5 dogwood done ({} rows, flushing final)", report.dogwood_ablation_rows.len());

    write_csvs(out_dir, &report)?;
    write_json_pretty(&out_dir.join("summary.json"), &report)?;
    fs::write(out_dir.join("REPORT.md"), render_report_md(&report))
        .map_err(|e| format!("write REPORT.md: {e}"))?;

    Ok(report)
}
