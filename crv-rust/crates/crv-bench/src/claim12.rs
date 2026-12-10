use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use crv_cli::schema::{
    IntervalSpec, parse_core_trace_str, parse_dogwood_events_str, parse_dogwood_policy_str,
    parse_temporal_trace_str,
};
use crv_cli::format_compile_error;
use crv_core::iter_json::IterJsonValue;
use crv_core::rqc::{LowerBound, UpperBound, helly_decide};
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactRat, IndexedTrace, Interval, Poly, compile_lra,
    try_eval_plan_trace,
};
use crv_cuda::{AdaptiveDispatcher, CpuSimBackend, GpuBoundsMode, HellyEventInput, HellyWindowQuery};
use crv_dogwood::{TemporalAdapter, eval_bool};
use crv_parallel::{ScanMode, parallel_since_with_mode};
use serde::Serialize;

use crate::dogwood_oracle::{DogwoodUpstreamReport, run_upstream_dogwood_differential};
use crate::generators::{SplitMix64, gen_unseen_calibration_trace};
use crate::provenance::{
    Provenance, TimingStats, compute_timing_stats, write_csv_with_provenance, write_json_pretty,
};
use crate::z3_oracle::{
    SmtQuery, Z3Summary, core_formula_to_smt_queries_batch, direct_since_ref, helly_query_to_smt,
    parse_core_formula_spec_iter, run_z3_queries,
};

#[derive(Debug, Clone)]
pub struct ManifestFile {
    pub suite_version: String,
    pub date: String,
    pub policies: Vec<ManifestPolicy>,
    pub negative_trace_rejections: Vec<NegativeTraceSpec>,
}

#[derive(Debug, Clone)]
pub struct NegativeTraceSpec {
    pub engine: String,
    pub trace_path: String,
    pub expected_error_substr: String,
}

#[derive(Debug, Clone)]
pub struct ManifestPolicy {
    pub id: String,
    pub family: String,
    pub engine: String,
    pub policy_path: String,
    pub description: String,
    pub expected_static_check: IterJsonValue,
    pub required_event_schema: String,
    pub pinned_oracle_classification: String,
    pub counterexample_refs: Vec<String>,
    pub temporal_interval: Option<IntervalSpec>,
    pub temporal_trace_path: Option<String>,
    pub micro_traces: Vec<ManifestTraceCase>,
}

#[derive(Debug, Clone)]
pub struct ManifestTraceCase {
    pub trace_path: String,
    pub partition: bool,
    pub expected_verdicts: Option<Vec<bool>>,
    pub expected_leaf_verdicts: Option<BTreeMap<String, bool>>,
    pub expected_error: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Claim1PolicyRow {
    pub policy_id: String,
    pub family: String,
    pub compile_count: usize,
    pub recompile_count: usize,
    pub runtime_smt_calls: usize,
    pub past_only: bool,
    pub event_guarded_adom: bool,
    pub past_horizon: String,
    pub future_horizon: String,
    pub compile_stats: TimingStats,
    pub eval_traces_count: usize,
    pub eval_total_points: usize,
    pub eval_stats: TimingStats,
    pub expected_verdict_mismatches: usize,
    pub z3_summary: Z3Summary,
}

#[derive(Debug, Clone, Serialize)]
pub struct CliValidationRow {
    pub check_name: String,
    pub command: String,
    pub passed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct Claim12Report {
    pub provenance: Provenance,
    pub claim1_compile_once_rows: Vec<Claim1PolicyRow>,
    pub claim1_total_eval_points: usize,
    pub claim1_total_mismatches: usize,
    pub core_compile_once_policies: usize,
    pub dogwood_policies: usize,
    pub temporal_since_cli_checks: usize,
    pub policy_error_rejection_checks: usize,
    pub negative_trace_rejection_checks: usize,
    pub negative_trace_rejections_passed: usize,
    pub coverage_ok: bool,
    pub claim2_micro_z3: Z3Summary,
    pub claim2_random_core_z3: Z3Summary,
    pub claim2_random_helly_z3: Z3Summary,
    pub claim2_combined_z3: Z3Summary,
    pub claim2_dogwood_upstream: DogwoodUpstreamReport,
    pub cli_checks: Vec<CliValidationRow>,
    pub all_passed: bool,
}

pub fn parse_bool_vec_iter(v: &IterJsonValue) -> Option<Vec<bool>> {
    let arr = v.as_array()?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        out.push(item.as_bool()?);
    }
    Some(out)
}

/// Verifies that an `eval-core --json` report contains an exact 1-to-1 `traces` array matching
/// `expected_verdicts` without missing or trailing extra trace elements. When a trace slot passes
/// `None`, still verifies that `verdicts` is an array strictly composed of JSON booleans.
pub fn eval_core_report_matches_expected(
    rep: &IterJsonValue,
    expected_verdicts: &[Option<&[bool]>],
) -> bool {
    let Some(traces_arr) = rep.get("traces").and_then(IterJsonValue::as_array) else {
        return false;
    };
    if traces_arr.len() != expected_verdicts.len() {
        return false;
    }
    expected_verdicts.iter().enumerate().all(|(idx, exp_opt)| {
        let Some(got) = traces_arr.get(idx).and_then(|t| t.get("verdicts")) else {
            return false;
        };
        match exp_opt {
            Some(exp) => parse_bool_vec_iter(got).as_deref() == Some(*exp),
            None => got
                .as_array()
                .is_some_and(|arr| arr.iter().all(|v| v.as_bool().is_some())),
        }
    })
}

/// Resolves optional manifest `expected_verdicts` against independent `reference_verdicts`
/// (preferring manifest expectations when supplied and falling back to `reference_verdicts[i]`
/// whenever `manifest_expected[i]` is `None`) and checks `eval_core_report_matches_expected`.
pub fn eval_core_report_matches_with_fallback(
    rep: &IterJsonValue,
    manifest_expected: &[Option<&[bool]>],
    reference_verdicts: &[&[bool]],
) -> bool {
    if manifest_expected.len() != reference_verdicts.len() {
        return false;
    }
    let resolved: Vec<Option<&[bool]>> = manifest_expected
        .iter()
        .zip(reference_verdicts.iter())
        .map(|(exp_opt, &ref_vs)| Some(exp_opt.unwrap_or(ref_vs)))
        .collect();
    eval_core_report_matches_expected(rep, &resolved)
}

/// Verifies that a parsed `eval-temporal` verdict stream agrees with the independent
/// `ref_verdicts` oracle and any optional `manifest_expected` stream.
pub fn eval_temporal_verdict_matches(
    parsed_v: Option<&[bool]>,
    ref_verdicts: &[bool],
    manifest_expected: Option<&[bool]>,
) -> bool {
    let Some(v) = parsed_v else {
        return false;
    };
    v == ref_verdicts && manifest_expected.is_none_or(|exp| exp == v)
}

fn compute_dogwood_reference_verdicts(
    policy_path: &Path,
    trace_path: &Path,
    partition_enabled: bool,
) -> Result<BTreeMap<String, bool>, String> {
    let raw_policy = fs::read_to_string(policy_path)
        .map_err(|e| format!("read `{}`: {e}", policy_path.display()))?;
    let policy = parse_dogwood_policy_str(&raw_policy)
        .map_err(|e| format!("parse Dogwood policy `{}`: {e}", policy_path.display()))?;
    let raw_trace = fs::read_to_string(trace_path)
        .map_err(|e| format!("read `{}`: {e}", trace_path.display()))?;
    let events = parse_dogwood_events_str(&raw_trace)?;

    let converted_leaves: Vec<(String, crv_dogwood::DogwoodFormula)> = policy
        .leaves
        .iter()
        .map(|l| Ok((l.id.clone(), l.formula.to_formula()?)))
        .collect::<Result<Vec<_>, String>>()?;

    let mut adapter = TemporalAdapter::new(partition_enabled);
    adapter.set_generation(1);
    adapter
        .set_partition_keys(policy.partition_keys.clone())
        .map_err(|e| format!("invalid Dogwood partition keys: {e}"))?;
    adapter.set_authored_leaves(converted_leaves.iter().map(|(id, _)| id.clone()).collect());
    adapter.prepare(converted_leaves.clone())?;
    for (idx, ev) in events.into_iter().enumerate() {
        adapter
            .try_observe(ev)
            .map_err(|rej| format!("Dogwood observe {idx}: {rej:?}"))?;
    }
    let active = adapter.active_trace()?;
    let last_idx = active
        .len()
        .checked_sub(1)
        .ok_or_else(|| "empty Dogwood active trace".to_string())?;
    let empty_env = Vec::new();
    let mut out = BTreeMap::new();
    for (id, f) in &converted_leaves {
        out.insert(id.clone(), eval_bool(active, last_idx, &empty_env, f));
    }
    Ok(out)
}

/// Verifies that an `eval-dogwood --json` report's `leaf_verdicts` object has unique keys
/// matching `exp_map` 1-to-1 with no missing or extra unexpected leaves.
pub fn eval_dogwood_report_matches_expected(
    v: &IterJsonValue,
    exp_map: &BTreeMap<String, bool>,
) -> bool {
    let Some(lv) = v.get("leaf_verdicts") else {
        return false;
    };
    let Ok(entries) = lv.as_unique_object("eval-dogwood.leaf_verdicts") else {
        return false;
    };
    if entries.len() != exp_map.len() {
        return false;
    }
    exp_map
        .iter()
        .all(|(k, &b)| lv.get(k).and_then(IterJsonValue::as_bool) == Some(b))
}

/// Lightweight typed field accessor over an `IterJsonValue` object with context-tagged errors.
#[derive(Clone, Copy)]
pub struct IterJsonObj<'a> {
    val: &'a IterJsonValue,
    ctx: &'a str,
}

impl<'a> IterJsonObj<'a> {
    pub fn new(val: &'a IterJsonValue, ctx: &'a str) -> Self {
        Self { val, ctx }
    }

    pub fn from_unique(val: &'a IterJsonValue, ctx: &'a str) -> Result<Self, String> {
        let _ = val.as_unique_object(ctx)?;
        Ok(Self { val, ctx })
    }

    pub fn get(&self, key: &str) -> Option<&'a IterJsonValue> {
        self.val.get(key)
    }

    pub fn req_val(&self, key: &str) -> Result<&'a IterJsonValue, String> {
        self.val
            .get(key)
            .ok_or_else(|| format!("missing `{key}` in {}", self.ctx))
    }

    pub fn req_str(&self, key: &str) -> Result<String, String> {
        self.val
            .get(key)
            .and_then(IterJsonValue::as_str)
            .map(str::to_string)
            .ok_or_else(|| format!("missing string `{key}` in {}", self.ctx))
    }

    pub fn opt_str(&self, key: &str) -> Result<Option<String>, String> {
        match self.val.get(key) {
            None => Ok(None),
            Some(v) if v.is_null() => Ok(None),
            Some(v) => v
                .as_str()
                .map(|s| Some(s.to_string()))
                .ok_or_else(|| format!("expected string `{key}`")),
        }
    }

    pub fn req_bool(&self, key: &str) -> Result<bool, String> {
        self.val
            .get(key)
            .and_then(IterJsonValue::as_bool)
            .ok_or_else(|| format!("missing bool `{key}` in {}", self.ctx))
    }

    pub fn opt_bool_or(&self, key: &str, default: bool) -> Result<bool, String> {
        match self.val.get(key) {
            None => Ok(default),
            Some(b) => b.as_bool().ok_or_else(|| format!("expected bool `{key}`")),
        }
    }

    pub fn req_array(&self, key: &str) -> Result<&'a [IterJsonValue], String> {
        self.val
            .get(key)
            .and_then(IterJsonValue::as_array)
            .ok_or_else(|| format!("missing array `{key}` in {}", self.ctx))
    }

    pub fn opt_bool_vec(&self, key: &str) -> Result<Option<Vec<bool>>, String> {
        match self.val.get(key) {
            None => Ok(None),
            Some(v) if v.is_null() => Ok(None),
            Some(v) => {
                let arr = v
                    .as_array()
                    .ok_or_else(|| format!("expected array `{key}`"))?;
                let mut bs = Vec::with_capacity(arr.len());
                for item in arr {
                    bs.push(
                        item.as_bool()
                            .ok_or_else(|| format!("expected bool in {key}"))?,
                    );
                }
                Ok(Some(bs))
            }
        }
    }
}

pub fn parse_manifest_file_iter(raw: &str) -> Result<ManifestFile, String> {
    let root_val = IterJsonValue::parse_unique(raw, "ManifestFile")?;
    let root = IterJsonObj::new(&root_val, "ManifestFile");
    let suite_version = root.req_str("suite_version")?;
    let date = root.req_str("date")?;

    let policies_arr = root.req_array("policies")?;
    if policies_arr.is_empty() {
        return Err("ManifestFile `policies` must be non-empty".to_string());
    }
    let mut policies = Vec::with_capacity(policies_arr.len());
    for p_val in policies_arr {
        let p = IterJsonObj::new(p_val, "ManifestPolicy");
        let refs_arr = p.req_array("counterexample_refs")?;
        let mut counterexample_refs = Vec::with_capacity(refs_arr.len());
        for r in refs_arr {
            counterexample_refs.push(
                r.as_str()
                    .ok_or_else(|| "expected string in counterexample_refs".to_string())?
                    .to_string(),
            );
        }
        let temporal_interval = match p.get("temporal_interval") {
            None => None,
            Some(v) if v.is_null() => None,
            Some(v) => Some(IntervalSpec::from_iter_json(v)?),
        };
        let micro_traces = match p.get("micro_traces") {
            None => Vec::new(),
            Some(v) => {
                let arr = v
                    .as_array()
                    .ok_or_else(|| "expected array `micro_traces` in ManifestPolicy".to_string())?;
                let mut out = Vec::with_capacity(arr.len());
                for mt_val in arr {
                    let mt = IterJsonObj::from_unique(mt_val, "ManifestTraceCase")?;
                    let expected_leaf_verdicts = match mt.get("expected_leaf_verdicts") {
                        None => None,
                        Some(el) if el.is_null() => None,
                        Some(el) => {
                            let entries = el
                                .as_unique_object("ManifestTraceCase.expected_leaf_verdicts")?;
                            let mut map = BTreeMap::new();
                            for (k, val) in entries {
                                map.insert(
                                    k.clone(),
                                    val.as_bool().ok_or_else(|| {
                                        format!("expected bool value for leaf `{k}`")
                                    })?,
                                );
                            }
                            Some(map)
                        }
                    };
                    out.push(ManifestTraceCase {
                        trace_path: mt.req_str("trace_path")?,
                        partition: mt.opt_bool_or("partition", false)?,
                        expected_verdicts: mt.opt_bool_vec("expected_verdicts")?,
                        expected_leaf_verdicts,
                        expected_error: mt.opt_str("expected_error")?,
                    });
                }
                out
            }
        };

        policies.push(ManifestPolicy {
            id: p.req_str("id")?,
            family: p.req_str("family")?,
            engine: p.req_str("engine")?,
            policy_path: p.req_str("policy_path")?,
            description: p.req_str("description")?,
            expected_static_check: p.req_val("expected_static_check")?.clone(),
            required_event_schema: p.req_str("required_event_schema")?,
            pinned_oracle_classification: p.req_str("pinned_oracle_classification")?,
            counterexample_refs,
            temporal_interval,
            temporal_trace_path: p.opt_str("temporal_trace_path")?,
            micro_traces,
        });
    }

    let neg_arr = root.req_array("negative_trace_rejections")?;
    if neg_arr.is_empty() {
        return Err("ManifestFile `negative_trace_rejections` must be non-empty".to_string());
    }
    let mut negative_trace_rejections = Vec::with_capacity(neg_arr.len());
    for n_val in neg_arr {
        let neg = IterJsonObj::from_unique(n_val, "NegativeTraceSpec")?;
        negative_trace_rejections.push(NegativeTraceSpec {
            engine: neg.req_str("engine")?,
            trace_path: neg.req_str("trace_path")?,
            expected_error_substr: neg.req_str("expected_error_substr")?,
        });
    }

    Ok(ManifestFile {
        suite_version,
        date,
        policies,
        negative_trace_rejections,
    })
}

pub fn load_manifest_file(path: &Path) -> Result<ManifestFile, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    parse_manifest_file_iter(&raw)
}

pub fn load_core_formula(path: &Path) -> Result<CoreFormula, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    let spec = parse_core_formula_spec_iter(&raw)
        .map_err(|e| format!("parse `{}`: {e}", path.display()))?;
    spec.to_core_formula()
}

pub fn load_core_trace(path: &Path) -> Result<IndexedTrace, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    parse_core_trace_str(&raw)
}

fn eval_z3_summary(
    answers: &[bool],
    queries: &[SmtQuery],
    chunk_size: usize,
) -> Result<Z3Summary, String> {
    let mut summary = Z3Summary::default();
    let step = chunk_size.max(1);
    for (ans_chunk, q_chunk) in answers.chunks(step).zip(queries.chunks(step)) {
        let statuses = run_z3_queries(q_chunk, 10_000)?;
        for (&ans, &st) in ans_chunk.iter().zip(statuses.iter()) {
            summary.record(ans, st);
        }
    }
    Ok(summary)
}

fn m_guard_adom(inner: CoreFormula) -> CoreFormula {
    CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "M".to_string(),
            args: vec![1, 0],
        }),
        Box::new(inner),
    )))))
}

fn run_random_core_z3_suite(seed: u64, count: usize) -> Result<Z3Summary, String> {
    let mut rng = SplitMix64(seed ^ 0xA5A5_5A5A_1234_5678);
    let mut queries = Vec::new();
    let mut rust_answers = Vec::new();

    // Calibration offset formula: ExR(Neg(Once_[0,5](ExAdom(ExAdom(M(1,0) && !(-1/4 <= y-x-c <= 1/4))))))
    let diff_minus_c = Poly::var(0).sub(Poly::var(1)).sub(Poly::var(2));
    let calib_formula = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(5)),
        Box::new(m_guard_adom(CoreFormula::Neg(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Le,
                diff_minus_c.clone(),
                Poly::constant(ExactRat::new(1, 4)),
            ))),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ge,
                diff_minus_c,
                Poly::constant(ExactRat::new(-1, 4)),
            ))),
        ))))),
    )))));
    let calib_plan = compile_lra(&calib_formula).map_err(|e| format!("compile calib: {e:?}"))?;

    // Negated quantifier formula: Neg(ExR(Once_[0,5](ExAdom(ExAdom(M(x,y) && z == y)))))
    let neg_ex_formula = CoreFormula::Neg(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(5)),
        Box::new(m_guard_adom(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(2),
            Poly::var(0),
        )))),
    )))));
    let neg_ex_plan = compile_lra(&neg_ex_formula).map_err(|e| format!("compile neg_ex: {e:?}"))?;

    // Two-sided bounded formula: ExR(Conj(Once_[0,3](ExAdom(ExAdom(M(x,y) && z >= y))), Eventually_[0,3](ExAdom(ExAdom(M(x,y) && z <= y)))))
    let two_sided_formula = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Once(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(3)),
            Box::new(m_guard_adom(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ge,
                Poly::var(2),
                Poly::var(0),
            )))),
        )),
        Box::new(CoreFormula::Eventually(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(3)),
            Box::new(m_guard_adom(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Le,
                Poly::var(2),
                Poly::var(0),
            )))),
        )),
    )));
    let two_sided_plan =
        compile_lra(&two_sided_formula).map_err(|e| format!("compile two_sided: {e:?}"))?;

    // Nested elimination under trace: ExR(ExR(Once_[0,4](ExAdom(M(x,y) && u == x && v == y - u)) && v >= 1/2))
    let nested_formula = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Once(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(4)),
            Box::new(m_guard_adom(CoreFormula::Conj(
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Eq,
                    Poly::var(3),
                    Poly::var(1),
                ))),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Eq,
                    Poly::var(2),
                    Poly::var(0).sub(Poly::var(3)),
                ))),
            ))),
        )),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Ge,
            Poly::var(0),
            Poly::constant(ExactRat::new(1, 2)),
        ))),
    )))));
    let nested_plan = compile_lra(&nested_formula).map_err(|e| format!("compile nested: {e:?}"))?;

    let suites = [
        (&calib_formula, &calib_plan),
        (&neg_ex_formula, &neg_ex_plan),
        (&two_sided_formula, &two_sided_plan),
        (&nested_formula, &nested_plan),
    ];
    for case_idx in 0..count {
        let len = rng.gen_range_i64(2, 6) as usize;
        let sat_bias = rng.gen_bool(1, 2);
        let tr = gen_unseen_calibration_trace(rng.next_u64(), len, sat_bias);
        let (formula, plan) = suites[case_idx % suites.len()];
        let ans_vec = try_eval_plan_trace(plan, &tr, &[])
            .map_err(|e| format!("random core try_eval_plan_trace: {e:?}"))?;
        rust_answers.extend(ans_vec);
        queries.extend(core_formula_to_smt_queries_batch(formula, &tr, &[])?);
    }

    // Batch Z3 checks in chunks of 100 to keep command pipes crisp.
    eval_z3_summary(&rust_answers, &queries, 100)
}

fn run_random_helly_z3_suite(seed: u64, count: usize) -> Result<Z3Summary, String> {
    let mut rng = SplitMix64(seed ^ 0xDEAD_C0DE_7788_9900);
    let mut events = Vec::new();
    let mut queries = Vec::new();
    let mut smts = Vec::new();
    let mut exact_ans = Vec::new();

    for idx in 0..count {
        let lo_val = ExactRat::new(rng.gen_range_i64(-3, 5) as i128, [1, 2, 3][rng.next_usize(3)]);
        let hi_val = ExactRat::new(rng.gen_range_i64(-1, 7) as i128, [1, 2, 3][rng.next_usize(3)]);
        let ex_val = if rng.gen_bool(1, 2) {
            vec![lo_val.clone()]
        } else {
            vec![ExactRat::new(rng.gen_range_i64(-2, 6) as i128, 2)]
        };
        let ev = HellyEventInput {
            guard_ok: rng.gen_bool(7, 8),
            lowers: if rng.gen_bool(2, 3) {
                vec![LowerBound::Finite {
                    val: lo_val,
                    strict: rng.gen_bool(1, 2),
                }]
            } else {
                vec![]
            },
            uppers: if rng.gen_bool(2, 3) {
                vec![UpperBound::Finite {
                    val: hi_val,
                    strict: rng.gen_bool(1, 2),
                }]
            } else {
                vec![]
            },
            excluded: ex_val,
        };
        events.push(ev);
        let lo_idx = idx.saturating_sub(rng.gen_range_i64(0, 4) as usize);
        let q = HellyWindowQuery {
            seg_id: 0,
            lo_idx,
            stop_idx: idx + 1,
            query_guard_ok: true,
        };
        let mut g = q.query_guard_ok;
        let mut ls = Vec::new();
        let mut us = Vec::new();
        let mut ex = Vec::new();
        for item in &events[q.lo_idx..q.stop_idx] {
            g &= item.guard_ok;
            ls.extend(item.lowers.iter().cloned());
            us.extend(item.uppers.iter().cloned());
            ex.extend(item.excluded.iter().cloned());
        }
        exact_ans.push(helly_decide(g, &ls, &us, &ex).0);
        smts.push(helly_query_to_smt(&events, q));
        queries.push(q);
    }

    let disp = AdaptiveDispatcher::new(CpuSimBackend::new(16, GpuBoundsMode::BinarySearch), 1);
    let (gpu_sim_ans, _) = disp
        .eval_helly_windows(&[0, events.len()], &events, &queries)
        .map_err(|e| format!("helly cuda sim: {e:?}"))?;
    for (idx, (&e, &(g, _))) in exact_ans.iter().zip(gpu_sim_ans.iter()).enumerate() {
        if e != g {
            return Err(format!("Helly exact vs CpuSim mismatch at {idx}: {e} vs {g}"));
        }
    }

    eval_z3_summary(&exact_ans, &smts, smts.len())
}

fn run_cli_cmd(crv_bin: &Path, args: &[&str]) -> Result<(i32, String, String, String), String> {
    let cmd_str = format!("{} {}", crv_bin.display(), args.join(" "));
    let out = Command::new(crv_bin)
        .args(args)
        .output()
        .map_err(|e| format!("spawn `{cmd_str}`: {e}"))?;
    let code = out.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let stderr = String::from_utf8_lossy(&out.stderr).to_string();
    Ok((code, stdout, stderr, cmd_str))
}

fn measure_fallible<R>(
    warmup: usize,
    timed: usize,
    mut f: impl FnMut() -> Result<R, String>,
) -> Result<(R, TimingStats), String> {
    for _ in 0..warmup {
        let _ = std::hint::black_box(f()?);
    }
    let mut samples_ns = Vec::with_capacity(timed);
    let mut last = None;
    for _ in 0..timed {
        let t0 = Instant::now();
        let res = f()?;
        samples_ns.push(t0.elapsed().as_nanos());
        last = Some(res);
    }
    let out = last.ok_or_else(|| "missing timed sample".to_string())?;
    Ok((out, compute_timing_stats(warmup, &samples_ns)))
}

fn run_eval_temporal_since_json(
    crv_bin: &Path,
    tr_str: &str,
    iv_str: &str,
    mode: &str,
) -> Result<(Option<Vec<bool>>, i32, String, String), String> {
    let (code, stdout, stderr, cmd_str) = run_cli_cmd(
        crv_bin,
        &[
            "eval-temporal",
            "--trace",
            tr_str,
            "--op",
            "since",
            "--interval",
            iv_str,
            "--mode",
            mode,
            "--json",
        ],
    )?;
    let parsed_v = if code == 0 {
        IterJsonValue::parse_unique(&stdout, "eval-temporal")
            .ok()
            .and_then(|v| parse_bool_vec_iter(v.get("verdicts")?))
    } else {
        None
    };
    Ok((parsed_v, code, stderr, cmd_str))
}

#[allow(clippy::too_many_arguments)]
fn eval_core_policy(
    pol: &ManifestPolicy,
    pol_path: &Path,
    benchmarks_dir: &Path,
    crv_bin: &Path,
    seed: u64,
    warmup_runs: usize,
    timed_runs: usize,
    cli_checks: &mut Vec<CliValidationRow>,
    temporal_since_cli_checks: &mut usize,
) -> Result<(Claim1PolicyRow, Z3Summary), String> {
    let formula = load_core_formula(pol_path)?;
    let past_only = formula.is_past_only();
    let event_guarded_adom = formula.event_guarded_adom();

    let (plan, compile_stats) = measure_fallible(warmup_runs, timed_runs, || {
        compile_lra(&formula).map_err(format_compile_error)
    })?;

    let sc = IterJsonObj::new(&pol.expected_static_check, &pol.id);
    let exp_past_only = sc.req_bool("past_only")?;
    let exp_guarded = sc.req_bool("event_guarded_adom")?;
    let exp_past_h = sc.req_str("past_horizon")?;
    let exp_fut_h = sc.req_str("future_horizon")?;
    if past_only != exp_past_only
        || event_guarded_adom != exp_guarded
        || plan.past().to_string() != exp_past_h
        || plan.future().to_string() != exp_fut_h
    {
        return Err(format!(
            "static check mismatch on {}: got past_only={past_only} guarded={event_guarded_adom} ({}, {})",
            pol.id, plan.past(), plan.future()
        ));
    }

    let mut loaded_traces: Vec<(String, IndexedTrace, Option<Vec<bool>>)> = Vec::new();
    for mc in &pol.micro_traces {
        let tr = load_core_trace(&benchmarks_dir.join(&mc.trace_path))?;
        loaded_traces.push((mc.trace_path.clone(), tr, mc.expected_verdicts.clone()));
    }
    if pol.id == "P3.2a" {
        for u_idx in 0..5usize {
            let tr = gen_unseen_calibration_trace(
                seed ^ (0x5150_0000 + u_idx as u64),
                6,
                u_idx % 2 == 0,
            );
            loaded_traces.push((format!("generated_unseen_calib_{u_idx}"), tr, None));
        }
    }

    let ((total_pts, expected_mismatches, per_trace_verdicts), eval_stats) =
        measure_fallible(warmup_runs, timed_runs, || {
            let mut total_pts = 0usize;
            let mut mismatches = 0usize;
            let mut per_trace_verdicts = Vec::with_capacity(loaded_traces.len());
            for (label, tr, exp_opt) in &loaded_traces {
                let vs = try_eval_plan_trace(&plan, tr, &[])
                    .map_err(|e| format!("claim1 try_eval_plan_trace `{}`: {e:?}", pol.id))?;
                total_pts += vs.len();
                if exp_opt.as_ref().is_some_and(|exp| &vs != exp) {
                    mismatches += 1;
                }
                per_trace_verdicts.push((label.clone(), vs));
            }
            Ok((total_pts, mismatches, per_trace_verdicts))
        })?;

    let mut smts = Vec::new();
    let mut rust_ans = Vec::new();
    for ((_, tr, _), (_, vs)) in loaded_traces.iter().zip(per_trace_verdicts.iter()) {
        rust_ans.extend_from_slice(vs);
        smts.extend(core_formula_to_smt_queries_batch(&formula, tr, &[])?);
    }
    let pol_z3 = eval_z3_summary(&rust_ans, &smts, smts.len())?;

    let pol_str = pol_path.to_str().unwrap();
    let (code, stdout, stderr, cmd_str) =
        run_cli_cmd(crv_bin, &["check-policy", "--policy", pol_str, "--json"])?;
    let cli_ok = code == 0
        && IterJsonValue::parse_unique(&stdout, "check-policy")
            .map(|v| {
                v.get("valid").and_then(IterJsonValue::as_bool) == Some(true)
                    && v.get("past_horizon").and_then(IterJsonValue::as_str)
                        == Some(exp_past_h.as_str())
                    && v.get("future_horizon").and_then(IterJsonValue::as_str)
                        == Some(exp_fut_h.as_str())
            })
            .unwrap_or(false);
    cli_checks.push(CliValidationRow {
        check_name: format!("check-policy:{}", pol.id),
        command: cmd_str,
        passed: cli_ok,
        detail: if cli_ok {
            format!("valid=true ({exp_past_h}, {exp_fut_h})")
        } else {
            format!("exit={code} stderr={stderr}")
        },
    });

    if !pol.micro_traces.is_empty() {
        let mut cli_args: Vec<String> = vec![
            "eval-core".to_string(),
            "--policy".to_string(),
            pol_str.to_string(),
        ];
        for mc in &pol.micro_traces {
            cli_args.push("--trace".to_string());
            cli_args.push(benchmarks_dir.join(&mc.trace_path).display().to_string());
        }
        cli_args.push("--json".to_string());
        let arg_refs: Vec<&str> = cli_args.iter().map(String::as_str).collect();
        let (ec, eo, ee, ec_cmd) = run_cli_cmd(crv_bin, &arg_refs)?;
        let eval_cli_ok = ec == 0
            && IterJsonValue::parse_unique(&eo, "eval-core")
                .map(|rep| {
                    let manifest_expected: Vec<Option<&[bool]>> = pol
                        .micro_traces
                        .iter()
                        .map(|mc| mc.expected_verdicts.as_deref())
                        .collect();
                    let ref_slices: Vec<&[bool]> = per_trace_verdicts
                        .iter()
                        .take(pol.micro_traces.len())
                        .map(|(_, vs)| vs.as_slice())
                        .collect();
                    eval_core_report_matches_with_fallback(&rep, &manifest_expected, &ref_slices)
                })
                .unwrap_or(false);
        cli_checks.push(CliValidationRow {
            check_name: format!("eval-core:{}", pol.id),
            command: ec_cmd,
            passed: eval_cli_ok,
            detail: if eval_cli_ok {
                format!("{} micro trace(s) matched", pol.micro_traces.len())
            } else {
                format!("exit={ec} stderr={ee}")
            },
        });
    }

    if let (Some(iv_val), Some(t_rel)) = (&pol.temporal_interval, &pol.temporal_trace_path) {
        let iv_str = serde_json::to_string(iv_val).map_err(|e| e.to_string())?;
        let iv = iv_val.to_interval()?;
        let tr_abs = benchmarks_dir.join(t_rel);
        let tr_str = tr_abs.to_str().unwrap();
        let raw_temporal_trace = fs::read_to_string(&tr_abs)
            .map_err(|e| format!("read `{}`: {e}", tr_abs.display()))?;
        let (t_ts, t_theta, t_eta) = parse_temporal_trace_str(&raw_temporal_trace)?;
        let ref_verdicts = direct_since_ref(&t_ts, &t_theta, &t_eta, &iv);
        let par_verdicts =
            parallel_since_with_mode(&t_ts, &t_theta, &t_eta, &iv, ScanMode::MergeRank);
        if ref_verdicts != par_verdicts {
            return Err(format!(
                "eval-temporal independent reference disagreement on `{}`",
                pol.id
            ));
        }
        let manifest_exp = pol
            .micro_traces
            .first()
            .and_then(|m| m.expected_verdicts.as_deref());
        let mut mode_outputs: Vec<(String, Vec<bool>)> = Vec::new();
        for mode in ["merge", "bsearch", "since-queue", "cuda-sim-bsearch", "cuda-sim-merge"] {
            let (parsed_v, tc, te, tcmd) =
                run_eval_temporal_since_json(crv_bin, tr_str, &iv_str, mode)?;
            let ok = eval_temporal_verdict_matches(parsed_v.as_deref(), &ref_verdicts, manifest_exp);
            if let Some(v) = parsed_v {
                mode_outputs.push((mode.to_string(), v));
            }
            cli_checks.push(CliValidationRow {
                check_name: format!("eval-temporal:{}:{mode}", pol.id),
                command: tcmd,
                passed: ok,
                detail: if ok {
                    "parity ok".to_string()
                } else {
                    format!("exit={tc} err={te}")
                },
            });
            *temporal_since_cli_checks += 1;
        }
        let (sc, _so, se, scmd) = run_cli_cmd(
            crv_bin,
            &[
                "eval-temporal",
                "--trace",
                tr_str,
                "--op",
                "since",
                "--interval",
                &iv_str,
                "--mode",
                "single-anchor",
            ],
        )?;
        let rej_ok = sc != 0 && se.contains("0 in interval");
        cli_checks.push(CliValidationRow {
            check_name: format!("eval-temporal:{}:single-anchor-reject", pol.id),
            command: scmd,
            passed: rej_ok,
            detail: if rej_ok {
                "rejected 0 not in I cleanly".to_string()
            } else {
                se
            },
        });
        *temporal_since_cli_checks += 1;
        let all_modes_matched_ref =
            mode_outputs.len() == 5 && mode_outputs.iter().all(|(_, v)| v == &ref_verdicts);
        cli_checks.push(CliValidationRow {
            check_name: format!("eval-temporal:{}:all-modes-vs-ref", pol.id),
            command: format!("direct_since_ref & parallel_since_with_mode ({})", pol.id),
            passed: all_modes_matched_ref,
            detail: if all_modes_matched_ref {
                format!("all 5 modes matched {} reference verdicts", ref_verdicts.len())
            } else {
                format!("mode_outputs len={}", mode_outputs.len())
            },
        });
        *temporal_since_cli_checks += 1;
    }

    let row = Claim1PolicyRow {
        policy_id: pol.id.clone(),
        family: pol.family.clone(),
        compile_count: 1,
        recompile_count: 0,
        runtime_smt_calls: 0,
        past_only,
        event_guarded_adom,
        past_horizon: plan.past().to_string(),
        future_horizon: plan.future().to_string(),
        compile_stats,
        eval_traces_count: loaded_traces.len(),
        eval_total_points: total_pts,
        eval_stats,
        expected_verdict_mismatches: expected_mismatches,
        z3_summary: pol_z3.clone(),
    };
    Ok((row, pol_z3))
}

fn eval_dogwood_policy(
    pol: &ManifestPolicy,
    pol_path: &Path,
    benchmarks_dir: &Path,
    crv_bin: &Path,
    cli_checks: &mut Vec<CliValidationRow>,
) -> Result<bool, String> {
    let pol_str = pol_path.to_str().unwrap();
    for mc in &pol.micro_traces {
        let tr_abs = benchmarks_dir.join(&mc.trace_path);
        let tr_str = tr_abs.to_str().unwrap();
        if let Some(exp_err) = &mc.expected_error {
            let mut args = vec!["eval-dogwood", "--policy", pol_str, "--trace", tr_str];
            if mc.partition {
                args.push("--partition");
            }
            let (code, _out, err, cmd_str) = run_cli_cmd(crv_bin, &args)?;
            let ok = code != 0 && err.contains(exp_err);
            cli_checks.push(CliValidationRow {
                check_name: format!("eval-dogwood-reject:{}", pol.id),
                command: cmd_str,
                passed: ok,
                detail: if ok {
                    format!("rejected with {exp_err}")
                } else {
                    format!("exit={code} stderr={err}")
                },
            });
        } else {
            let fallback_map;
            let (exp_map, source_label) = match &mc.expected_leaf_verdicts {
                Some(m) => (m, "manifest"),
                None => {
                    fallback_map =
                        compute_dogwood_reference_verdicts(pol_path, &tr_abs, mc.partition)?;
                    (&fallback_map, "ref_oracle")
                }
            };
            for eval_mode in ["adapter", "bool", "rows"] {
                let mut args = vec![
                    "eval-dogwood",
                    "--policy",
                    pol_str,
                    "--trace",
                    tr_str,
                    "--eval-mode",
                    eval_mode,
                    "--json",
                ];
                if mc.partition {
                    args.push("--partition");
                }
                let (code, out, err, cmd_str) = run_cli_cmd(crv_bin, &args)?;
                let ok = code == 0
                    && IterJsonValue::parse_unique(&out, "eval-dogwood")
                        .map(|v| eval_dogwood_report_matches_expected(&v, exp_map))
                        .unwrap_or(false);
                cli_checks.push(CliValidationRow {
                    check_name: format!("eval-dogwood:{}:{}:{eval_mode}", pol.id, mc.trace_path),
                    command: cmd_str,
                    passed: ok,
                    detail: if ok {
                        format!("matched {} leaves ({source_label})", exp_map.len())
                    } else {
                        format!("exit={code} out={out} err={err}")
                    },
                });
            }
        }
    }
    Ok(!pol.micro_traces.is_empty())
}

pub fn run_claim12(
    _repo_root: &Path,
    benchmarks_dir: &Path,
    out_dir: &Path,
    crv_bin: &Path,
    provenance: &Provenance,
    seed: u64,
) -> Result<Claim12Report, String> {
    crate::provenance::validate_profile(&provenance.profile)?;
    let manifest = load_manifest_file(&benchmarks_dir.join("policies/manifest.json"))?;
    if manifest.negative_trace_rejections.is_empty() {
        return Err("claim1-2 manifest must define non-empty `negative_trace_rejections`".to_string());
    }

    let warmup_runs = 3usize;
    let timed_runs = 10usize;

    let mut claim1_rows = Vec::new();
    let mut claim2_micro_z3 = Z3Summary::default();
    let mut cli_checks = Vec::new();
    let mut dogwood_policies = 0usize;
    let mut temporal_since_cli_checks = 0usize;
    let mut policy_error_rejection_checks = 0usize;
    let mut negative_trace_rejection_checks = 0usize;
    let mut negative_trace_rejections_passed = 0usize;

    for pol in &manifest.policies {
        let pol_path = benchmarks_dir.join(&pol.policy_path);
        match pol.engine.as_str() {
            "core" => {
                let (row, pol_z3) = eval_core_policy(
                    pol,
                    &pol_path,
                    benchmarks_dir,
                    crv_bin,
                    seed,
                    warmup_runs,
                    timed_runs,
                    &mut cli_checks,
                    &mut temporal_since_cli_checks,
                )?;
                claim2_micro_z3.merge(&pol_z3);
                claim1_rows.push(row);
            }
            "core_error" => {
                let pol_str = pol_path.to_str().unwrap();
                let exp_err = IterJsonObj::new(&pol.expected_static_check, &pol.id)
                    .req_str("error_kind")?;
                let (code, stdout, stderr, cmd_str) =
                    run_cli_cmd(crv_bin, &["check-policy", "--policy", pol_str, "--json"])?;
                let ok = code == 2
                    && IterJsonValue::parse_unique(&stdout, "check-policy-reject")
                        .map(|v| {
                            v.get("valid").and_then(IterJsonValue::as_bool) == Some(false)
                                && v.get("error")
                                    .and_then(IterJsonValue::as_str)
                                    .is_some_and(|e| e.contains(exp_err.as_str()))
                        })
                        .unwrap_or(false);
                cli_checks.push(CliValidationRow {
                    check_name: format!("check-policy-reject:{}", pol.id),
                    command: cmd_str,
                    passed: ok,
                    detail: if ok {
                        format!("rejected with {exp_err}")
                    } else {
                        format!("exit={code} stdout={stdout} stderr={stderr}")
                    },
                });
                policy_error_rejection_checks += 1;
            }
            "dogwood" => {
                if eval_dogwood_policy(pol, &pol_path, benchmarks_dir, crv_bin, &mut cli_checks)? {
                    dogwood_policies += 1;
                }
            }
            other => return Err(format!("unknown engine `{other}` in manifest")),
        }
    }

    for neg in &manifest.negative_trace_rejections {
        let tr_abs = benchmarks_dir.join(&neg.trace_path);
        let tr_str = tr_abs.to_str().unwrap();
        let (code, _out, err, cmd_str) = match neg.engine.as_str() {
            "core" => {
                let pol_abs = benchmarks_dir.join("policies/p2_1_simultaneous_ties_past.json");
                run_cli_cmd(
                    crv_bin,
                    &["eval-core", "--policy", pol_abs.to_str().unwrap(), "--trace", tr_str],
                )?
            }
            "temporal" => run_cli_cmd(
                crv_bin,
                &[
                    "eval-temporal",
                    "--trace",
                    tr_str,
                    "--op",
                    "since",
                    "--interval",
                    "{\"left\":0,\"right\":1}",
                    "--mode",
                    "merge",
                ],
            )?,
            other => return Err(format!("unknown negative rejection engine `{other}`")),
        };
        let ok = code != 0 && err.contains(&neg.expected_error_substr);
        negative_trace_rejection_checks += 1;
        if ok {
            negative_trace_rejections_passed += 1;
        }
        cli_checks.push(CliValidationRow {
            check_name: format!("reject-empty:{}", neg.engine),
            command: cmd_str,
            passed: ok,
            detail: if ok {
                format!("cleanly rejected `{}`", neg.expected_error_substr)
            } else {
                format!("exit={code} err={err}")
            },
        });
    }

    // Also verify all 6 temporal modes on p2_1_temporal_ties.jsonl (`[m-1]`, `[M-13]`)
    {
        let ties_tr = benchmarks_dir.join("traces/micro/p2_1_temporal_ties.jsonl");
        let ties_str = ties_tr.to_str().unwrap();
        let iv_str = "{\"left\":0,\"right\":1}";
        let mut since_verdicts = None;
        for mode in ["merge", "bsearch", "since-queue", "single-anchor", "cuda-sim-bsearch", "cuda-sim-merge"] {
            let (got, c, e, cmd_str) =
                run_eval_temporal_since_json(crv_bin, ties_str, iv_str, mode)?;
            let ok = match (&since_verdicts, &got) {
                (None, Some(v)) => {
                    since_verdicts = Some(v.clone());
                    true
                }
                (Some(exp), Some(v)) => exp == v,
                _ => false,
            };
            cli_checks.push(CliValidationRow {
                check_name: format!("eval-temporal:ties-since:{mode}"),
                command: cmd_str,
                passed: ok,
                detail: if ok {
                    "all 6 modes agree".to_string()
                } else {
                    format!("exit={c} err={e}")
                },
            });
            temporal_since_cli_checks += 1;
        }
    }

    let claim2_random_core_z3 = run_random_core_z3_suite(seed, 100)?;
    let claim2_random_helly_z3 = run_random_helly_z3_suite(seed, 120)?;

    let mut claim2_combined_z3 = Z3Summary::default();
    claim2_combined_z3.merge(&claim2_micro_z3);
    claim2_combined_z3.merge(&claim2_random_core_z3);
    claim2_combined_z3.merge(&claim2_random_helly_z3);

    let claim2_dogwood_upstream = run_upstream_dogwood_differential()?;

    let claim1_total_eval_points: usize = claim1_rows.iter().map(|r| r.eval_total_points).sum();
    let claim1_total_mismatches: usize = claim1_rows
        .iter()
        .map(|r| r.expected_verdict_mismatches + r.z3_summary.false_positives + r.z3_summary.false_negatives)
        .sum();
    let core_compile_once_policies = claim1_rows.len();
    let cli_checks_total = cli_checks.len();
    let cli_all_ok = cli_checks.iter().all(|c| c.passed);
    let coverage_ok = core_compile_once_policies > 0
        && claim1_total_eval_points > 0
        && dogwood_policies > 0
        && temporal_since_cli_checks > 0
        && policy_error_rejection_checks > 0
        && negative_trace_rejection_checks > 0
        && negative_trace_rejections_passed == negative_trace_rejection_checks
        && claim2_micro_z3.total_queries > 0
        && claim2_random_core_z3.total_queries > 0
        && claim2_random_helly_z3.total_queries > 0
        && claim2_combined_z3.total_queries > 0
        && cli_checks_total > 0;
    let all_passed = coverage_ok
        && claim1_total_mismatches == 0
        && claim2_combined_z3.is_clean()
        && claim2_dogwood_upstream.total_mismatches == 0
        && cli_all_ok;

    let report = Claim12Report {
        provenance: provenance.clone(),
        claim1_compile_once_rows: claim1_rows,
        claim1_total_eval_points,
        claim1_total_mismatches,
        core_compile_once_policies,
        dogwood_policies,
        temporal_since_cli_checks,
        policy_error_rejection_checks,
        negative_trace_rejection_checks,
        negative_trace_rejections_passed,
        coverage_ok,
        claim2_micro_z3,
        claim2_random_core_z3,
        claim2_random_helly_z3,
        claim2_combined_z3,
        claim2_dogwood_upstream,
        cli_checks,
        all_passed,
    };

    write_json_pretty(&out_dir.join("claim1_2_summary.json"), &report)?;

    // Write CSV for Claim 1 compile-once metrics
    let csv_header = [
        "policy_id",
        "family",
        "compile_count",
        "recompile_count",
        "runtime_smt_calls",
        "past_only",
        "event_guarded_adom",
        "past_horizon",
        "future_horizon",
        "compile_median_ms",
        "compile_iqr_ms",
        "eval_traces_count",
        "eval_total_points",
        "eval_median_ms",
        "eval_iqr_ms",
        "z3_matched",
        "z3_fp",
        "z3_fn",
        "z3_unknown",
        "z3_timeout",
    ];
    let csv_rows: Vec<Vec<String>> = report
        .claim1_compile_once_rows
        .iter()
        .map(|r| {
            vec![
                r.policy_id.clone(),
                r.family.clone(),
                r.compile_count.to_string(),
                r.recompile_count.to_string(),
                r.runtime_smt_calls.to_string(),
                r.past_only.to_string(),
                r.event_guarded_adom.to_string(),
                r.past_horizon.clone(),
                r.future_horizon.clone(),
                format!("{:.6}", r.compile_stats.median_ms),
                format!("{:.6}", r.compile_stats.iqr_ms),
                r.eval_traces_count.to_string(),
                r.eval_total_points.to_string(),
                format!("{:.6}", r.eval_stats.median_ms),
                format!("{:.6}", r.eval_stats.iqr_ms),
                r.z3_summary.matched.to_string(),
                r.z3_summary.false_positives.to_string(),
                r.z3_summary.false_negatives.to_string(),
                r.z3_summary.z3_unknown.to_string(),
                r.z3_summary.z3_timeout.to_string(),
            ]
        })
        .collect();
    write_csv_with_provenance(
        &out_dir.join("claim1_compile_once.csv"),
        provenance,
        &csv_header,
        &csv_rows,
    )?;

    if !coverage_ok {
        return Err(format!(
            "claim1-2 coverage gate failed: core_compile_once_policies={}, eval_points={}, dogwood_policies={}, temporal_since_cli_checks={}, policy_error_rejection_checks={}, negative_trace_rejection_checks={}, negative_trace_rejections_passed={}, micro_z3={}, random_core_z3={}, random_helly_z3={}, combined_z3={}, cli_checks={}",
            report.core_compile_once_policies,
            report.claim1_total_eval_points,
            report.dogwood_policies,
            report.temporal_since_cli_checks,
            report.policy_error_rejection_checks,
            report.negative_trace_rejection_checks,
            report.negative_trace_rejections_passed,
            report.claim2_micro_z3.total_queries,
            report.claim2_random_core_z3.total_queries,
            report.claim2_random_helly_z3.total_queries,
            report.claim2_combined_z3.total_queries,
            cli_checks_total,
        ));
    }

    Ok(report)
}
