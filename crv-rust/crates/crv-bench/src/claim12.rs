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
    Z3Summary, core_formula_to_smt_queries_batch, direct_since_ref, helly_query_to_smt,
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

fn parse_bool_vec_iter(v: &IterJsonValue) -> Option<Vec<bool>> {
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

fn json_field_str(obj: &IterJsonValue, key: &str, ctx: &str) -> Result<String, String> {
    obj.get(key)
        .and_then(IterJsonValue::as_str)
        .map(str::to_string)
        .ok_or_else(|| format!("missing string `{key}` in {ctx}"))
}

fn json_field_str_opt(obj: &IterJsonValue, key: &str) -> Result<Option<String>, String> {
    match obj.get(key) {
        None => Ok(None),
        Some(v) if v.is_null() => Ok(None),
        Some(v) => v
            .as_str()
            .map(|s| Some(s.to_string()))
            .ok_or_else(|| format!("expected string `{key}`")),
    }
}

pub fn parse_manifest_file_iter(raw: &str) -> Result<ManifestFile, String> {
    let root = IterJsonValue::parse_unique(raw, "ManifestFile")?;
    let suite_version = json_field_str(&root, "suite_version", "ManifestFile")?;
    let date = json_field_str(&root, "date", "ManifestFile")?;

    let policies_arr = root
        .get("policies")
        .and_then(IterJsonValue::as_array)
        .ok_or_else(|| "missing array `policies` in ManifestFile".to_string())?;
    if policies_arr.is_empty() {
        return Err("ManifestFile `policies` must be non-empty".to_string());
    }
    let mut policies = Vec::with_capacity(policies_arr.len());
    for p in policies_arr {
        let id = json_field_str(p, "id", "ManifestPolicy")?;
        let family = json_field_str(p, "family", "ManifestPolicy")?;
        let engine = json_field_str(p, "engine", "ManifestPolicy")?;
        let policy_path = json_field_str(p, "policy_path", "ManifestPolicy")?;
        let description = json_field_str(p, "description", "ManifestPolicy")?;
        let expected_static_check = p
            .get("expected_static_check")
            .ok_or_else(|| "missing `expected_static_check` in ManifestPolicy".to_string())?
            .clone();
        let required_event_schema = json_field_str(p, "required_event_schema", "ManifestPolicy")?;
        let pinned_oracle_classification =
            json_field_str(p, "pinned_oracle_classification", "ManifestPolicy")?;
        let refs_arr = p
            .get("counterexample_refs")
            .and_then(IterJsonValue::as_array)
            .ok_or_else(|| "missing array `counterexample_refs` in ManifestPolicy".to_string())?;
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
        let temporal_trace_path = json_field_str_opt(p, "temporal_trace_path")?;

        let micro_traces = match p.get("micro_traces") {
            None => Vec::new(),
            Some(v) => {
                let arr = v
                    .as_array()
                    .ok_or_else(|| "expected array `micro_traces` in ManifestPolicy".to_string())?;
                let mut out = Vec::with_capacity(arr.len());
                for mt in arr {
                    let _ = mt.as_unique_object("ManifestTraceCase")?;
                    let trace_path = json_field_str(mt, "trace_path", "ManifestTraceCase")?;
                    let partition = match mt.get("partition") {
                        None => false,
                        Some(b) => b
                            .as_bool()
                            .ok_or_else(|| "expected bool `partition`".to_string())?,
                    };
                    let expected_verdicts = match mt.get("expected_verdicts") {
                        None => None,
                        Some(ev) if ev.is_null() => None,
                        Some(ev) => {
                            let arr = ev
                                .as_array()
                                .ok_or_else(|| "expected array `expected_verdicts`".to_string())?;
                            let mut bs = Vec::with_capacity(arr.len());
                            for item in arr {
                                bs.push(
                                    item.as_bool()
                                        .ok_or_else(|| "expected bool in expected_verdicts".to_string())?,
                                );
                            }
                            Some(bs)
                        }
                    };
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
                    let expected_error = json_field_str_opt(mt, "expected_error")?;
                    out.push(ManifestTraceCase {
                        trace_path,
                        partition,
                        expected_verdicts,
                        expected_leaf_verdicts,
                        expected_error,
                    });
                }
                out
            }
        };

        policies.push(ManifestPolicy {
            id,
            family,
            engine,
            policy_path,
            description,
            expected_static_check,
            required_event_schema,
            pinned_oracle_classification,
            counterexample_refs,
            temporal_interval,
            temporal_trace_path,
            micro_traces,
        });
    }

    let neg_arr = root
        .get("negative_trace_rejections")
        .and_then(IterJsonValue::as_array)
        .ok_or_else(|| "missing array `negative_trace_rejections` in ManifestFile".to_string())?;
    if neg_arr.is_empty() {
        return Err("ManifestFile `negative_trace_rejections` must be non-empty".to_string());
    }
    let mut negative_trace_rejections = Vec::with_capacity(neg_arr.len());
    for n in neg_arr {
        let _ = n.as_unique_object("NegativeTraceSpec")?;
        negative_trace_rejections.push(NegativeTraceSpec {
            engine: json_field_str(n, "engine", "NegativeTraceSpec")?,
            trace_path: json_field_str(n, "trace_path", "NegativeTraceSpec")?,
            expected_error_substr: json_field_str(n, "expected_error_substr", "NegativeTraceSpec")?,
        });
    }

    Ok(ManifestFile {
        suite_version,
        date,
        policies,
        negative_trace_rejections,
    })
}

fn load_core_formula(path: &Path) -> Result<CoreFormula, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    let spec = parse_core_formula_spec_iter(&raw)
        .map_err(|e| format!("parse `{}`: {e}", path.display()))?;
    spec.to_core_formula()
}

fn load_core_trace(path: &Path) -> Result<IndexedTrace, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("read `{}`: {e}", path.display()))?;
    parse_core_trace_str(&raw)
}

fn run_random_core_z3_suite(seed: u64, count: usize) -> Result<Z3Summary, String> {
    let mut rng = SplitMix64(seed ^ 0xA5A5_5A5A_1234_5678);
    let mut summary = Z3Summary::default();
    let mut queries = Vec::new();
    let mut rust_answers = Vec::new();

    // Calibration offset formula: ExR(Neg(Once_[0,5](ExAdom(ExAdom(M(1,0) && !(-1/4 <= y-x-c <= 1/4))))))
    let diff_minus_c = Poly::var(0).sub(Poly::var(1)).sub(Poly::var(2));
    let calib_formula = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(5)),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            CoreFormula::Conj(
                Box::new(CoreFormula::Rel {
                    rel: "M".to_string(),
                    args: vec![1, 0],
                }),
                Box::new(CoreFormula::Neg(Box::new(CoreFormula::Conj(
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
                )))),
            ),
        ))))),
    )))));
    let calib_plan = compile_lra(&calib_formula).map_err(|e| format!("compile calib: {e:?}"))?;

    // Negated quantifier formula: Neg(ExR(Once_[0,5](ExAdom(ExAdom(M(x,y) && z == y)))))
    // Tests SMT-LIB2 non-hoisting of negated quantifiers + two-sided temporal + Tp.
    let neg_ex_formula = CoreFormula::Neg(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(5)),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
            CoreFormula::Conj(
                Box::new(CoreFormula::Rel {
                    rel: "M".to_string(),
                    args: vec![1, 0],
                }),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Eq,
                    Poly::var(2),
                    Poly::var(0),
                ))),
            ),
        ))))),
    )))));
    let neg_ex_plan = compile_lra(&neg_ex_formula).map_err(|e| format!("compile neg_ex: {e:?}"))?;

    // Two-sided bounded formula: ExR(Conj(Once_[0,3](ExAdom(ExAdom(M(x,y) && z >= y))), Eventually_[0,3](ExAdom(ExAdom(M(x,y) && z <= y)))))
    let two_sided_formula = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Once(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(3)),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
                CoreFormula::Conj(
                    Box::new(CoreFormula::Rel {
                        rel: "M".to_string(),
                        args: vec![1, 0],
                    }),
                    Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Ge,
                        Poly::var(2),
                        Poly::var(0),
                    ))),
                ),
            ))))),
        )),
        Box::new(CoreFormula::Eventually(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(3)),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
                CoreFormula::Conj(
                    Box::new(CoreFormula::Rel {
                        rel: "M".to_string(),
                        args: vec![1, 0],
                    }),
                    Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Le,
                        Poly::var(2),
                        Poly::var(0),
                    ))),
                ),
            ))))),
        )),
    )));
    let two_sided_plan =
        compile_lra(&two_sided_formula).map_err(|e| format!("compile two_sided: {e:?}"))?;

    // Nested elimination under trace: ExR(ExR(Once_[0,4](ExAdom(M(x,y) && u == x && v == y - u)) && v >= 1/2))
    let nested_formula = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Once(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(4)),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(
                CoreFormula::Conj(
                    Box::new(CoreFormula::Rel {
                        rel: "M".to_string(),
                        args: vec![1, 0],
                    }),
                    Box::new(CoreFormula::Conj(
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
                    )),
                ),
            ))))),
        )),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Ge,
            Poly::var(0),
            Poly::constant(ExactRat::new(1, 2)),
        ))),
    )))));
    let nested_plan = compile_lra(&nested_formula).map_err(|e| format!("compile nested: {e:?}"))?;

    for case_idx in 0..count {
        let len = rng.gen_range_i64(2, 6) as usize;
        let sat_bias = rng.gen_bool(1, 2);
        let tr = gen_unseen_calibration_trace(rng.next_u64(), len, sat_bias);
        let selector = case_idx % 4;
        let (formula, plan) = match selector {
            0 => (&calib_formula, &calib_plan),
            1 => (&neg_ex_formula, &neg_ex_plan),
            2 => (&two_sided_formula, &two_sided_plan),
            _ => (&nested_formula, &nested_plan),
        };
        let ans_vec = try_eval_plan_trace(plan, &tr, &[])
            .map_err(|e| format!("random core try_eval_plan_trace: {e:?}"))?;
        rust_answers.extend(ans_vec);
        queries.extend(core_formula_to_smt_queries_batch(formula, &tr, &[])?);
    }

    // Batch Z3 checks in chunks of 100 to keep command pipes crisp.
    for chunk_idx in (0..queries.len()).step_by(100) {
        let end = (chunk_idx + 100).min(queries.len());
        let statuses = run_z3_queries(&queries[chunk_idx..end], 10_000)?;
        for (&ans, &st) in rust_answers[chunk_idx..end].iter().zip(statuses.iter()) {
            summary.record(ans, st);
        }
    }

    Ok(summary)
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

    let z3_out = run_z3_queries(&smts, 10_000)?;
    let mut summary = Z3Summary::default();
    for (&ans, &st) in exact_ans.iter().zip(z3_out.iter()) {
        summary.record(ans, st);
    }
    Ok(summary)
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

pub fn run_claim12(
    _repo_root: &Path,
    benchmarks_dir: &Path,
    out_dir: &Path,
    crv_bin: &Path,
    provenance: &Provenance,
    seed: u64,
) -> Result<Claim12Report, String> {
    crate::provenance::validate_profile(&provenance.profile)?;
    let manifest_path = benchmarks_dir.join("policies/manifest.json");
    let manifest_raw = fs::read_to_string(&manifest_path)
        .map_err(|e| format!("read `{}`: {e}", manifest_path.display()))?;
    let manifest: ManifestFile = parse_manifest_file_iter(&manifest_raw)?;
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
                let formula = load_core_formula(&pol_path)?;
                let past_only = formula.is_past_only();
                let event_guarded_adom = formula.event_guarded_adom();

                // Warmup + timed compile_lra runs
                for _ in 0..warmup_runs {
                    let _ = compile_lra(&formula).map_err(format_compile_error)?;
                }
                let mut compile_samples_ns = Vec::with_capacity(timed_runs);
                let mut plan_opt = None;
                for _ in 0..timed_runs {
                    let t0 = Instant::now();
                    let plan = compile_lra(&formula).map_err(format_compile_error)?;
                    compile_samples_ns.push(t0.elapsed().as_nanos());
                    plan_opt = Some(plan);
                }
                let plan = plan_opt.unwrap();
                let compile_stats = compute_timing_stats(warmup_runs, &compile_samples_ns);

                // Verify static metadata against manifest
                let exp_past_only = pol
                    .expected_static_check
                    .get("past_only")
                    .and_then(IterJsonValue::as_bool)
                    .ok_or_else(|| format!("missing bool `past_only` on {}", pol.id))?;
                let exp_guarded = pol
                    .expected_static_check
                    .get("event_guarded_adom")
                    .and_then(IterJsonValue::as_bool)
                    .ok_or_else(|| format!("missing bool `event_guarded_adom` on {}", pol.id))?;
                let exp_past_h = pol
                    .expected_static_check
                    .get("past_horizon")
                    .and_then(IterJsonValue::as_str)
                    .ok_or_else(|| format!("missing string `past_horizon` on {}", pol.id))?;
                let exp_fut_h = pol
                    .expected_static_check
                    .get("future_horizon")
                    .and_then(IterJsonValue::as_str)
                    .ok_or_else(|| format!("missing string `future_horizon` on {}", pol.id))?;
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

                // Collect traces for compile-once reuse: manifest micro_traces + unseen generated traces for P3.2a/P3.1a
                let mut loaded_traces: Vec<(String, IndexedTrace, Option<Vec<bool>>)> = Vec::new();
                for mc in &pol.micro_traces {
                    let tr_path = benchmarks_dir.join(&mc.trace_path);
                    let tr = load_core_trace(&tr_path)?;
                    loaded_traces.push((mc.trace_path.clone(), tr, mc.expected_verdicts.clone()));
                }
                if pol.id == "P3.2a" {
                    for u_idx in 0..5usize {
                        let sat = u_idx % 2 == 0;
                        let tr = gen_unseen_calibration_trace(
                            seed ^ (0x5150_0000 + u_idx as u64),
                            6,
                            sat,
                        );
                        loaded_traces.push((format!("generated_unseen_calib_{u_idx}"), tr, None));
                    }
                }

                // Warmup + timed evaluation using the SINGLE compiled CTRAPlan (zero recompilation, zero runtime SMT)
                let eval_single_pass = || -> Result<(usize, usize, Vec<(String, Vec<bool>)>), String> {
                    let mut total_pts = 0usize;
                    let mut mismatches = 0usize;
                    let mut per_trace_verdicts = Vec::with_capacity(loaded_traces.len());
                    for (label, tr, exp_opt) in &loaded_traces {
                        let vs = try_eval_plan_trace(&plan, tr, &[])
                            .map_err(|e| format!("claim1 try_eval_plan_trace `{}`: {e:?}", pol.id))?;
                        total_pts += vs.len();
                        if let Some(exp) = exp_opt {
                            if &vs != exp {
                                mismatches += 1;
                            }
                        }
                        per_trace_verdicts.push((label.clone(), vs));
                    }
                    Ok((total_pts, mismatches, per_trace_verdicts))
                };

                for _ in 0..warmup_runs {
                    let _ = eval_single_pass()?;
                }
                let mut eval_samples_ns = Vec::with_capacity(timed_runs);
                let mut final_eval = None;
                for _ in 0..timed_runs {
                    let t0 = Instant::now();
                    let res = eval_single_pass()?;
                    eval_samples_ns.push(t0.elapsed().as_nanos());
                    final_eval = Some(res);
                }
                let (total_pts, expected_mismatches, per_trace_verdicts) = final_eval.unwrap();
                let eval_stats = compute_timing_stats(warmup_runs, &eval_samples_ns);

                // Independent Z3 validation on every trace & every timepoint of this policy
                let mut smts = Vec::new();
                let mut rust_ans = Vec::new();
                for ((_, tr, _), (_, vs)) in loaded_traces.iter().zip(per_trace_verdicts.iter()) {
                    rust_ans.extend_from_slice(vs);
                    smts.extend(core_formula_to_smt_queries_batch(&formula, tr, &[])?);
                }
                let statuses = run_z3_queries(&smts, 10_000)?;
                let mut pol_z3 = Z3Summary::default();
                for (&ans, &st) in rust_ans.iter().zip(statuses.iter()) {
                    pol_z3.record(ans, st);
                }
                claim2_micro_z3.merge(&pol_z3);

                // CLI check-policy verification
                let pol_str = pol_path.to_str().unwrap();
                let (code, stdout, stderr, cmd_str) =
                    run_cli_cmd(crv_bin, &["check-policy", "--policy", pol_str, "--json"])?;
                let cli_ok = if code == 0 {
                    IterJsonValue::parse_unique(&stdout, "check-policy")
                        .map(|v| {
                            v.get("valid").and_then(IterJsonValue::as_bool) == Some(true)
                                && v.get("past_horizon").and_then(IterJsonValue::as_str)
                                    == Some(exp_past_h)
                                && v.get("future_horizon").and_then(IterJsonValue::as_str)
                                    == Some(exp_fut_h)
                        })
                        .unwrap_or(false)
                } else {
                    false
                };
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

                // CLI eval-core verification across all micro_traces in a single compile-once CLI call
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
                    let eval_cli_ok = if ec == 0 {
                        IterJsonValue::parse_unique(&eo, "eval-core")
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
                                eval_core_report_matches_with_fallback(
                                    &rep,
                                    &manifest_expected,
                                    &ref_slices,
                                )
                            })
                            .unwrap_or(false)
                    } else {
                        false
                    };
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

                // If temporal_interval + temporal_trace_path are present (e.g. P2.2), check `crv eval-temporal` parity!
                if let (Some(iv_val), Some(t_rel)) = (&pol.temporal_interval, &pol.temporal_trace_path) {
                    let iv_str = serde_json::to_string(iv_val).map_err(|e| e.to_string())?;
                    let iv = iv_val.to_interval()?;
                    let tr_abs = benchmarks_dir.join(t_rel);
                    let tr_str = tr_abs.to_str().unwrap();
                    let raw_temporal_trace = fs::read_to_string(&tr_abs)
                        .map_err(|e| format!("read `{}`: {e}", tr_abs.display()))?;
                    let (t_ts, t_theta, t_eta) = parse_temporal_trace_str(&raw_temporal_trace)?;
                    let ref_verdicts = direct_since_ref(&t_ts, &t_theta, &t_eta, &iv);
                    let par_verdicts = parallel_since_with_mode(
                        &t_ts,
                        &t_theta,
                        &t_eta,
                        &iv,
                        ScanMode::MergeRank,
                    );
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
                        let (tc, to, te, tcmd) = run_cli_cmd(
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
                                mode,
                                "--json",
                            ],
                        )?;
                        let parsed_v = if tc == 0 {
                            IterJsonValue::parse_unique(&to, "eval-temporal")
                                .ok()
                                .and_then(|v| parse_bool_vec_iter(v.get("verdicts")?))
                        } else {
                            None
                        };
                        let ok = eval_temporal_verdict_matches(
                            parsed_v.as_deref(),
                            &ref_verdicts,
                            manifest_exp,
                        );
                        if let Some(v) = parsed_v {
                            mode_outputs.push((mode.to_string(), v));
                        }
                        cli_checks.push(CliValidationRow {
                            check_name: format!("eval-temporal:{}:{mode}", pol.id),
                            command: tcmd,
                            passed: ok,
                            detail: if ok { "parity ok".to_string() } else { format!("exit={tc} err={te}") },
                        });
                        temporal_since_cli_checks += 1;
                    }
                    // Verify single-anchor cleanly rejects 0 not in interval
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
                        detail: if rej_ok { "rejected 0 not in I cleanly".to_string() } else { se },
                    });
                    temporal_since_cli_checks += 1;
                    let all_modes_matched_ref = mode_outputs.len() == 5
                        && mode_outputs.iter().all(|(_, v)| v == &ref_verdicts);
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
                    temporal_since_cli_checks += 1;
                }

                claim1_rows.push(Claim1PolicyRow {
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
                    z3_summary: pol_z3,
                });
            }
            "core_error" => {
                let pol_str = pol_path.to_str().unwrap();
                let exp_err = pol
                    .expected_static_check
                    .get("error_kind")
                    .and_then(IterJsonValue::as_str)
                    .ok_or("missing error_kind")?;
                let (code, stdout, stderr, cmd_str) =
                    run_cli_cmd(crv_bin, &["check-policy", "--policy", pol_str, "--json"])?;
                let ok = code == 2
                    && IterJsonValue::parse_unique(&stdout, "check-policy-reject")
                        .map(|v| {
                            v.get("valid").and_then(IterJsonValue::as_bool) == Some(false)
                                && v.get("error")
                                    .and_then(IterJsonValue::as_str)
                                    .is_some_and(|e| e.contains(exp_err))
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
                let pol_str = pol_path.to_str().unwrap();
                if !pol.micro_traces.is_empty() {
                    dogwood_policies += 1;
                }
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
                                fallback_map = compute_dogwood_reference_verdicts(
                                    &pol_path,
                                    &tr_abs,
                                    mc.partition,
                                )?;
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
                            let ok = if code == 0 {
                                IterJsonValue::parse_unique(&out, "eval-dogwood")
                                    .map(|v| eval_dogwood_report_matches_expected(&v, exp_map))
                                    .unwrap_or(false)
                            } else {
                                false
                            };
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
            }
            other => return Err(format!("unknown engine `{other}` in manifest")),
        }
    }

    // Negative empty-trace checks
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
            let (c, o, e, cmd_str) = run_cli_cmd(
                crv_bin,
                &[
                    "eval-temporal",
                    "--trace",
                    ties_str,
                    "--op",
                    "since",
                    "--interval",
                    iv_str,
                    "--mode",
                    mode,
                    "--json",
                ],
            )?;
            let got = if c == 0 {
                IterJsonValue::parse_unique(&o, "eval-temporal")
                    .ok()
                    .and_then(|v| parse_bool_vec_iter(v.get("verdicts")?))
            } else {
                None
            };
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
                detail: if ok { "all 6 modes agree".to_string() } else { format!("exit={c} err={e}") },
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
