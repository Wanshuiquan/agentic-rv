use std::fs;
use std::path::PathBuf;

use crv_bench::z3_oracle::{Z3Status, core_formula_to_smt_query, run_z3_queries};
use crv_cli::schema::{CoreFormulaSpec, parse_core_trace_str};
use crv_core::{CoreFormula, compile_lra, eval_plan};
use crv_smt_baseline::{IncrementalZ3Monitor, Z3BaselineConfig, Z3Logic, Z3Mode};
use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct ManifestFile {
    policies: Vec<ManifestPolicy>,
}

#[derive(Debug, Deserialize)]
struct ManifestPolicy {
    id: String,
    engine: String,
    policy_path: String,
    micro_traces: Vec<ManifestTrace>,
}

#[derive(Debug, Deserialize)]
struct ManifestTrace {
    trace_path: String,
    expected_verdicts: Option<Vec<bool>>,
}

fn bench_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir.join("../../../benchmarks")
}

fn has_nested_or_negated_quantifier(f: &CoreFormula) -> bool {
    fn has_ex_r(f: &CoreFormula) -> bool {
        match f {
            CoreFormula::ExR(_) => true,
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => false,
            CoreFormula::Neg(p)
            | CoreFormula::Prev(_, p)
            | CoreFormula::Once(_, p)
            | CoreFormula::Next(_, p)
            | CoreFormula::Eventually(_, p)
            | CoreFormula::ExAdom(p) => has_ex_r(p),
            CoreFormula::Conj(p, q)
            | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q)
            | CoreFormula::Until(_, p, q) => has_ex_r(p) || has_ex_r(q),
        }
    }
    fn has_neg_or_temp(f: &CoreFormula) -> bool {
        match f {
            CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => false,
            CoreFormula::Neg(_)
            | CoreFormula::Prev(_, _)
            | CoreFormula::Once(_, _)
            | CoreFormula::Since(_, _, _)
            | CoreFormula::Next(_, _)
            | CoreFormula::Eventually(_, _)
            | CoreFormula::Until(_, _, _) => true,
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                has_neg_or_temp(p) || has_neg_or_temp(q)
            }
            CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => has_neg_or_temp(p),
        }
    }
    match f {
        CoreFormula::ExR(inner) => has_ex_r(inner) || has_neg_or_temp(inner),
        other => has_ex_r(other),
    }
}

#[test]
fn three_way_parity_across_all_core_manifest_policies() {
    let root = bench_root();
    let manifest_path = root.join("policies/manifest.json");
    let raw = fs::read_to_string(&manifest_path).expect("read manifest.json");
    let manifest: ManifestFile = serde_json::from_str(&raw).expect("parse manifest.json");

    let mut total_points = 0usize;
    let mut parity_mismatch = 0usize;

    for pol in manifest.policies.iter().filter(|p| p.engine == "core") {
        let p_raw = fs::read_to_string(root.join(&pol.policy_path)).expect("read policy");
        let spec: CoreFormulaSpec = serde_json::from_str(&p_raw).expect("parse policy");
        let formula = spec.to_core_formula().expect("convert policy");
        let plan = compile_lra(&formula).expect("compile_lra");

        let mode = if has_nested_or_negated_quantifier(&formula) {
            Z3Mode::IncQe
        } else {
            Z3Mode::IncQf
        };
        let cfg = Z3BaselineConfig {
            mode,
            logic: if mode == Z3Mode::IncQf {
                Z3Logic::QfLra
            } else {
                Z3Logic::Lra
            },
            rebuild_factor: 2,
            min_rebuild_cap: 4,
            timeout_ms: 2000,
        };

        for tr in &pol.micro_traces {
            let t_raw = fs::read_to_string(root.join(&tr.trace_path)).expect("read trace");
            let trace = parse_core_trace_str(&t_raw).expect("parse trace");

            let queries: Vec<_> = (0..trace.ts().len())
                .map(|i| core_formula_to_smt_query(&formula, &trace, i, &[]))
                .collect::<Result<Vec<_>, _>>()
                .expect("core_formula_to_smt_query");
            let oracle = run_z3_queries(&queries, 2000).expect("z3_oracle");

            let mut monitor = IncrementalZ3Monitor::new(cfg);
            let mut qe_monitor = IncrementalZ3Monitor::new(Z3BaselineConfig {
                mode: Z3Mode::IncQe,
                logic: Z3Logic::Lra,
                rebuild_factor: 2,
                min_rebuild_cap: 4,
                timeout_ms: 2000,
            });

            for i in 0..trace.ts().len() {
                let core_v = eval_plan(&plan, &trace, i, &[]);
                let inc_v = monitor.step_core_at(&formula, &trace, i, &[]).as_bool();
                let qe_v = qe_monitor.step_core_at(&formula, &trace, i, &[]).as_bool();
                let oracle_v = match oracle[i] {
                    Z3Status::Sat => Some(true),
                    Z3Status::Unsat => Some(false),
                    Z3Status::Unknown | Z3Status::Timeout => None,
                };

                total_points += 1;
                if inc_v != Some(core_v) || qe_v != Some(core_v) || oracle_v != Some(core_v) {
                    parity_mismatch += 1;
                    eprintln!(
                        "MISMATCH {} / {} @ {i}: core={core_v} inc={inc_v:?} qe={qe_v:?} oracle={oracle_v:?}",
                        pol.id, tr.trace_path
                    );
                }
                if let Some(exp) = &tr.expected_verdicts {
                    assert_eq!(core_v, exp[i], "expected_verdicts mismatch for {}", pol.id);
                }
            }
        }
    }

    assert!(total_points > 0, "expected non-zero micro parity points");
    assert_eq!(parity_mismatch, 0, "3-way parity mismatch detected");
}
