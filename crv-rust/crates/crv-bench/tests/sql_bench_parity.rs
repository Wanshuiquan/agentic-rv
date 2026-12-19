#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use crv_bench::claim12::{load_core_formula, load_core_trace};
use crv_bench::provenance::{collect_provenance, discover_workspace_root, write_csv_with_provenance};
use crv_cli::schema::{parse_core_formula_str, parse_core_trace_str};
use crv_core::iter_json::IterJsonValue;
use crv_core::{compile_lra, compile_nra, try_eval_nra_plan_trace, try_eval_plan_trace};
use crv_parallel::compile_online_lra;
use crv_sql::{DuckDbEngine, DuckDbRealStreamMonitor, SqlPlanMode, compile_real, lra_sql};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "crv_sql_bench_{tag}_{}_{}",
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn sql_suite2_suite3_and_core_error_parity() {
    let root = discover_workspace_root();
    let mut engine = DuckDbEngine::new_in_memory(1).expect("duckdb in-memory");

    // Suite II LRA policies (Reference == Optimized == crv-core == expected)
    for (pol_rel, tr_rel, exp) in [
        (
            "benchmarks/policies/suite2/q_fx_slippage.json",
            "benchmarks/traces/suite2/q_fx_stale_violation.jsonl",
            vec![true, true, false, true],
        ),
        (
            "benchmarks/policies/suite2/q_cross_since.json",
            "benchmarks/traces/suite2/q_cross_split_trap.jsonl",
            vec![true, true, false],
        ),
        (
            "benchmarks/policies/suite2/q_calib_drift.json",
            "benchmarks/traces/suite2/q_calib_violation.jsonl",
            vec![true, false, true],
        ),
    ] {
        let f_raw = fs::read_to_string(root.join(pol_rel)).unwrap();
        let f = parse_core_formula_str(&f_raw).unwrap().to_core_formula().unwrap();
        let tr = load_core_trace(&root.join(tr_rel)).unwrap();
        let plan = compile_lra(&f).unwrap();
        let prog = compile_real(&f, &[]).unwrap().expect("compile_real Some");
        let v_core = try_eval_plan_trace(&plan, &tr, &[]).unwrap();
        let (v_ref, _) = engine.eval_real_trace(&prog, &tr, SqlPlanMode::Reference).unwrap();
        let (v_opt, _) = engine.eval_real_trace(&prog, &tr, SqlPlanMode::Optimized).unwrap();
        assert_eq!(v_core, exp, "{pol_rel}");
        assert_eq!(v_ref, exp, "{pol_rel} ref");
        assert_eq!(v_opt, exp, "{pol_rel} opt");
    }

    // Suite III NRA sanity (Q-ENERGY, Q-CIRCLE)
    for (pol_rel, tr_rel, exp) in [
        (
            "benchmarks/policies/suite3_nra/q_energy.json",
            "benchmarks/traces/suite3_nra/q_energy_violation.jsonl",
            vec![true, false, true],
        ),
        (
            "benchmarks/policies/suite3_nra/q_circle.json",
            "benchmarks/traces/suite3_nra/q_circle_violation.jsonl",
            vec![true, false, true],
        ),
    ] {
        let f_raw = fs::read_to_string(root.join(pol_rel)).unwrap();
        let f = parse_core_formula_str(&f_raw).unwrap().to_core_formula().unwrap();
        let tr = load_core_trace(&root.join(tr_rel)).unwrap();
        let plan = compile_nra(&f).unwrap();
        let prog = compile_real(&f, &[]).unwrap().expect("compile_real Some");
        let v_core = try_eval_nra_plan_trace(&plan, &tr, &[]).unwrap();
        let (v_ref, _) = engine.eval_real_trace(&prog, &tr, SqlPlanMode::Reference).unwrap();
        let (v_opt, _) = engine.eval_real_trace(&prog, &tr, SqlPlanMode::Optimized).unwrap();
        assert_eq!(v_core, exp, "{pol_rel}");
        assert_eq!(v_ref, exp, "{pol_rel} ref");
        assert_eq!(v_opt, exp, "{pol_rel} opt");
    }

    // P2.4b malformed interval must be rejected; P2.4a routes to NRA.
    let p24b = load_core_formula(&root.join("benchmarks/policies/p2_4b_err_malformed_interval.json")).unwrap();
    assert!(!matches!(compile_real(&p24b, &[]), Ok(Some(_))));
    assert!(lra_sql(false, &p24b, &[]).is_err());

    let p24a = load_core_formula(&root.join("benchmarks/policies/p2_4a_err_non_affine.json")).unwrap();
    let p24a_prog = compile_real(&p24a, &[]).unwrap().expect("p24a nraSQL");
    assert_eq!(p24a_prog.backend_kind(), "nra");
}

#[test]
fn sql_streaming_prefix_and_count_distinct_smoke() {
    let root = discover_workspace_root();
    let f_raw = fs::read_to_string(root.join("benchmarks/policies/suite2/q_calib_drift.json")).unwrap();
    let f = parse_core_formula_str(&f_raw).unwrap().to_core_formula().unwrap();
    let full_raw = fs::read_to_string(root.join("benchmarks/traces/suite2_scale/q_calib_10k.jsonl")).unwrap();
    let prefix_raw: String = full_raw.lines().take(64).map(|l| format!("{l}\n")).collect();
    let tr = parse_core_trace_str(&prefix_raw).unwrap();

    let mut onl = compile_online_lra(&f).unwrap();
    let pairs: Vec<_> = tr
        .ts()
        .iter()
        .zip(tr.snapshots().iter())
        .map(|(t, s)| (t.clone(), s.clone()))
        .collect();
    let ref_v: Vec<bool> = pairs
        .iter()
        .map(|(t, s)| onl.step(t.clone(), s.clone()).unwrap())
        .collect();

    let prog = compile_real(&f, &[]).unwrap().expect("Q-CALIB prog");
    let mut smon = DuckDbRealStreamMonitor::try_new(prog, 1).unwrap();
    let mut got_v = Vec::new();
    for chunk in pairs.chunks(8) {
        let (bv, _) = smon.step_batch(chunk).unwrap();
        got_v.extend(bv);
    }
    assert_eq!(got_v, ref_v);

    // COUNT(DISTINCT) FILTER OVER smoke check
    let engine = DuckDbEngine::new_in_memory(1).unwrap();
    engine
        .exec_sql("CREATE TABLE ev (ts BIGINT, id BIGINT, uid VARCHAR, ok BOOLEAN);")
        .unwrap();
    engine
        .append_rows_ts_id_str_bool(
            "ev",
            &[
                (1, 0, "u0", true),
                (2, 1, "u0", true),
                (3, 2, "u1", true),
                (4, 3, "__READ__", false),
            ],
        )
        .unwrap();
    let hits = engine
        .query_bools(
            "SELECT is_hit FROM (SELECT id, uid, (COUNT(DISTINCT uid) FILTER (WHERE ok) OVER (ORDER BY ts ASC RANGE BETWEEN 10 PRECEDING AND CURRENT ROW) >= 2) AS is_hit FROM ev) WHERE uid = '__READ__' ORDER BY id ASC",
        )
        .unwrap();
    assert_eq!(hits, vec![true]);
}

#[test]
fn sql_duckdb_compare_artifacts_have_provenance_and_zero_mismatches() {
    let root = discover_workspace_root();
    let out_dir = root.join("benchmarks/results/sql_duckdb_compare");
    let tmp = TempDirGuard::new("prov_csv");
    let prov = collect_provenance(&root, "pilot", 7, vec!["smoke".to_string()]);
    let sample_csv = tmp.path().join("sample.csv");
    write_csv_with_provenance(&sample_csv, &prov, &["a", "b"], &[vec!["1".into(), "2".into()]])
        .unwrap();
    assert!(fs::read_to_string(&sample_csv).unwrap().starts_with("# provenance: "));

    if out_dir.join("summary.json").is_file() {
        for csv_name in [
            "sql_correctness_parity.csv",
            "sql_plan_ablation.csv",
            "sql_scale_batch_vs_rust.csv",
            "sql_streaming_microbatch.csv",
            "sql_dogwood_ablation.csv",
        ] {
            let text = fs::read_to_string(out_dir.join(csv_name)).expect("csv present");
            assert!(
                text.starts_with("# provenance: "),
                "{csv_name} missing provenance header"
            );
        }
        let sum_raw = fs::read_to_string(out_dir.join("summary.json")).unwrap();
        let sum = IterJsonValue::parse_unique(&sum_raw, "summary.json").unwrap();
        assert_eq!(sum.get("total_mismatches").and_then(IterJsonValue::as_i64), Some(0));
        assert_eq!(sum.get("all_passed").and_then(IterJsonValue::as_bool), Some(true));
        assert!(out_dir.join("REPORT.md").is_file());
    }
}
