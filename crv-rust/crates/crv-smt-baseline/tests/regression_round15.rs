#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::fs;
use std::process::Command;
use std::time::Instant;

use crv_bench::z3_oracle::{
    collect_smtlib_tokens, core_formula_to_smt_queries_batch, parse_core_formula_spec_iter,
};
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Poly, Snapshot, compile_lia, compile_lra,
    try_eval_lia_plan_trace, try_eval_plan_trace,
};
use crv_smt_baseline::paper_eval::{
    count_bool_parity_mismatches, count_online_vs_ref_and_z3, count_z3_parity_mismatches,
};
use crv_smt_baseline::suite2::{
    int_formula_smt_batch, parse_int_formula_spec_iter, parse_int_trace_str,
    parse_lia_policy_file_iter, run_suite2_parity, run_z3_lia_raw_assertions,
    try_int_formula_smt, try_int_formula_smt_with_depth,
};
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig};

const DEEP_CHAIN: usize = 32_768;

fn run_on_2mib_stack<F: FnOnce() + Send + 'static>(name: &str, f: F) {
    std::thread::Builder::new()
        .name(name.to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(f)
        .expect("spawn 2 MiB thread")
        .join()
        .expect("2 MiB thread panicked");
}

#[test]
fn round15_r15_2_lia_capture_free_binders_and_depth_usize_max() {
    let int_trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
            .expect("int_trace");

    // `∃x. Var(1) = 0` with caller free symbol `iz_0`, `|iz_0|`, and `(+ iz_0 0)`
    let exists_outer_eq_zero = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::var(1),
        rhs: IntPoly::constant(ExactInt::zero()),
    })));
    for caller_expr in ["iz_0", "|iz_0|", "(+ iz_0 0)"] {
        let mut tokens = HashSet::new();
        collect_smtlib_tokens(caller_expr, &mut tokens);
        assert!(tokens.contains("iz_0"));

        let smt = try_int_formula_smt(&exists_outer_eq_zero, &int_trace, 0, &[caller_expr.to_string()])
            .expect("try_int_formula_smt");
        assert!(
            !smt.contains("((iz_0 Int))"),
            "binder captured caller free symbol `{caller_expr}` in `{smt}`"
        );
        let check_assertion = format!("(exists ((iz_0 Int)) (and (= iz_0 1) {smt}))");
        assert_eq!(
            run_z3_lia_raw_assertions(&[check_assertion], 5000).expect("run_z3_lia"),
            vec![false]
        );
    }

    // `depth = usize::MAX`: `∃x. ∃y. y != x` must not wrap/collide and must return true (Sat)
    let ne_vars = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Atom(
        IntArithAtom::Cmp {
            op: CmpOp::Ne,
            lhs: IntPoly::var(0),
            rhs: IntPoly::var(1),
        },
    )))));
    let mut d = usize::MAX;
    let smt = try_int_formula_smt_with_depth(&ne_vars, &int_trace, 0, &[], &mut d)
        .expect("try_int_formula_smt_with_depth usize::MAX");
    assert_eq!(d, usize::MAX);
    assert!(smt.contains("iz_18446744073709551615"));
    assert!(smt.contains("iz_18446744073709551616"));
    assert_eq!(
        run_z3_lia_raw_assertions(&[smt], 5000).expect("run_z3_lia usize::MAX"),
        vec![true]
    );
}

#[test]
fn round15_minor1_minor2_streaming_and_8000_anchor_batch_parity() {
    run_on_2mib_stack("r15_baseline_minor1_minor2", || {
        let int_trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                .expect("int_trace");

        // Minor 1: `¬(∃x^32768 (0 = 0))` for IntFormula streamed into single buffer < 0.1s on 2 MiB stack
        let mut int_nested_ex = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::constant(ExactInt::zero()),
            rhs: IntPoly::constant(ExactInt::zero()),
        });
        for _ in 0..DEEP_CHAIN {
            int_nested_ex = IntFormula::ExZ(Box::new(int_nested_ex));
        }
        let int_neg_nested_ex = IntFormula::Neg(Box::new(int_nested_ex));
        let t0 = Instant::now();
        let smt = try_int_formula_smt(&int_neg_nested_ex, &int_trace, 0, &[])
            .expect("int ¬(∃x^32768 (0=0))");
        let elapsed = t0.elapsed();
        println!("crv-smt-baseline LIA ¬(∃x^{DEEP_CHAIN} (0=0)) elapsed = {elapsed:?}");
        assert!(smt.starts_with("(not (exists (("));
        assert!(
            elapsed.as_secs_f64() < 0.1,
            "LIA ¬(∃x^{DEEP_CHAIN} (0 = 0)) took {elapsed:?} (>= 0.1s)"
        );

        // Minor 2: 8,000-anchor batch translation & plan eval < 0.5s
        let n = 8_000usize;
        let ts: Vec<ExactRat> = (0..n).map(|k| ExactRat::from_i64(k as i64)).collect();
        let core_snaps: Vec<Snapshot> = (0..n).map(|_| Snapshot::new()).collect();
        let int_snaps: Vec<IntSnapshot> = (0..n).map(|_| IntSnapshot::new()).collect();
        let big_core_trace = IndexedTrace::try_new(ts.clone(), core_snaps, 0).expect("core trace");
        let big_int_trace = IntIndexedTrace::try_new(ts, int_snaps, 0).expect("int trace");

        let core_eq = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::constant(ExactRat::zero()),
            rhs: Poly::constant(ExactRat::zero()),
        });
        let int_eq = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::constant(ExactInt::zero()),
            rhs: IntPoly::constant(ExactInt::zero()),
        });
        let lra_plan = compile_lra(&core_eq).expect("compile_lra");
        let lia_plan = compile_lia(&int_eq).expect("compile_lia");

        let t1 = Instant::now();
        let q_batch = core_formula_to_smt_queries_batch(&core_eq, &big_core_trace, &[])
            .expect("8000 core batch");
        let i_batch = int_formula_smt_batch(&int_eq, &big_int_trace, &[]).expect("8000 int batch");
        let core_vs = try_eval_plan_trace(&lra_plan, &big_core_trace, &[]).expect("core trace");
        let lia_vs = try_eval_lia_plan_trace(&lia_plan, &big_int_trace, &[]).expect("lia trace");
        let elapsed_batch = t1.elapsed();
        println!("crv-smt-baseline 8,000-anchor LRA+LIA batch translation+eval elapsed = {elapsed_batch:?}");
        assert_eq!(q_batch.len(), n);
        assert_eq!(i_batch.len(), n);
        assert_eq!(core_vs, vec![true; n]);
        assert_eq!(lia_vs, vec![true; n]);
        assert!(
            elapsed_batch.as_secs_f64() < 0.5,
            "8000-anchor batch took {elapsed_batch:?} (>= 0.5s)"
        );

        // Verify IncrementalZ3Monitor::{try_eval_core_trace, try_eval_int_trace} parity & error rejection
        let small_n = 25usize;
        let sts: Vec<ExactRat> = (0..small_n).map(|k| ExactRat::from_i64(k as i64)).collect();
        let sc_trace =
            IndexedTrace::try_new(sts.clone(), vec![Snapshot::new(); small_n], 0).expect("sc");
        let si_trace =
            IntIndexedTrace::try_new(sts, vec![IntSnapshot::new(); small_n], 0).expect("si");

        let mut cmon = IncrementalZ3Monitor::new(Z3BaselineConfig::qf_lra());
        let c_verdicts = cmon
            .try_eval_core_trace(&core_eq, &sc_trace, &[])
            .expect("try_eval_core_trace");
        assert_eq!(c_verdicts, vec![StepVerdict::Sat; small_n]);

        let mut imon = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_lia());
        let i_verdicts = imon
            .try_eval_int_trace(&int_eq, &si_trace, &[])
            .expect("try_eval_int_trace");
        assert_eq!(i_verdicts, vec![StepVerdict::Sat; small_n]);

        // Pre-validation failure in try_eval_core_trace/int_trace must not mutate state
        let mut clean_cmon = IncrementalZ3Monitor::new(Z3BaselineConfig::qf_lra());
        let bad_core_oob = CoreFormula::Tp(0);
        assert!(clean_cmon.try_eval_core_trace(&bad_core_oob, &sc_trace, &[]).is_err());
        assert_eq!(clean_cmon.next_event_id(), 0);

        let mut clean_imon = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_lia());
        let bad_int_oob = IntFormula::Tp(0);
        assert!(clean_imon.try_eval_int_trace(&bad_int_oob, &si_trace, &[]).is_err());
        assert_eq!(clean_imon.next_event_id(), 0);
    });
}

#[test]
fn round15_minor3_minor4_duplicate_keys_and_float_rejection() {
    // Minor 3: reject `0.5` numeric constant in CoreFormulaSpec
    let float_json = r#"{"kind":"atom","op":"eq","lhs":{"kind":"const","value":0.5},"rhs":{"kind":"const","value":0}}"#;
    assert!(parse_core_formula_spec_iter(float_json).is_err());

    // Minor 4: reject duplicate JSON keys across CoreFormulaSpec, IntFormulaSpec, LiaPolicyFileSpec, and LIA JSONL trace
    assert!(parse_core_formula_spec_iter(r#"{"kind":"tp","var":0,"var":1}"#).is_err());
    assert!(parse_int_formula_spec_iter(r#"{"op":"Tp","var":0,"var":1}"#).is_err());
    assert!(
        parse_lia_policy_file_iter(
            r#"{"logic":"LIA","logic":"LRA","formula":{"op":"Tp","var":0}}"#
        )
        .is_err()
    );
    assert!(parse_int_trace_str("{\"ts\":\"0\",\"ts\":\"1\"}\n").is_err());
    assert!(
        parse_int_trace_str("{\"ts\":\"0\",\"relations\":{\"R\":[[\"1\"]],\"R\":[[\"2\"]]}}\n")
            .is_err()
    );
    let ok_lia = parse_int_trace_str("{\"ts\":\"0\",\"relations\":{\"R\":[[\"1\"]]}}\n{\"ts\":\"1\"}\n")
        .expect("valid int trace");
    assert_eq!(ok_lia.ts().len(), 2);
}

#[test]
fn round15_minor5_rejects_mismatched_expected_verdicts_length_in_suite2_and_parity() {
    let base = std::env::temp_dir().join(format!(
        "crv_round15_minor5_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(&base).unwrap();

    let pol_path = base.join("pol.json");
    let lia_pol_path = base.join("lia_pol.json");
    let tr_path = base.join("trace.jsonl");

    fs::write(
        &pol_path,
        r#"{"kind":"atom","op":"eq","lhs":{"kind":"const","value":0},"rhs":{"kind":"const","value":0}}"#,
    )
    .unwrap();
    fs::write(
        &lia_pol_path,
        r#"{"logic":"LIA","formula":{"op":"IntCmp","poly":{"constant":"0","terms":[]},"cmp":"eq"}}"#,
    )
    .unwrap();
    // 3-event trace
    fs::write(&tr_path, "{\"ts\":\"0\"}\n{\"ts\":\"1\"}\n{\"ts\":\"2\"}\n").unwrap();

    for (tag, logic, ppath, bad_exp) in [
        ("lra_empty", "LRA", &pol_path, "[]"),
        ("lra_short", "LRA", &pol_path, "[true, false]"),
        ("lia_empty", "LIA", &lia_pol_path, "[]"),
        ("lia_short", "LIA", &lia_pol_path, "[true, false]"),
    ] {
        let mpath = base.join(format!("suite2_manifest_{tag}.json"));
        let manifest_json = format!(
            r#"{{
  "policies": [
    {{
      "id": "P_{tag}",
      "name": "{tag}",
      "logic": "{logic}",
      "policy_file": "{}",
      "traces": [
        {{
          "name": "t_{tag}",
          "trace_file": "{}",
          "expected_verdicts": {bad_exp}
        }}
      ]
    }}
  ]
}}"#,
            ppath.display(),
            tr_path.display()
        );
        fs::write(&mpath, manifest_json).unwrap();
        let err = run_suite2_parity(&mpath)
            .expect_err(&format!("expected run_suite2_parity to reject {tag} ({bad_exp})"));
        assert!(
            err.contains("length mismatch"),
            "unexpected error for {tag}: {err}"
        );
    }

    // Also test `crv-smt-baseline parity` CLI rejects mismatched `expected_verdicts` (`[]` / `[true, false]`)
    let bin = env!("CARGO_BIN_EXE_crv-smt-baseline");
    for (tag, bad_exp) in [("cli_empty", "[]"), ("cli_short", "[true, false]")] {
        let pol_dir = base.join(format!("cli_{tag}"));
        let policies_sub = pol_dir.join("policies");
        fs::create_dir_all(&policies_sub).unwrap();
        let cli_mpath = policies_sub.join("manifest.json");
        let manifest_json = format!(
            r#"{{
  "policies": [
    {{
      "id": "P_CLI",
      "engine": "core",
      "policy_path": "{}",
      "micro_traces": [
        {{
          "trace_path": "{}",
          "expected_verdicts": {bad_exp}
        }}
      ]
    }}
  ]
}}"#,
            pol_path.display(),
            tr_path.display()
        );
        fs::write(&cli_mpath, manifest_json).unwrap();
        let out = Command::new(bin)
            .args(["parity", "--manifest", cli_mpath.to_str().unwrap()])
            .output()
            .expect("spawn parity CLI");
        assert!(
            !out.status.success(),
            "expected parity CLI to fail on mismatched {tag} ({bad_exp})"
        );
    }

    // Check `count_z3_parity_mismatches` retains prefix semantics cleanly when truncated (`z3_complete = false`),
    // while flagging missing verdicts on non-truncated runs (`z3_complete = true`).
    assert_eq!(
        count_z3_parity_mismatches(&[StepVerdict::Sat], &[true, false, true], false),
        0
    );
    assert_eq!(
        count_z3_parity_mismatches(&[StepVerdict::Sat], &[true, true], true),
        1
    );

    let _ = fs::remove_dir_all(&base);
}

#[test]
#[should_panic(expected = "must match reference verdict length")]
fn round15_minor5_count_bool_parity_panics_on_length_mismatch() {
    let _ = count_bool_parity_mismatches(&[true, false], &[true]);
}

#[test]
#[should_panic(expected = "must match reference verdict length")]
fn round15_minor5_count_online_vs_ref_panics_on_length_mismatch() {
    let _ = count_online_vs_ref_and_z3(&[true, false], &[true], &[StepVerdict::Sat], true);
}
