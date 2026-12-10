#![forbid(unsafe_code)]

use std::fs;
use std::time::Instant;

use crv_bench::z3_oracle::{Z3Status, run_z3_queries, translate_formula_smt};
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Interval, Poly, RightBound, Snapshot,
};
use crv_smt_baseline::ast_bridge::{core_formula_to_z3_ast, int_formula_to_z3_ast};
use crv_smt_baseline::paper_eval::{count_online_vs_ref_and_z3, count_z3_parity_mismatches};
use crv_smt_baseline::suite2::{
    IntFormulaSpec, IntPolySpec, LiaPolicyFileSpec, Suite2Logic, int_formula_smt_batch,
    parse_int_formula_spec_iter, parse_int_trace_str, parse_lia_policy_file_iter,
    run_suite2_parity, run_z3_lia_raw_assertions, try_int_formula_smt,
};
use crv_smt_baseline::StepVerdict;
use z3::{SatResult, Solver};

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
fn round16_major1_smtlib_backslash_string_no_capture_real_and_int() {
    let real_trace =
        IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");
    let int_trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
            .expect("int_trace");

    // 1. LRA: `(let ((unused "\")) z_0)` must NOT swallow `z_0`, so `(= z_0 1.0) ∧ smt` is Unsat
    let f_real = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(1),
        rhs: Poly::constant(ExactRat::zero()),
    })));
    let mut d = 0usize;
    let smt_real = translate_formula_smt(
        &f_real,
        &real_trace,
        0,
        &[r#"(let ((unused "\")) z_0)"#.to_string()],
        &mut d,
    )
    .expect("translate_formula_smt");
    assert!(!smt_real.contains("((z_0 Real))"));
    let st = run_z3_queries(
        &[crv_bench::z3_oracle::SmtQuery {
            skolem_vars: vec!["z_0".to_string()],
            assertion: format!("(and (= z_0 1.0) {smt_real})"),
        }],
        5000,
    )
    .expect("run_z3_queries");
    assert_eq!(st, vec![Z3Status::Unsat]);

    // 2. LIA: `(let ((unused "\")) iz_0)` must NOT swallow `iz_0`, so `iz_0 = 1 ∧ smt` is false
    let f_int = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::var(1),
        rhs: IntPoly::constant(ExactInt::zero()),
    })));
    let smt_int = try_int_formula_smt(
        &f_int,
        &int_trace,
        0,
        &[r#"(let ((unused "\")) iz_0)"#.to_string()],
    )
    .expect("try_int_formula_smt");
    assert!(!smt_int.contains("((iz_0 Int))"));
    let check_lia = format!("(exists ((iz_0 Int)) (and (= iz_0 1) {smt_int}))");
    assert_eq!(
        run_z3_lia_raw_assertions(&[check_lia], 5000).expect("run_z3_lia_raw_assertions"),
        vec![false]
    );
}

#[test]
fn round16_major2_deep_int_formula_spec_write_json_and_guarded_serde_serialize() {
    run_on_2mib_stack("r16_major2_serialize_guard", || {
        let leaf = IntFormulaSpec::IntCmp {
            poly: IntPolySpec {
                constant: "0".to_string(),
                terms: Vec::new(),
            },
            cmp: "eq".to_string(),
        };

        // Shallow depth (<= 64) continues to serialize with serde_json identically to write_json
        let mut shallow = leaf.clone();
        for _ in 0..8 {
            shallow = IntFormulaSpec::Neg {
                sub: Box::new(shallow),
            };
        }
        let via_serde = serde_json::to_string(&shallow).expect("shallow serde serialize");
        let via_iter = shallow.to_json_string();
        assert_eq!(via_serde, via_iter);

        // Deep 32,768 formula on 2 MiB stack: serde_json::to_writer cleanly fails with Err (no SIGABRT)
        // while write_json & to_json_string succeed and round-trip cleanly through parse_int_formula_spec_iter
        let mut deep_spec = leaf;
        for _ in 0..DEEP_CHAIN {
            deep_spec = IntFormulaSpec::Neg {
                sub: Box::new(deep_spec),
            };
        }
        let err = serde_json::to_writer(std::io::sink(), &deep_spec)
            .expect_err("deep IntFormulaSpec must reject recursive serde::Serialize cleanly");
        assert!(
            err.to_string().contains("write_json"),
            "unexpected serde error: {err}"
        );

        let deep_policy = LiaPolicyFileSpec {
            logic: "LIA".to_string(),
            formula: deep_spec,
        };
        assert!(serde_json::to_writer(std::io::sink(), &deep_policy).is_err());

        deep_policy
            .formula
            .write_json(&mut std::io::sink())
            .expect("write_json on deep 32768 IntFormulaSpec");
        let json_str = deep_policy.to_json_string();
        let round_trip =
            parse_lia_policy_file_iter(&json_str).expect("parse_lia_policy_file_iter round trip");
        assert_eq!(round_trip.logic, "LIA");
        let _ = round_trip
            .formula
            .to_int_formula()
            .expect("round-trip to_int_formula");

        let spec_round_trip =
            parse_int_formula_spec_iter(&round_trip.formula.to_json_string()).expect("spec rt");
        let _ = spec_round_trip.to_int_formula().expect("spec rt formula");
    });
}

#[test]
fn round16_minor3_4000_once_linear_and_ast_bridge_window_parity() {
    run_on_2mib_stack("r16_minor3_lia_4k", || {
        // 1. 4,000-anchor IntFormula Once/Eventually/Since/Until_[0,0](0=0) in < 0.25s
        let n = 4_000usize;
        let ts: Vec<ExactRat> = (0..n).map(|k| ExactRat::from_i64(k as i64)).collect();
        let snaps = vec![IntSnapshot::new(); n];
        let trace_4k = IntIndexedTrace::try_new(ts, snaps, 0).expect("4k int trace");
        let iv0 = Interval::closed(ExactRat::zero(), ExactRat::zero());
        let zero_eq = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::constant(ExactInt::zero()),
            rhs: IntPoly::constant(ExactInt::zero()),
        });
        for formula in [
            IntFormula::Once(iv0.clone(), Box::new(zero_eq.clone())),
            IntFormula::Eventually(iv0.clone(), Box::new(zero_eq.clone())),
            IntFormula::Since(
                iv0.clone(),
                Box::new(zero_eq.clone()),
                Box::new(zero_eq.clone()),
            ),
            IntFormula::Until(iv0, Box::new(zero_eq.clone()), Box::new(zero_eq)),
        ] {
            let t0 = Instant::now();
            let batch =
                int_formula_smt_batch(&formula, &trace_4k, &[]).expect("4000 LIA temporal batch");
            let elapsed = t0.elapsed();
            assert_eq!(batch.len(), n);
            assert!(batch.iter().all(|s| s == "(= 0 0)"));
            println!("crv-smt-baseline 4,000-anchor LIA temporal batch elapsed = {elapsed:?}");
            assert!(
                elapsed.as_secs_f64() < 0.25,
                "4,000-anchor LIA temporal batch took {elapsed:?} (>= 0.25s)"
            );
        }

        // 2. Duplicate-timestamp parity in ast_bridge (LRA & LIA) & suite2 vs direct Z3 expectations
        let tie_ts: Vec<ExactRat> = [0, 5, 5, 5, 9]
            .into_iter()
            .map(ExactRat::from_i64)
            .collect();
        let core_tie =
            IndexedTrace::try_new(tie_ts.clone(), vec![Snapshot::new(); 5], 0).expect("core tie");
        let int_tie =
            IntIndexedTrace::try_new(tie_ts, vec![IntSnapshot::new(); 5], 0).expect("int tie");

        let iv_open_closed = Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(5)),
            left_open: true,
            right_open: false,
        };
        let core_f = CoreFormula::Once(
            iv_open_closed.clone(),
            Box::new(CoreFormula::Atom(ArithAtom {
                op: CmpOp::Eq,
                lhs: Poly::var(0),
                rhs: Poly::constant(ExactRat::zero()),
            })),
        );
        let core_wrapped = CoreFormula::ExR(Box::new(core_f));
        let int_f = IntFormula::Once(
            iv_open_closed,
            Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::var(0),
                rhs: IntPoly::constant(ExactInt::zero()),
            })),
        );
        let int_wrapped = IntFormula::ExZ(Box::new(int_f));

        // Expected at ts=[0, 5, 5, 5, 9] with Once_(0, 5]:
        // idx=0: empty -> false; idx=1..=3: j=0 -> true; idx=4: dt to 5 is 4 in (0,5] -> true
        let expected = [false, true, true, true, true];
        for i in 0..5 {
            let (_sk_r, ast_r) =
                core_formula_to_z3_ast(&core_wrapped, &core_tie, i, &[], false).expect("ast_r");
            let sr = Solver::new();
            sr.assert(&ast_r);
            assert_eq!(sr.check() == SatResult::Sat, expected[i]);

            let (_sk_i, ast_i) =
                int_formula_to_z3_ast(&int_wrapped, &int_tie, i, &[], false).expect("ast_i");
            let si = Solver::new();
            si.assert(&ast_i);
            assert_eq!(si.check() == SatResult::Sat, expected[i]);
        }
    });
}

#[test]
#[should_panic(expected = "must not exceed reference verdict length")]
fn round16_minor6_count_z3_parity_rejects_excess_verdicts() {
    let _ = count_z3_parity_mismatches(&[StepVerdict::Sat, StepVerdict::Unsat], &[true], false);
}

#[test]
#[should_panic(expected = "must not exceed reference verdict length")]
fn round16_minor6_count_online_vs_ref_and_z3_rejects_excess_z3_verdicts() {
    let _ = count_online_vs_ref_and_z3(
        &[true],
        &[true],
        &[StepVerdict::Sat, StepVerdict::Sat],
        false,
    );
}

#[test]
fn round16_minor7_minor8_rejects_null_relations_and_bad_or_mismatched_suite2_logic() {
    // Minor 7: `relations: null` must be rejected cleanly
    assert!(parse_int_trace_str("{\"ts\":\"0\",\"relations\":null}\n").is_err());

    // Minor 8: invalid logic enum strings & LIA file logic checks
    assert!(Suite2Logic::parse("LIR").is_err());
    assert!(Suite2Logic::parse("").is_err());
    assert_eq!(Suite2Logic::parse("lra").unwrap(), Suite2Logic::Lra);
    assert_eq!(Suite2Logic::parse("LIA").unwrap(), Suite2Logic::Lia);

    assert!(
        parse_lia_policy_file_iter(
            r#"{"logic":"LRA","formula":{"op":"IntCmp","poly":{"constant":"0","terms":[]},"cmp":"eq"}}"#
        )
        .is_err()
    );
    assert!(
        parse_lia_policy_file_iter(
            r#"{"logic":"LIR","formula":{"op":"IntCmp","poly":{"constant":"0","terms":[]},"cmp":"eq"}}"#
        )
        .is_err()
    );

    // run_suite2_parity rejects invalid manifest logic (`LIR`) and manifest/policy logic mismatches
    let base = std::env::temp_dir().join(format!(
        "crv_round16_minor8_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(&base).unwrap();

    let lra_pol = base.join("lra.json");
    let lia_pol = base.join("lia.json");
    let tr_file = base.join("trace.jsonl");
    fs::write(
        &lra_pol,
        r#"{"kind":"atom","op":"eq","lhs":{"kind":"const","value":0},"rhs":{"kind":"const","value":0}}"#,
    )
    .unwrap();
    fs::write(
        &lia_pol,
        r#"{"logic":"LIA","formula":{"op":"IntCmp","poly":{"constant":"0","terms":[]},"cmp":"eq"}}"#,
    )
    .unwrap();
    fs::write(&tr_file, "{\"ts\":\"0\"}\n").unwrap();

    for (tag, logic, ppath) in [
        ("bad_lir", "LIR", &lra_pol),
        ("lra_pointing_to_lia", "LRA", &lia_pol),
        ("lia_pointing_to_lra", "LIA", &lra_pol),
    ] {
        let mpath = base.join(format!("m_{tag}.json"));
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
          "name": "t",
          "trace_file": "{}",
          "expected_verdicts": [true]
        }}
      ]
    }}
  ]
}}"#,
            ppath.display(),
            tr_file.display()
        );
        fs::write(&mpath, manifest_json).unwrap();
        assert!(
            run_suite2_parity(&mpath).is_err(),
            "expected run_suite2_parity to reject `{tag}`"
        );
    }

    let _ = fs::remove_dir_all(&base);
}
