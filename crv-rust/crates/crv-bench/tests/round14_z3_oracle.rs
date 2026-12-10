#![forbid(unsafe_code)]

use std::time::Instant;

use crv_bench::claim12::{
    eval_core_report_matches_expected, eval_core_report_matches_with_fallback,
    eval_dogwood_report_matches_expected, eval_temporal_verdict_matches, parse_manifest_file_iter,
};
use crv_bench::z3_oracle::{
    SmtQuery, Z3Status, collect_smtlib_tokens, core_formula_to_smt_queries_batch,
    core_formula_to_smt_query, future_window_index_range, parse_core_formula_spec_iter,
    past_window_index_range, poly_to_smt, run_z3_queries, translate_formula_smt,
};
use crv_core::iter_json::IterJsonValue;
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactRat, IndexedTrace, Interval, Poly, RightBound, Snapshot,
    compile_lra, try_eval_plan_trace,
};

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

fn iv_zero_zero() -> Interval {
    Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::zero()),
        left_open: false,
        right_open: false,
    }
}

fn atom_zero_eq_zero() -> CoreFormula {
    CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    })
}

fn build_deep_core_spec_json(depth: usize) -> String {
    let prefix = "{\"kind\":\"neg\",\"inner\":".repeat(depth);
    let leaf = "{\"kind\":\"atom\",\"op\":\"eq\",\"lhs\":{\"kind\":\"const\",\"value\":0},\"rhs\":{\"kind\":\"const\",\"value\":0}}";
    let suffix = "}".repeat(depth);
    let mut s = String::with_capacity(prefix.len() + leaf.len() + suffix.len());
    s.push_str(&prefix);
    s.push_str(leaf);
    s.push_str(&suffix);
    s
}

#[test]
fn z3_oracle_deep_chains_and_json_on_2mib_stack() {
    run_on_2mib_stack("z3_oracle_deep_chains", || {
        let trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");
        let iv = iv_zero_zero();
        let zero_eq = atom_zero_eq_zero();

        // 1. Neg^32768(Prev_[0,0](0 = 0)) -> collapsed assertion == "false" -> Unsat
        let mut neg_even = CoreFormula::Prev(iv.clone(), Box::new(zero_eq.clone()));
        for _ in 0..DEEP_CHAIN {
            neg_even = CoreFormula::Neg(Box::new(neg_even));
        }
        let q_even = core_formula_to_smt_query(&neg_even, &trace, 0, &[]).expect("neg_even");
        assert_eq!(q_even.assertion, "false");

        // Neg^32767(Prev_[0,0](0 = 0)) -> "(not false)" -> Sat
        let mut neg_odd = CoreFormula::Prev(iv.clone(), Box::new(zero_eq.clone()));
        for _ in 0..(DEEP_CHAIN - 1) {
            neg_odd = CoreFormula::Neg(Box::new(neg_odd));
        }
        let q_odd = core_formula_to_smt_query(&neg_odd, &trace, 0, &[]).expect("neg_odd");
        assert_eq!(q_odd.assertion, "(not false)");

        let statuses = run_z3_queries(&[q_even, q_odd], 5000).expect("run_z3_queries neg");
        assert_eq!(statuses, vec![Z3Status::Unsat, Z3Status::Sat]);

        // 2. ExR^32768(0 = 0) in strict O(k) linear time (sub-second even in debug)
        let mut ex_deep = zero_eq.clone();
        for _ in 0..DEEP_CHAIN {
            ex_deep = CoreFormula::ExR(Box::new(ex_deep));
        }
        let t0 = Instant::now();
        let q_ex = core_formula_to_smt_query(&ex_deep, &trace, 0, &[]).expect("ex_deep");
        let elapsed = t0.elapsed();
        assert_eq!(q_ex.skolem_vars.len(), DEEP_CHAIN);
        assert!(
            elapsed.as_secs_f64() < 1.0,
            "ExR^{DEEP_CHAIN} took too long: {elapsed:?}"
        );

        // 3. Deep Conj^32768 / Disj^32768 / Add^32768
        let mut add_poly = Poly::constant(ExactRat::zero());
        for _ in 0..DEEP_CHAIN {
            add_poly = Poly::Add(Box::new(add_poly), Box::new(Poly::constant(ExactRat::zero())));
        }
        let deep_add_atom = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: add_poly,
            rhs: Poly::constant(ExactRat::zero()),
        });
        let q_add = core_formula_to_smt_query(&deep_add_atom, &trace, 0, &[]).expect("deep add");
        assert_eq!(
            run_z3_queries(&[q_add], 5000).expect("run_z3_queries add"),
            vec![Z3Status::Sat]
        );

        let mut deep_conj = zero_eq.clone();
        let mut deep_disj = zero_eq.clone();
        for _ in 1..DEEP_CHAIN {
            deep_conj = CoreFormula::Conj(Box::new(deep_conj), Box::new(zero_eq.clone()));
            deep_disj = CoreFormula::Disj(Box::new(deep_disj), Box::new(zero_eq.clone()));
        }
        let q_conj = core_formula_to_smt_query(&deep_conj, &trace, 0, &[]).expect("deep conj");
        let q_disj = core_formula_to_smt_query(&deep_disj, &trace, 0, &[]).expect("deep disj");
        assert_eq!(
            run_z3_queries(&[q_conj, q_disj], 5000).expect("run_z3_queries conj/disj"),
            vec![Z3Status::Sat, Z3Status::Sat]
        );

        // 4. Deep JSON CoreFormulaSpec (> 128 serde limit) decoded iteratively
        let deep_json = build_deep_core_spec_json(DEEP_CHAIN);
        let spec = parse_core_formula_spec_iter(&deep_json).expect("parse deep CoreFormulaSpec");
        let parsed_formula = spec.to_core_formula().expect("to_core_formula");
        let q_parsed = core_formula_to_smt_query(&parsed_formula, &trace, 0, &[]).expect("parsed");
        assert_eq!(
            run_z3_queries(&[q_parsed], 5000).expect("run_z3_queries parsed"),
            vec![Z3Status::Sat]
        );
    });
}

#[test]
fn z3_oracle_rejects_oob_tp_env_and_dead_branch_without_fallback() {
    run_on_2mib_stack("z3_oracle_error_checks", || {
        let trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");
        let iv = iv_zero_zero();

        // Direct poly_to_smt with empty env
        assert!(poly_to_smt(&Poly::var(1), &[]).is_err());

        // Bare Tp(1) with env=[]
        let tp1 = CoreFormula::Tp(1);
        let mut depth = 0usize;
        assert!(translate_formula_smt(&tp1, &trace, 0, &[], &mut depth).is_err());
        assert!(core_formula_to_smt_query(&tp1, &trace, 0, &[]).is_err());

        // Dead Prev branch at i=0 hiding OOB Tp(1)
        let prev_tp1 = CoreFormula::Prev(iv.clone(), Box::new(CoreFormula::Tp(1)));
        assert!(core_formula_to_smt_query(&prev_tp1, &trace, 0, &[]).is_err());

        // Deep Neg^32768(Prev_[0,0](Tp(1))) with env=[] must reject upfront cleanly
        let mut deep_bad = prev_tp1;
        for _ in 0..DEEP_CHAIN {
            deep_bad = CoreFormula::Neg(Box::new(deep_bad));
        }
        assert!(core_formula_to_smt_query(&deep_bad, &trace, 0, &[]).is_err());

        // Tp(usize::MAX) must reject cleanly with Err instead of debug overflow on 1 + usize::MAX
        let tp_max = CoreFormula::Tp(usize::MAX);
        assert!(core_formula_to_smt_query(&tp_max, &trace, 0, &[ExactRat::zero()]).is_err());

        // Out-of-bounds trace anchor and malformed rational
        assert!(core_formula_to_smt_query(&atom_zero_eq_zero(), &trace, 1, &[]).is_err());
        let bad_rat = ExactRat::Small { num: 1, den: 0 };
        assert!(core_formula_to_smt_query(&atom_zero_eq_zero(), &trace, 0, &[bad_rat]).is_err());
    });
}

#[test]
fn z3_oracle_25000_queries_no_pipe_deadlock() {
    let queries: Vec<SmtQuery> = (0..25_000)
        .map(|_| SmtQuery {
            skolem_vars: Vec::new(),
            assertion: "true".to_string(),
        })
        .collect();
    let statuses = run_z3_queries(&queries, 30_000).expect("25k run_z3_queries must not deadlock");
    assert_eq!(statuses.len(), 25_000);
    assert!(statuses.iter().all(|s| *s == Z3Status::Sat));
}

#[test]
fn round15_r15_1_claim12_manifest_deep_static_check_detail_on_2mib_stack() {
    run_on_2mib_stack("r15_1_claim12_manifest", || {
        let deep_array = format!("{}0{}", "[".repeat(DEEP_CHAIN), "]".repeat(DEEP_CHAIN));
        let manifest_json = format!(
            r#"{{
  "suite_version": "0.1.0",
  "date": "2026-12-10",
  "policies": [
    {{
      "id": "DEEP_P1",
      "family": "P1",
      "engine": "core",
      "policy_path": "policies/deep.json",
      "description": "deep static detail array",
      "expected_static_check": {{
        "past_only": true,
        "event_guarded_adom": true,
        "past_horizon": "0",
        "future_horizon": "0",
        "detail": {deep_array}
      }},
      "required_event_schema": "none",
      "pinned_oracle_classification": "core",
      "counterexample_refs": [],
      "micro_traces": []
    }}
  ],
  "negative_trace_rejections": [
    {{
      "engine": "core",
      "trace_path": "traces/micro/empty_core.json",
      "expected_error_substr": "non-empty"
    }}
  ]
}}"#
        );
        let parsed = parse_manifest_file_iter(&manifest_json)
            .expect("parse_manifest_file_iter must succeed on Array^32768(0) on 2 MiB stack");
        assert_eq!(parsed.policies.len(), 1);
        assert_eq!(
            parsed.policies[0]
                .expected_static_check
                .get("past_only")
                .and_then(|v| v.as_bool()),
            Some(true)
        );
        drop(parsed);

        // Duplicate JSON keys inside Manifest or nested expected_static_check must be rejected
        let dup_manifest = manifest_json.replacen(
            "\"past_only\": true",
            "\"past_only\": true, \"past_only\": false",
            1,
        );
        assert!(parse_manifest_file_iter(&dup_manifest).is_err());

        let dup_root = r#"{"suite_version":"0.1","suite_version":"0.2","date":"2026-12-10","policies":[],"negative_trace_rejections":[]}"#;
        assert!(parse_manifest_file_iter(dup_root).is_err());
    });
}

#[test]
fn round15_r15_2_capture_free_binders_and_depth_usize_max() {
    let trace =
        IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");

    // `∃x. Var(1) = 0` with caller free symbol named `z_0`, `|z_0|`, and compound `(+ z_0 0.0)`
    let exists_outer_eq_zero = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(1),
        rhs: Poly::constant(ExactRat::zero()),
    })));
    for caller_expr in ["z_0", "|z_0|", "(+ z_0 0.0)"] {
        let mut tokens = std::collections::HashSet::new();
        collect_smtlib_tokens(caller_expr, &mut tokens);
        assert!(tokens.contains("z_0"));

        let mut d = 0usize;
        let smt = translate_formula_smt(
            &exists_outer_eq_zero,
            &trace,
            0,
            &[caller_expr.to_string()],
            &mut d,
        )
        .expect("translate_formula_smt");
        assert!(
            !smt.contains("((z_0 Real))"),
            "binder captured caller free symbol `{caller_expr}` in `{smt}`"
        );
        let q = SmtQuery {
            skolem_vars: vec!["z_0".to_string()],
            assertion: format!("(and (= z_0 1.0) {smt})"),
        };
        assert_eq!(
            run_z3_queries(&[q], 5000).expect("run_z3_queries R15-2"),
            vec![Z3Status::Unsat]
        );
    }

    // `depth = usize::MAX`: `∃x. ∃y. y != x` must not wrap or collide and must return Sat
    let ne_vars = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Atom(
        ArithAtom {
            op: CmpOp::Ne,
            lhs: Poly::var(0),
            rhs: Poly::var(1),
        },
    )))));
    let mut d = usize::MAX;
    let smt = translate_formula_smt(&ne_vars, &trace, 0, &[], &mut d)
        .expect("translate_formula_smt at usize::MAX");
    assert_eq!(d, usize::MAX);
    assert!(smt.contains("z_18446744073709551615"));
    assert!(smt.contains("z_18446744073709551616"));
    let q = SmtQuery {
        skolem_vars: Vec::new(),
        assertion: smt,
    };
    assert_eq!(
        run_z3_queries(&[q], 5000).expect("run_z3_queries usize::MAX"),
        vec![Z3Status::Sat]
    );
}

#[test]
fn round15_minor1_minor2_minor3_minor4_streaming_batch_and_validation() {
    run_on_2mib_stack("r15_minor1_2_3_4", || {
        let trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");

        // Minor 1: `¬(∃x^32768 (0 = 0))` streamed into one buffer in < 0.1s on 2 MiB stack
        let mut nested_ex = atom_zero_eq_zero();
        for _ in 0..DEEP_CHAIN {
            nested_ex = CoreFormula::ExR(Box::new(nested_ex));
        }
        let neg_nested_ex = CoreFormula::Neg(Box::new(nested_ex));
        let t0 = Instant::now();
        let q = core_formula_to_smt_query(&neg_nested_ex, &trace, 0, &[])
            .expect("neg_nested_ex query");
        let elapsed = t0.elapsed();
        println!("crv-bench ¬(∃x^{DEEP_CHAIN} (0=0)) elapsed = {elapsed:?}");
        assert!(q.skolem_vars.is_empty());
        assert!(q.assertion.starts_with("(not (exists (("));
        assert!(
            elapsed.as_secs_f64() < 0.1,
            "¬(∃x^{DEEP_CHAIN} (0 = 0)) took {elapsed:?} (>= 0.1s)"
        );

        // Minor 2: 8,000-anchor batch translation & evaluation < 0.5s
        let n = 8_000;
        let ts: Vec<ExactRat> = (0..n).map(|k| ExactRat::from_i64(k as i64)).collect();
        let snaps: Vec<Snapshot> = (0..n).map(|_| Snapshot::new()).collect();
        let big_trace = IndexedTrace::try_new(ts, snaps, 0).expect("8000 trace");
        let plan = compile_lra(&atom_zero_eq_zero()).expect("compile zero eq zero");

        let tb = Instant::now();
        let batch_queries = core_formula_to_smt_queries_batch(&atom_zero_eq_zero(), &big_trace, &[])
            .expect("8000 batch queries");
        let batch_eval = try_eval_plan_trace(&plan, &big_trace, &[]).expect("8000 plan eval");
        let batch_elapsed = tb.elapsed();
        println!("crv-bench 8,000-anchor LRA batch translation + eval elapsed = {batch_elapsed:?}");
        assert_eq!(batch_queries.len(), n);
        assert_eq!(batch_eval.len(), n);
        assert!(batch_eval.iter().all(|&b| b));
        assert!(
            batch_elapsed.as_secs_f64() < 0.5,
            "8000-anchor batch took {batch_elapsed:?} (>= 0.5s)"
        );

        // Minor 3 & 4: reject float literal `0.5` and duplicate JSON keys (`{"kind":"tp","var":0,"var":1}`)
        let float_json = r#"{"kind":"atom","op":"eq","lhs":{"kind":"const","value":0.5},"rhs":{"kind":"const","value":0}}"#;
        assert!(parse_core_formula_spec_iter(float_json).is_err());

        let dup_tp_json = r#"{"kind":"tp","var":0,"var":1}"#;
        assert!(parse_core_formula_spec_iter(dup_tp_json).is_err());
    });
}

#[test]
fn round16_major1_smtlib_backslash_string_and_conservative_scan() {
    let trace =
        IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");

    let mut toks_r = std::collections::HashSet::new();
    collect_smtlib_tokens(r#"(let ((unused "\")) z_0)"#, &mut toks_r);
    assert!(toks_r.contains("z_0"));

    let mut toks_i = std::collections::HashSet::new();
    collect_smtlib_tokens(r#"(let ((unused "\")) iz_0)"#, &mut toks_i);
    assert!(toks_i.contains("iz_0"));

    // Conservative pass also finds binder names even under odd quoting/comment characters
    let mut toks_cons = std::collections::HashSet::new();
    collect_smtlib_tokens(r#"; __crv_b_z_deadbeef_0 |weird\"z_0|"#, &mut toks_cons);
    assert!(toks_cons.contains("z_0"));
    assert!(toks_cons.contains("__crv_b_z_deadbeef_0"));

    // ∃x. Var(1) = 0 with `(let ((unused "\")) z_0)` in env_smt and `(= z_0 1.0)` must return Unsat
    let exists_outer_eq_zero = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(1),
        rhs: Poly::constant(ExactRat::zero()),
    })));
    let caller_env = r#"(let ((unused "\")) z_0)"#.to_string();
    let mut depth = 0usize;
    let smt = translate_formula_smt(&exists_outer_eq_zero, &trace, 0, &[caller_env], &mut depth)
        .expect("translate_formula_smt with backslash string");
    assert!(
        !smt.contains("((z_0 Real))"),
        "binder captured z_0 after `\"\\\"` string in `{smt}`"
    );
    let q = SmtQuery {
        skolem_vars: vec!["z_0".to_string()],
        assertion: format!("(and (= z_0 1.0) {smt})"),
    };
    assert_eq!(
        run_z3_queries(&[q], 5000).expect("run_z3_queries round16"),
        vec![Z3Status::Unsat]
    );
}

#[test]
fn round16_minor3_minor5_binary_search_windows_4000_once_and_nested_dup_key() {
    // 1. Exact binary search equivalence across ties and open/closed/unbounded intervals
    let ts: Vec<ExactRat> = [0, 5, 5, 5, 9]
        .into_iter()
        .map(ExactRat::from_i64)
        .collect();
    let intervals = [
        Interval::closed(ExactRat::zero(), ExactRat::zero()),
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(5)),
            left_open: true,
            right_open: false,
        },
        Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(5)),
            left_open: false,
            right_open: true,
        },
        Interval {
            left: ExactRat::from_i64(1),
            right: RightBound::Infinite,
            left_open: true,
            right_open: false,
        },
        Interval {
            left: ExactRat::from_i64(2),
            right: RightBound::Finite(ExactRat::from_i64(1)),
            left_open: false,
            right_open: false,
        },
    ];
    for iv in &intervals {
        for idx in 0..ts.len() {
            let expected_past: Vec<usize> = (0..=idx)
                .filter(|&j| iv.contains(&ts[idx].sub(&ts[j])))
                .collect();
            let got_past: Vec<usize> = past_window_index_range(&ts, idx, iv).collect();
            assert_eq!(got_past, expected_past, "past mismatch @ idx={idx}, iv={iv:?}");

            let expected_future: Vec<usize> = (idx..ts.len())
                .filter(|&j| iv.contains(&ts[j].sub(&ts[idx])))
                .collect();
            let got_future: Vec<usize> = future_window_index_range(&ts, idx, iv).collect();
            assert_eq!(
                got_future, expected_future,
                "future mismatch @ idx={idx}, iv={iv:?}"
            );
        }
    }

    // 2. 4,000-anchor Once_[0,0](0=0), Since_[0,0], Eventually_[0,0], Until_[0,0] linear-time check
    let n = 4_000usize;
    let ts_4k: Vec<ExactRat> = (0..n).map(|k| ExactRat::from_i64(k as i64)).collect();
    let snaps_4k = vec![Snapshot::new(); n];
    let trace_4k = IndexedTrace::try_new(ts_4k, snaps_4k, 0).expect("4k trace");
    let iv0 = Interval::closed(ExactRat::zero(), ExactRat::zero());
    for formula in [
        CoreFormula::Once(iv0.clone(), Box::new(atom_zero_eq_zero())),
        CoreFormula::Eventually(iv0.clone(), Box::new(atom_zero_eq_zero())),
        CoreFormula::Since(
            iv0.clone(),
            Box::new(atom_zero_eq_zero()),
            Box::new(atom_zero_eq_zero()),
        ),
        CoreFormula::Until(iv0, Box::new(atom_zero_eq_zero()), Box::new(atom_zero_eq_zero())),
    ] {
        let t0 = Instant::now();
        let queries = core_formula_to_smt_queries_batch(&formula, &trace_4k, &[])
            .expect("4000 temporal batch");
        let elapsed = t0.elapsed();
        assert_eq!(queries.len(), n);
        assert!(queries.iter().all(|q| q.assertion == "(= 0.0 0.0)"));
        println!("crv-bench 4,000-anchor temporal window batch elapsed = {elapsed:?}");
        assert!(
            elapsed.as_secs_f64() < 0.25,
            "4,000-anchor temporal batch took {elapsed:?} (>= 0.25s)"
        );
    }

    // 3. Nested duplicate key deep inside expected_static_check.detail array rejected by parse_unique
    let nested_dup_manifest = r#"{
  "suite_version": "0.1.0",
  "date": "2026-12-10",
  "policies": [
    {
      "id": "DUP_DETAIL",
      "family": "P1",
      "engine": "core",
      "policy_path": "policies/deep.json",
      "description": "nested dup",
      "expected_static_check": {
        "past_only": true,
        "detail": [[{"k": 1, "k": 2}]]
      },
      "required_event_schema": "none",
      "pinned_oracle_classification": "core",
      "counterexample_refs": [],
      "micro_traces": []
    }
  ],
  "negative_trace_rejections": [
    {
      "engine": "core",
      "trace_path": "traces/micro/empty_core.json",
      "expected_error_substr": "non-empty"
    }
  ]
}"#;
    assert!(parse_manifest_file_iter(nested_dup_manifest).is_err());
}

#[test]
fn round19_minor1_and_minor9_smt_comment_guard_and_eval_core_exact_trace_count() {
    // Minor 1: external SMT env variables containing `;` line comments must not swallow `)` or operands
    let mut snap = Snapshot::new();
    snap.insert("r", vec![vec![ExactRat::zero()], vec![ExactRat::from_i64(7), ExactRat::from_i64(9)]]);
    let trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![snap], 0).expect("trace");
    let env_with_comments = vec![
        "z_0 ; trailing comment 0".to_string(),
        "z_1 ; trailing comment 1".to_string(),
    ];

    let f_atom = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(0),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let f_rel1 = CoreFormula::Rel {
        rel: "r".to_string(),
        args: vec![0],
    };
    let f_rel2 = CoreFormula::Rel {
        rel: "r".to_string(),
        args: vec![0, 1],
    };
    let f_tp = CoreFormula::Tp(0);

    let mut depth = 0usize;
    let q_atom = translate_formula_smt(&f_atom, &trace, 0, &env_with_comments, &mut depth).unwrap();
    let q_rel1 = translate_formula_smt(&f_rel1, &trace, 0, &env_with_comments, &mut depth).unwrap();
    let q_rel2 = translate_formula_smt(&f_rel2, &trace, 0, &env_with_comments, &mut depth).unwrap();
    let q_tp = translate_formula_smt(&f_tp, &trace, 0, &env_with_comments, &mut depth).unwrap();

    let poly_q = poly_to_smt(&Poly::var(0), &env_with_comments).expect("poly_to_smt");
    assert!(
        poly_q.ends_with('\n'),
        "poly_to_smt should break line after trailing `;` comment: {poly_q:?}"
    );

    for (tag, assertion) in [
        ("atom", q_atom),
        ("rel1", q_rel1),
        ("rel2", q_rel2),
        ("tp", q_tp),
    ] {
        let query = SmtQuery {
            skolem_vars: vec![
                "z_0".to_string(),
                "z_1".to_string(),
            ],
            assertion,
        };
        let res = run_z3_queries(&[query], 2000).expect("z3");
        assert_eq!(res, vec![Z3Status::Sat], "SMT comment guard failed for {tag}");
    }

    // Also test trailing comment directly inside SmtQuery::assertion passed to run_z3_queries
    let direct_comment_query = SmtQuery {
        skolem_vars: vec!["x_raw".to_string()],
        assertion: "(= x_raw 0.0) ; direct trailing comment".to_string(),
    };
    assert_eq!(
        run_z3_queries(&[direct_comment_query], 2000).expect("direct comment"),
        vec![Z3Status::Sat]
    );

    // Minor 9: `eval_core_report_matches_expected` rejects extra trailing entries in `traces`
    let exact_rep = IterJsonValue::parse_unique(
        r#"{"traces":[{"verdicts":[true,false]}]}"#,
        "rep_exact",
    )
    .unwrap();
    let trailing_rep = IterJsonValue::parse_unique(
        r#"{"traces":[{"verdicts":[true,false]},{"verdicts":[true]}]}"#,
        "rep_trailing",
    )
    .unwrap();
    let exp_slice: &[bool] = &[true, false];
    assert!(eval_core_report_matches_expected(&exact_rep, &[Some(exp_slice)]));
    assert!(!eval_core_report_matches_expected(&trailing_rep, &[Some(exp_slice)]));
    assert!(!eval_core_report_matches_expected(&trailing_rep, &[None]));

    // eval-dogwood must reject extra unexpected leaf_verdicts beyond expected_leaf_verdicts
    let mut exp_leaves = std::collections::BTreeMap::new();
    exp_leaves.insert("leaf_a".to_string(), true);
    exp_leaves.insert("leaf_b".to_string(), false);
    let exact_dw = IterJsonValue::parse_unique(
        r#"{"leaf_verdicts":{"leaf_a":true,"leaf_b":false}}"#,
        "dw_exact",
    )
    .unwrap();
    let extra_dw = IterJsonValue::parse_unique(
        r#"{"leaf_verdicts":{"leaf_a":true,"leaf_b":false,"extra_leaf":true}}"#,
        "dw_extra",
    )
    .unwrap();
    let dup_dw = IterJsonValue::parse(
        r#"{"leaf_verdicts":{"leaf_a":true,"leaf_a":true,"leaf_b":false}}"#,
    )
    .unwrap();
    assert!(eval_dogwood_report_matches_expected(&exact_dw, &exp_leaves));
    assert!(!eval_dogwood_report_matches_expected(&extra_dw, &exp_leaves));
    assert!(!eval_dogwood_report_matches_expected(&dup_dw, &exp_leaves));
}

#[test]
fn round20_minor4_omitted_expected_verdicts_fallback_and_non_bool_arrays_rejected() {
    // 1. Even when expected_verdicts is None, `[null]` / non-bool arrays must be rejected!
    let null_rep =
        IterJsonValue::parse_unique(r#"{"traces":[{"verdicts":[null]}]}"#, "null_rep").unwrap();
    let str_rep =
        IterJsonValue::parse_unique(r#"{"traces":[{"verdicts":["true"]}]}"#, "str_rep").unwrap();
    let not_arr_rep =
        IterJsonValue::parse_unique(r#"{"traces":[{"verdicts":true}]}"#, "not_arr_rep").unwrap();
    let ok_rep =
        IterJsonValue::parse_unique(r#"{"traces":[{"verdicts":[true,false]}]}"#, "ok_rep")
            .unwrap();
    let flipped_rep =
        IterJsonValue::parse_unique(r#"{"traces":[{"verdicts":[false,false]}]}"#, "flipped_rep")
            .unwrap();

    assert!(!eval_core_report_matches_expected(&null_rep, &[None]));
    assert!(!eval_core_report_matches_expected(&str_rep, &[None]));
    assert!(!eval_core_report_matches_expected(&not_arr_rep, &[None]));
    assert!(eval_core_report_matches_expected(&ok_rep, &[None]));

    // 2. With fallback reference oracle when manifest omits `expected_verdicts` (`None`):
    //    tampered `[null]` or flipped boolean output is caught, while matching oracle passes.
    let ref_slice: &[bool] = &[true, false];
    assert!(eval_core_report_matches_with_fallback(
        &ok_rep,
        &[None],
        &[ref_slice]
    ));
    assert!(!eval_core_report_matches_with_fallback(
        &null_rep,
        &[None],
        &[ref_slice]
    ));
    assert!(!eval_core_report_matches_with_fallback(
        &flipped_rep,
        &[None],
        &[ref_slice]
    ));

    // 3. eval-temporal fallback check when manifest omits expected_verdicts (`None`):
    assert!(eval_temporal_verdict_matches(Some(ref_slice), ref_slice, None));
    assert!(!eval_temporal_verdict_matches(
        Some(&[false, false]),
        ref_slice,
        None
    ));
    assert!(!eval_temporal_verdict_matches(None, ref_slice, None));
}

#[test]
fn round21_residual_a_claim3_kernel_median_ms_null_on_cpu_sim_and_report_renders_na() {
    use crv_bench::claim3::{BitWidthRow, HellyBatchRow, PartitionedCsrRow};
    use crv_bench::provenance::TimingStats;
    use std::fs;
    use std::process::Command;

    let timing = TimingStats {
        warmup_runs: 1,
        timed_runs: 2,
        median_ms: 1.25,
        iqr_ms: 0.1,
        min_ms: 1.2,
        max_ms: 1.3,
    };

    let bw_row = BitWidthRow {
        n: 64,
        threads: 1,
        bitwidth: "SmallI128".to_string(),
        engine: "cuda_sim_bsearch".to_string(),
        timing: timing.clone(),
        marshal_median_ms: 0.2,
        dispatch_median_ms: 0.45,
        kernel_median_ms: None,
        fallback_triggered: false,
        fallback_reason: "none".to_string(),
        parity_ok: true,
    };
    let part_row = PartitionedCsrRow {
        n: 64,
        k_partitions: 4,
        skew: "uniform".to_string(),
        backend: "cuda_sim_bsearch".to_string(),
        execution_target: "CpuSim".to_string(),
        timing: timing.clone(),
        marshal_median_ms: 0.15,
        dispatch_median_ms: 0.35,
        h2d_ms: None,
        kernel_median_ms: None,
        d2h_ms: None,
        fallback_triggered: false,
        fallback_reason: "none".to_string(),
        throughput_meps: 0.05,
        parity_ok: true,
    };
    let helly_row = HellyBatchRow {
        n: 64,
        k_partitions: 4,
        window_events: 8,
        closed_singleton_count: 1,
        closed_singleton_rate: 0.0156,
        exact_timing: timing.clone(),
        cuda_sim_timing: timing.clone(),
        marshal_median_ms: 0.12,
        dispatch_median_ms: 0.31,
        kernel_median_ms: None,
        execution_target: "CpuSim".to_string(),
        fallback_triggered: false,
        parity_ok: true,
    };

    let mut part_hw_row = part_row.clone();
    part_hw_row.backend = "cuda_hw_bsearch".to_string();
    part_hw_row.execution_target = "CudaHardware(Test)".to_string();
    part_hw_row.h2d_ms = Some(0.25);
    part_hw_row.kernel_median_ms = Some(0.75);
    part_hw_row.d2h_ms = Some(0.125);
    let part_hw_json = serde_json::to_value(&part_hw_row).expect("part hw json");
    let bw_json = serde_json::to_value(&bw_row).expect("bw json");
    let part_json = serde_json::to_value(&part_row).expect("part json");
    let helly_json = serde_json::to_value(&helly_row).expect("helly json");
    assert!(bw_json["kernel_median_ms"].is_null());
    assert!(part_json["kernel_median_ms"].is_null());
    assert!(helly_json["kernel_median_ms"].is_null());
    assert_eq!(bw_json["dispatch_median_ms"].as_f64(), Some(0.45));
    assert_eq!(part_json["dispatch_median_ms"].as_f64(), Some(0.35));
    assert_eq!(helly_json["dispatch_median_ms"].as_f64(), Some(0.31));

    // Verify benchmarks/run_benchmarks.py render_report handles kernel_median_ms == null -> "NA"
    let tmp = std::env::temp_dir().join(format!(
        "crv_r21_claim3_py_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let prov = serde_json::json!({
        "timestamp_utc": "2026-12-10T00:00:00Z",
        "git_commit": "0000000",
        "git_dirty": false,
        "rustc_version": "rustc",
        "verus_version": "verus",
        "lean_toolchain": "lean",
        "z3_version": "z3",
        "cpu_model": "test-cpu",
        "cpu_logical_cores": 4,
        "host_ram_kib": 1048576,
        "gpu_device": "none (CpuSimBackend)",
        "rayon_num_threads_env": "",
        "prng_seed": 1,
        "profile": "pilot",
        "cli_invocations": []
    });
    let z3_empty = serde_json::json!({
        "total_queries": 0, "matched": 0, "false_positives": 0, "false_negatives": 0,
        "z3_unknown": 0, "z3_timeout": 0
    });
    fs::write(
        tmp.join("claim1_2_summary.json"),
        serde_json::to_string(&serde_json::json!({
            "provenance": prov,
            "claim1_compile_once_rows": [],
            "claim1_total_eval_points": 0,
            "claim1_total_mismatches": 0,
            "claim2_micro_z3": z3_empty,
            "claim2_random_core_z3": z3_empty,
            "claim2_random_helly_z3": z3_empty,
            "claim2_combined_z3": z3_empty,
            "cli_checks": [],
            "claim2_dogwood_upstream": { "enabled": false, "total_matched": 0, "total_checks": 0, "total_mismatches": 0 }
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        tmp.join("claim3_summary.json"),
        serde_json::to_string(&serde_json::json!({
            "provenance": prov,
            "single_trace_rows": [{
                "n": 64, "threads": 1, "op": "since", "mode": "MergeRank",
                "skew": "uniform", "bitwidth": "SmallI128", "timing": timing,
                "throughput_meps": 0.05, "parity_ok": true
            }, {
                "n": 64, "threads": 1, "op": "since", "mode": "BinarySearch",
                "skew": "uniform", "bitwidth": "SmallI128", "timing": timing,
                "throughput_meps": 0.05, "parity_ok": true
            }],
            "bitwidth_rows": [bw_json],
            "partitioned_csr_rows": [part_json, part_hw_json],
            "helly_batch_rows": [helly_json],
            "all_parity_ok": true
        }))
        .unwrap(),
    )
    .unwrap();
    fs::write(
        tmp.join("claim4_summary.json"),
        serde_json::to_string(&serde_json::json!({
            "provenance": prov,
            "online_tail_rows": [],
            "clone_separation_rows": [],
            "window_rss_rows": [],
            "all_parity_ok": true
        }))
        .unwrap(),
    )
    .unwrap();

    let repo_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let py_code = "import sys; from pathlib import Path; sys.path.insert(0, str(Path(sys.argv[1]) / 'benchmarks')); import run_benchmarks; run_benchmarks.render_report(Path(sys.argv[2]))";
    let out = Command::new("python3")
        .args(["-sB", "-c", py_code])
        .arg(&repo_root)
        .arg(&tmp)
        .output()
        .expect("run python3 render_report");
    assert!(
        out.status.success(),
        "render_report failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report = fs::read_to_string(tmp.join("REPORT.md")).expect("read REPORT.md");
    assert!(report.contains("| 0.3500 | NA |"), "missing Dispatch/NA in section 3.3: {report}");
    assert!(report.contains("| 0.3500 | 0.7500 |"), "missing Dispatch/Kernel GPU in section 3.3: {report}");
    assert!(report.contains("| 0.3100 | NA |"), "missing Dispatch/NA in section 3.4: {report}");
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn round22_cli_workers_reject_zero_params() {
    let bin = env!("CARGO_BIN_EXE_crv-bench");
    let bad_invocations: &[&[&str]] = &[
        &["online-clone-worker", "--monitor", "helly_pure", "--n", "0"],
        &["window-rss-worker", "--engine", "helly", "--n", "0", "--window", "4"],
        &["window-rss-worker", "--engine", "helly", "--n", "8", "--window", "0"],
        &["dogwood-rss-worker", "--n", "0", "--window", "4"],
        &["dogwood-rss-worker", "--n", "8", "--window", "0"],
    ];
    for args in bad_invocations {
        let out = std::process::Command::new(bin)
            .args(*args)
            .output()
            .expect("spawn crv-bench");
        assert!(
            !out.status.success(),
            "expected non-zero exit for `{}`",
            args.join(" ")
        );
    }
}

#[test]
fn round22_provenance_non_git_temp_dir_falls_back_to_build_commit() {
    let tmp = std::env::temp_dir().join(format!(
        "crv_round22_no_git_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();

    let prov = crv_bench::provenance::collect_provenance(
        &tmp,
        "release",
        42,
        vec!["crv-bench".to_string()],
    );
    assert_ne!(
        prov.git_commit, "unknown",
        "expected build-time CRV_BUILD_GIT_COMMIT fallback in non-git temp dir, got `unknown`"
    );
    assert!(!prov.git_commit.trim().is_empty());
    assert!(
        prov.git_dirty,
        "non-git repo must mark git_dirty=true when `git status` fails"
    );

    let _ = std::fs::remove_dir_all(&tmp);
}
