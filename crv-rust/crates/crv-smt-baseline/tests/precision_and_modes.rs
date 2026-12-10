use crv_bench::generators::gen_helly_batch;
use crv_bench::z3_oracle::{Z3Status, helly_query_to_smt, run_z3_queries};
use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{
    CmpOp, ExactInt, ExactRat, IntArithAtom, IntFormula, IntIndexedTrace, IntPoly, IntSnapshot,
    Interval, RightBound, compile_lia, eval_lia_plan,
};
use crv_cuda::{HellyEventInput, HellyWindowQuery};
use crv_parallel::{HellyContribution, HellyDeque};
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig, Z3Logic, Z3Mode};
use num_bigint::BigInt;
use num_rational::BigRational;

#[test]
fn helly_1d_qf_vs_qe_vs_helly_deque_and_rebuilds() {
    let n = 40usize;
    let window = 6usize;
    let (_seg, events, _qs) = gen_helly_batch(2026, n, 1, window);
    let horizon = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64((window - 1) as i64)),
        left_open: false,
        right_open: false,
    };

    let mut mon_qf = IncrementalZ3Monitor::new(Z3BaselineConfig {
        mode: Z3Mode::IncQf,
        logic: Z3Logic::QfLra,
        rebuild_factor: 1,
        min_rebuild_cap: 4,
        timeout_ms: 2000,
    });
    let mut mon_qe = IncrementalZ3Monitor::new(Z3BaselineConfig {
        mode: Z3Mode::IncQe,
        logic: Z3Logic::Lra,
        rebuild_factor: 1,
        min_rebuild_cap: 4,
        timeout_ms: 2000,
    });
    let mut deque = HellyDeque::new(ExactRat::from_i64((window - 1) as i64));

    let single_events: Vec<HellyEventInput> = events
        .iter()
        .map(|ev| HellyEventInput {
            guard_ok: ev.guard_ok,
            lowers: ev.lowers.first().cloned().into_iter().collect(),
            uppers: ev.uppers.first().cloned().into_iter().collect(),
            excluded: ev.excluded.first().cloned().into_iter().collect(),
        })
        .collect();

    let mut oracle_queries = Vec::with_capacity(n);
    for i in 0..n {
        let lo = (i + 1).saturating_sub(window);
        oracle_queries.push(helly_query_to_smt(
            &single_events,
            HellyWindowQuery {
                seg_id: 0,
                lo_idx: lo,
                stop_idx: i + 1,
                query_guard_ok: true,
            },
        ));
    }
    let oracle_res = run_z3_queries(&oracle_queries, 2000).expect("helly z3_oracle");

    for (i, ev) in single_events.iter().enumerate() {
        let ts = ExactRat::from_i64(i as i64);
        let qf_v = mon_qf
            .step_helly_event(ts.clone(), &horizon, ev)
            .expect("step_helly_event qf")
            .as_bool()
            .expect("qf sat/unsat");
        let qe_v = mon_qe
            .step_helly_event(ts.clone(), &horizon, ev)
            .expect("step_helly_event qe")
            .as_bool()
            .expect("qe sat/unsat");
        let dq_v = deque.step(&HellyContribution {
            ts,
            guard_ok: ev.guard_ok,
            opt_lower: ev.lowers.first().cloned(),
            opt_upper: ev.uppers.first().cloned(),
            opt_excl: ev.excluded.first().cloned(),
        });
        let oracle_v = oracle_res[i] == Z3Status::Sat;
        assert_eq!(qf_v, dq_v, "QF vs HellyDeque mismatch at {i}");
        assert_eq!(qe_v, dq_v, "QE vs HellyDeque mismatch at {i}");
        assert_eq!(oracle_v, dq_v, "oracle vs HellyDeque mismatch at {i}");
    }

    assert!(
        mon_qf.rebuild_count() > 0,
        "expected periodic rebuilds to trigger"
    );
    assert!(
        mon_qe.rebuild_count() > 0,
        "expected periodic rebuilds to trigger in QE"
    );
}

#[test]
fn lia_int_formula_qf_and_qe_parity() {
    // ∃z ∈ ℤ. (Once_[0,2](R(x) && z = 2*x) && z ≡ 0 (mod 2) && z > 5)
    let f = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Once(
            Interval {
                left: ExactRat::zero(),
                right: RightBound::Finite(ExactRat::from_i64(2)),
                left_open: false,
                right_open: false,
            },
            Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                Box::new(IntFormula::Rel {
                    rel: "R".to_string(),
                    args: vec![0],
                }),
                Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: IntPoly::var(1),
                    rhs: IntPoly::Mul(
                        Box::new(IntPoly::constant(ExactInt::from_i64(2))),
                        Box::new(IntPoly::var(0)),
                    ),
                })),
            )))),
        )),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::Congr {
                expr: IntPoly::var(0),
                modulus: 2,
                rem: ExactInt::zero(),
            })),
            Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                op: CmpOp::Gt,
                lhs: IntPoly::var(0),
                rhs: IntPoly::constant(ExactInt::from_i64(5)),
            })),
        )),
    )));

    let plan = compile_lia(&f).expect("compile_lia");
    let mut s0 = IntSnapshot::new();
    s0.insert("R", vec![vec![ExactInt::from_i64(2)]]); // z = 4 <= 5 -> false
    let mut s1 = IntSnapshot::new();
    s1.insert("R", vec![vec![ExactInt::from_i64(3)]]); // z = 6 > 5 -> true
    let mut s2 = IntSnapshot::new();
    s2.insert("R", vec![vec![ExactInt::from_i64(1)]]); // Once_[0,2] still sees s1 -> true
    let mut s3 = IntSnapshot::new();
    s3.insert("R", vec![vec![ExactInt::from_i64(1)]]); // s1 out of [0,2] -> false

    let trace = IntIndexedTrace::try_new(
        vec![
            ExactRat::from_i64(0),
            ExactRat::from_i64(1),
            ExactRat::from_i64(2),
            ExactRat::from_i64(4),
        ],
        vec![s0, s1, s2, s3],
        0,
    )
    .expect("valid IntIndexedTrace");

    let mut mon_qf = IncrementalZ3Monitor::new(Z3BaselineConfig {
        mode: Z3Mode::IncQf,
        logic: Z3Logic::QfLia,
        rebuild_factor: 1,
        min_rebuild_cap: 2,
        timeout_ms: 2000,
    });
    let mut mon_qe = IncrementalZ3Monitor::new(Z3BaselineConfig {
        mode: Z3Mode::IncQe,
        logic: Z3Logic::Lia,
        rebuild_factor: 1,
        min_rebuild_cap: 2,
        timeout_ms: 2000,
    });

    for i in 0..trace.len() {
        let lia_v = eval_lia_plan(&plan, &trace, i, &[]);
        let qf_v = mon_qf
            .step_int_at(&f, &trace, i, &[])
            .as_bool()
            .expect("qf lia");
        let qe_v = mon_qe
            .step_int_at(&f, &trace, i, &[])
            .as_bool()
            .expect("qe lia");
        assert_eq!(qf_v, lia_v, "QF_LIA mismatch at {i}");
        assert_eq!(qe_v, lia_v, "LIA QE mismatch at {i}");
    }
    assert!(mon_qf.rebuild_count() > 0, "expected LIA QF rebuilds");
    assert!(mon_qe.rebuild_count() > 0, "expected LIA QE rebuilds");
}

#[test]
fn exact_int_big_gt_i128_max_parity() {
    let huge = ExactInt::from_bigint(BigInt::from(1u8) << 140);
    let huge_plus_1 = ExactInt::from_bigint((BigInt::from(1u8) << 140) + BigInt::from(1));
    let f = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Ge,
            lhs: IntPoly::var(0),
            rhs: IntPoly::constant(huge.clone()),
        })),
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Le,
            lhs: IntPoly::var(0),
            rhs: IntPoly::constant(huge_plus_1),
        })),
    )));
    let trace = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
        .expect("trace");
    let plan = compile_lia(&f).expect("compile_lia");
    let expected = eval_lia_plan(&plan, &trace, 0, &[]);
    assert!(expected);

    let mut mon_qf = IncrementalZ3Monitor::new(Z3BaselineConfig::qf_lia());
    let mut mon_qe = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_lia());
    assert_eq!(mon_qf.step_int_at(&f, &trace, 0, &[]).as_bool(), Some(true));
    assert_eq!(mon_qe.step_int_at(&f, &trace, 0, &[]).as_bool(), Some(true));
}

#[test]
fn mixed_primes_lcm_overflow_helly_parity() {
    const PRIMES: [i128; 28] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97, 101, 103, 107,
    ];
    let horizon = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(27)),
        left_open: false,
        right_open: false,
    };
    let mut mon_qf = IncrementalZ3Monitor::new(Z3BaselineConfig::qf_lra());
    let mut deque = HellyDeque::new(ExactRat::from_i64(27));
    for (i, &p) in PRIMES.iter().enumerate() {
        let ts = ExactRat::from_i64(i as i64);
        let lo = LowerBound::Finite {
            val: ExactRat::new(1, p),
            strict: false,
        };
        let hi = UpperBound::Finite {
            val: ExactRat::new(p - 1, p),
            strict: false,
        };
        let qf_v = mon_qf
            .step_helly_event(
                ts.clone(),
                &horizon,
                &HellyEventInput {
                    guard_ok: true,
                    lowers: vec![lo.clone()],
                    uppers: vec![hi.clone()],
                    excluded: vec![],
                },
            )
            .expect("step_helly_event mixed primes")
            .as_bool()
            .expect("sat/unsat");
        let dq_v = deque.step(&HellyContribution {
            ts,
            guard_ok: true,
            opt_lower: Some(lo),
            opt_upper: Some(hi),
            opt_excl: None,
        });
        assert_eq!(qf_v, dq_v, "MixedPrimes mismatch at {i}");
    }
}

#[test]
fn big_rational_and_i128_extremes_exactness() {
    // >128-bit denominator: 1 / 2^130 + 1 / 2^131 <= z <= 3 / 2^130
    let big_den: BigInt = BigInt::from(1u8) << 130;
    let lo = ExactRat::from_big_rational(BigRational::new(BigInt::from(1), big_den.clone()));
    let lo_strict = ExactRat::from_big_rational(BigRational::new(
        BigInt::from(2),
        big_den.clone() * BigInt::from(2),
    ));
    let hi = ExactRat::from_big_rational(BigRational::new(BigInt::from(3), big_den));

    let iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(10)),
        left_open: false,
        right_open: false,
    };

    let mut mon = IncrementalZ3Monitor::new(Z3BaselineConfig::qf_lra());
    let v1 = mon
        .step_helly_event(
            ExactRat::from_i128(i128::MAX - 5),
            &iv,
            &HellyEventInput {
                guard_ok: true,
                lowers: vec![LowerBound::Finite {
                    val: lo,
                    strict: false,
                }],
                uppers: vec![UpperBound::Finite {
                    val: hi,
                    strict: false,
                }],
                excluded: vec![],
            },
        )
        .expect("step_helly_event v1");
    assert_eq!(v1, StepVerdict::Sat);

    // Exclude exact singleton lo_strict == lo when upper == lo -> Unsat
    let v2 = mon
        .step_helly_event(
            ExactRat::from_i128(i128::MAX - 4),
            &iv,
            &HellyEventInput {
                guard_ok: true,
                lowers: vec![],
                uppers: vec![UpperBound::Finite {
                    val: lo_strict.clone(),
                    strict: false,
                }],
                excluded: vec![lo_strict],
            },
        )
        .expect("step_helly_event v2");
    assert_eq!(v2, StepVerdict::Unsat);
}

#[test]
fn hard_timeout_produces_timeout_verdict_and_nonzero_rate() {
    let mut mon = IncrementalZ3Monitor::new(Z3BaselineConfig {
        mode: Z3Mode::IncQe,
        logic: Z3Logic::Lra,
        rebuild_factor: 2,
        min_rebuild_cap: 64,
        timeout_ms: 1,
    });
    let (_seg, events, _qs) = gen_helly_batch(99, 24, 1, 24);
    let horizon = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(23)),
        left_open: false,
        right_open: false,
    };
    let mut saw_timeout = false;
    for (i, ev) in events.iter().enumerate() {
        let v = mon
            .step_helly_event(ExactRat::from_i64(i as i64), &horizon, ev)
            .expect("step_helly_event timeout stress");
        if v == StepVerdict::Timeout {
            saw_timeout = true;
            break;
        }
    }
    assert!(saw_timeout, "expected at least one StepVerdict::Timeout under 1ms QE stress");
    let m = mon.metrics_snapshot("timeout_stress", 24);
    assert!(m.timeout_rate > 0.0, "expected timeout_rate > 0.0");
}

#[test]
fn cli_subcommands_smoke_test() {
    use std::path::PathBuf;
    use std::process::Command;

    let bin = env!("CARGO_BIN_EXE_crv-smt-baseline");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");

    let help_out = Command::new(bin).arg("--help").output().expect("run --help");
    assert!(help_out.status.success(), "--help must exit 0");

    let mt_out = Command::new(bin)
        .args(["bench-multitenant", "--tenants", "5", "--events", "3", "--window", "2"])
        .output()
        .expect("run bench-multitenant");
    assert!(mt_out.status.success(), "bench-multitenant failed");
    let mt_json: serde_json::Value = serde_json::from_slice(&mt_out.stdout).expect("parse mt json");
    assert_eq!(mt_json[0]["window_size"], 2);

    let bad_qf = Command::new(bin)
        .args([
            "eval-policy",
            "--policy",
            root.join("benchmarks/policies/p3_3b_negated_exists.json")
                .to_str()
                .unwrap(),
            "--trace",
            root.join("benchmarks/traces/micro/p3_1_pos.jsonl")
                .to_str()
                .unwrap(),
            "--mode",
            "qf",
        ])
        .output()
        .expect("run eval-policy --mode qf");
    assert!(!bad_qf.status.success(), "expected --mode qf rejection on negated ExR");

    let ok_qe = Command::new(bin)
        .args([
            "eval-policy",
            "--policy",
            root.join("benchmarks/policies/p3_3b_negated_exists.json")
                .to_str()
                .unwrap(),
            "--trace",
            root.join("benchmarks/traces/micro/p3_1_pos.jsonl")
                .to_str()
                .unwrap(),
            "--mode",
            "qe",
        ])
        .output()
        .expect("run eval-policy --mode qe");
    assert!(ok_qe.status.success(), "eval-policy --mode qe failed");
}
