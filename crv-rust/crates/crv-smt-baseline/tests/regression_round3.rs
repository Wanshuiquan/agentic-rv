use std::fs;
use std::path::Path;

use crv_core::num::BigRat;
use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, Interval, Poly, RightBound,
    Snapshot, compile_lia, compile_lra, eval_lia_plan, eval_plan,
};
use crv_cuda::HellyEventInput;
use crv_parallel::{HellyContribution, HellyDeque, OnlineLiaRoute, compile_online_lia};
use crv_smt_baseline::paper_eval::{
    Rq2Config, eval_naive_window_rescan, helly_stream_to_contribs, run_bench_rq2_with_bin,
};
use crv_smt_baseline::suite2::{gen_q_calib_helly, gen_q_fx_helly, gen_q_split_lia};
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig, Z3Logic, Z3Mode};
use num_bigint::BigInt;
use num_rational::BigRational;

fn mode_cfg(mode: Z3Mode) -> Z3BaselineConfig {
    Z3BaselineConfig {
        mode,
        logic: if mode == Z3Mode::IncQf {
            Z3Logic::QfLra
        } else {
            Z3Logic::Lra
        },
        rebuild_factor: 2,
        min_rebuild_cap: 4,
        timeout_ms: 2000,
    }
}

#[test]
fn step_helly_event_malformed_rationals_return_err_without_state_pollution() {
    let valid_iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(5)),
        left_open: false,
        right_open: false,
    };
    let bad_small_zero = ExactRat::Small { num: 1, den: 0 };
    let bad_small_neg = ExactRat::Small { num: 1, den: -2 };
    let bad_big_zero = ExactRat::Big(BigRat(BigRational::new_raw(
        BigInt::from(1),
        BigInt::from(0),
    )));

    let empty_ev = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![],
    };
    let ge_10_ev = HellyEventInput {
        guard_ok: true,
        lowers: vec![LowerBound::Finite {
            val: ExactRat::from_i64(10),
            strict: false,
        }],
        uppers: vec![],
        excluded: vec![],
    };
    let le_12_ev = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![UpperBound::Finite {
            val: ExactRat::from_i64(12),
            strict: false,
        }],
        excluded: vec![],
    };
    let le_5_ev = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![UpperBound::Finite {
            val: ExactRat::from_i64(5),
            strict: false,
        }],
        excluded: vec![],
    };

    let bad_iv_left = Interval {
        left: bad_small_zero.clone(),
        right: RightBound::Finite(ExactRat::from_i64(5)),
        left_open: false,
        right_open: false,
    };
    let bad_iv_right = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(bad_small_zero.clone()),
        left_open: false,
        right_open: false,
    };
    let bad_ev_lower = HellyEventInput {
        guard_ok: true,
        lowers: vec![LowerBound::Finite {
            val: bad_small_zero.clone(),
            strict: false,
        }],
        uppers: vec![],
        excluded: vec![],
    };
    let bad_ev_upper = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![UpperBound::Finite {
            val: bad_big_zero.clone(),
            strict: false,
        }],
        excluded: vec![],
    };
    let bad_ev_excl = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![bad_small_neg.clone()],
    };

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        // 1. Fresh monitor: exact Finding 4c fuzz input (`Small { num: 1, den: 0 }`) + variants
        let mut fresh = IncrementalZ3Monitor::new(mode_cfg(mode));
        for bad_ts in [&bad_small_zero, &bad_small_neg, &bad_big_zero] {
            let err = fresh
                .step_helly_event(bad_ts.clone(), &valid_iv, &empty_ev)
                .expect_err("malformed timestamp must return Err, not panic");
            assert!(err.contains("non-well-formed timestamp"));
            assert_eq!(fresh.active_len(), 0);
            assert_eq!(fresh.retired_count(), 0);
            assert_eq!(fresh.recorder().total_events, 0);
        }
        assert!(
            fresh
                .step_helly_event(ExactRat::zero(), &bad_iv_left, &empty_ev)
                .is_err()
        );
        assert!(
            fresh
                .step_helly_event(ExactRat::zero(), &bad_iv_right, &empty_ev)
                .is_err()
        );
        for bad_ev in [&bad_ev_lower, &bad_ev_upper, &bad_ev_excl] {
            assert!(
                fresh
                    .step_helly_event(ExactRat::zero(), &valid_iv, bad_ev)
                    .is_err()
            );
        }
        assert_eq!(fresh.active_len(), 0);
        assert_eq!(fresh.retired_count(), 0);
        assert_eq!(fresh.recorder().total_events, 0);

        // Fresh retry with valid input still works identically to a brand-new monitor
        assert_eq!(
            fresh.step_helly_event(ExactRat::from_i64(0), &valid_iv, &ge_10_ev),
            Ok(StepVerdict::Sat)
        );
        assert_eq!(
            fresh.step_helly_event(ExactRat::from_i64(1), &valid_iv, &le_5_ev),
            Ok(StepVerdict::Unsat)
        );

        // 2. Warm monitor with active slots: error must NOT mutate active_queue, last_ts, or retire slots
        let mut warm = IncrementalZ3Monitor::new(mode_cfg(mode));
        let mut control = IncrementalZ3Monitor::new(mode_cfg(mode));
        for (ts_i, ev) in [(0, &ge_10_ev), (1, &le_12_ev)] {
            assert_eq!(
                warm.step_helly_event(ExactRat::from_i64(ts_i), &valid_iv, ev),
                Ok(StepVerdict::Sat)
            );
            assert_eq!(
                control.step_helly_event(ExactRat::from_i64(ts_i), &valid_iv, ev),
                Ok(StepVerdict::Sat)
            );
        }
        let active_before = warm.active_len();
        let retired_before = warm.retired_count();
        let total_before = warm.recorder().total_events;

        assert!(
            warm.step_helly_event(bad_small_zero.clone(), &valid_iv, &empty_ev)
                .is_err()
        );
        assert!(
            warm.step_helly_event(ExactRat::from_i64(2), &valid_iv, &bad_ev_lower)
                .is_err()
        );
        assert!(
            warm.step_helly_event(ExactRat::from_i64(2), &bad_iv_right, &empty_ev)
                .is_err()
        );
        assert_eq!(warm.active_len(), active_before);
        assert_eq!(warm.retired_count(), retired_before);
        assert_eq!(warm.recorder().total_events, total_before);

        // Next valid transitions match uncorrupted control monitor identically:
        // ts=2 (z <= 5) conflicts with active ts=0 (z >= 10) -> Unsat;
        // ts=6 expires ts=0 -> Sat.
        assert_eq!(
            warm.step_helly_event(ExactRat::from_i64(2), &valid_iv, &le_5_ev),
            control.step_helly_event(ExactRat::from_i64(2), &valid_iv, &le_5_ev)
        );
        assert_eq!(
            warm.step_helly_event(ExactRat::from_i64(6), &valid_iv, &empty_ev),
            control.step_helly_event(ExactRat::from_i64(6), &valid_iv, &empty_ev)
        );
    }
}

#[test]
fn step_since_shared_malformed_rationals_return_err_without_state_pollution() {
    let valid_iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(5)),
        left_open: false,
        right_open: false,
    };
    let bad_ts = ExactRat::Small { num: 1, den: 0 };
    let bad_formula = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(bad_ts.clone()),
        rhs: Poly::var(0),
    });
    let true_atom = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let snap = Snapshot::new();

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut mon = IncrementalZ3Monitor::new(mode_cfg(mode));
        assert_eq!(
            mon.step_since_shared(
                ExactRat::zero(),
                &valid_iv,
                &true_atom,
                &true_atom,
                &snap,
                &[],
                &[],
            ),
            Ok(StepVerdict::Sat)
        );
        let active_before = mon.active_len();
        let retired_before = mon.retired_count();
        let total_before = mon.recorder().total_events;

        assert!(
            mon.step_since_shared(
                bad_ts.clone(),
                &valid_iv,
                &true_atom,
                &true_atom,
                &snap,
                &[],
                &[],
            )
            .is_err()
        );
        assert!(
            mon.step_since_shared(
                ExactRat::one(),
                &valid_iv,
                &bad_formula,
                &true_atom,
                &snap,
                &[],
                &[],
            )
            .is_err()
        );
        assert!(
            mon.step_since_shared(
                ExactRat::one(),
                &valid_iv,
                &true_atom,
                &true_atom,
                &snap,
                &[bad_ts.clone()],
                &[],
            )
            .is_err()
        );
        assert!(
            mon.step_since_shared(
                ExactRat::one(),
                &valid_iv,
                &true_atom,
                &true_atom,
                &snap,
                &[],
                &[bad_ts.clone()],
            )
            .is_err()
        );
        assert_eq!(mon.active_len(), active_before);
        assert_eq!(mon.retired_count(), retired_before);
        assert_eq!(mon.recorder().total_events, total_before);
    }
}

#[test]
fn q_split_lia_routes_to_lia_helly_window_with_mixed_parity_split_verdicts() {
    for w in [1usize, 4, 5, 10] {
        let (lia_f, lia_trace) = gen_q_split_lia(404, 30, w);
        let mut online_lia = compile_online_lia(&lia_f).expect("compile_online_lia");
        assert_eq!(
            online_lia.initial_route(),
            OnlineLiaRoute::LiaHellyWindow,
            "Q-SPLIT w={w} must route to LiaHellyWindow"
        );
        let lia_plan = compile_lia(&lia_f).expect("compile_lia");
        let mut z3_mon = IncrementalZ3Monitor::new(Z3BaselineConfig::qe_lia());

        // Real relaxation (drops `z ≡ 0 (mod 2)`) proves LRA-SAT / LIA-UNSAT split
        let iv = Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(w.saturating_sub(1) as i64)),
            left_open: false,
            right_open: false,
        };
        let lra_relax_f = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(
            CoreFormula::Once(
                iv,
                Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(
                    Box::new(CoreFormula::Conj(
                        Box::new(CoreFormula::Rel {
                            rel: "0".to_string(),
                            args: vec![1, 0],
                        }),
                        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Conj(
                            Box::new(CoreFormula::Atom(ArithAtom {
                                op: CmpOp::Le,
                                lhs: Poly::var(1),
                                rhs: Poly::var(2),
                            })),
                            Box::new(CoreFormula::Atom(ArithAtom {
                                op: CmpOp::Le,
                                lhs: Poly::var(2),
                                rhs: Poly::var(0),
                            })),
                        )))),
                    )),
                )))),
            ),
        ))));
        let lra_plan = compile_lra(&lra_relax_f).expect("compile_lra");
        let real_snaps: Vec<Snapshot> = lia_trace
            .snapshots()
            .iter()
            .map(|s| {
                let mut rs = Snapshot::new();
                let mut rows = Vec::new();
                for t in s.tuples_for("0") {
                    rows.push(
                        t.iter()
                            .map(|x| match x {
                                ExactInt::Small(v) => ExactRat::from_i128(*v),
                                ExactInt::Big(b) => ExactRat::from_big_rational(
                                    BigRational::from_integer(b.0.clone()),
                                ),
                            })
                            .collect(),
                    );
                }
                rs.insert("0", rows);
                rs
            })
            .collect();
        let real_trace =
            IndexedTrace::try_new(lia_trace.ts().to_vec(), real_snaps, 0).expect("real_trace");

        let mut true_count = 0usize;
        let mut false_count = 0usize;
        let mut saw_lra_sat_lia_unsat_split = false;

        for i in 0..lia_trace.len() {
            let on_v = online_lia
                .step(lia_trace.ts()[i].clone(), lia_trace.snapshots()[i].clone())
                .expect("online lia step");
            assert!(
                !online_lia.in_fallback(),
                "Q-SPLIT w={w} unexpectedly fell back at {i}"
            );
            let ref_v = eval_lia_plan(&lia_plan, &lia_trace, i, &[]);
            let z3_v = z3_mon.step_int_at(&lia_f, &lia_trace, i, &[]).as_bool();
            assert_eq!(on_v, ref_v, "Q-SPLIT online vs ref mismatch w={w} @{i}");
            assert_eq!(z3_v, Some(ref_v), "Q-SPLIT Z3 vs ref mismatch w={w} @{i}");

            let lra_v = eval_plan(&lra_plan, &real_trace, i, &[]);
            if ref_v {
                true_count += 1;
            } else {
                false_count += 1;
                if lra_v {
                    saw_lra_sat_lia_unsat_split = true;
                }
            }
        }
        assert!(
            true_count > 0 && false_count > 0,
            "Q-SPLIT w={w} must produce non-vacuous mixed true/false verdicts (got T={true_count}, F={false_count})"
        );
        assert!(
            saw_lra_sat_lia_unsat_split,
            "Q-SPLIT w={w} must exhibit genuine LRA-SAT / LIA-UNSAT parity splits"
        );
    }
}

#[test]
fn helly_in_place_and_rq2_match_reference_without_cloning() {
    for (name, stream) in [
        ("Q-FX", gen_q_fx_helly(101, 80, 12)),
        ("Q-CALIB", gen_q_calib_helly(202, 80, 12)),
    ] {
        let contribs: Vec<HellyContribution> = helly_stream_to_contribs(&stream);
        let (naive, _) = eval_naive_window_rescan(&contribs, 12);
        let mut dq = HellyDeque::new(ExactRat::from_i64(11));
        for (i, c) in contribs.iter().enumerate() {
            assert_eq!(
                dq.step_in_place(c),
                naive[i],
                "{name} step_in_place vs naive mismatch @ {i}"
            );
        }
    }

    let tmp = std::env::temp_dir().join(format!(
        "crv_smt_round3_rq2_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("create temp dir");
    run_bench_rq2_with_bin(
        &Rq2Config {
            windows: vec![5, 10],
            events: 30,
            tail_events: 20,
            timeout_ms: 500,
            rebuild_factor: 2,
        },
        &tmp,
        Some(Path::new(env!("CARGO_BIN_EXE_crv-smt-baseline"))),
    )
    .expect("run_bench_rq2");
    let csv_body = fs::read_to_string(tmp.join("rq2_window_scaling.csv")).expect("read rq2 csv");
    let mut lines = csv_body
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'));
    let hdr: Vec<&str> = lines.next().expect("rq2 csv header").split(',').collect();
    let mm_idx = hdr.iter().position(|&c| c == "parity_mismatch").unwrap();
    for row in lines {
        let cols: Vec<&str> = row.split(',').collect();
        assert_eq!(cols[mm_idx], "0", "unexpected parity_mismatch in `{row}`");
    }
    let _ = fs::remove_dir_all(&tmp);
}
