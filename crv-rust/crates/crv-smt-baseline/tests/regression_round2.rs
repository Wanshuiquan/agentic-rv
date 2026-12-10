use std::fs;
use std::path::Path;

use crv_core::rqc::{LowerBound, UpperBound};
use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IntArithAtom, IntFormula, IntIndexedTrace,
    IntPoly, IntSnapshot, Interval, Poly, RightBound, Snapshot, compile_lia, compile_lra,
    eval_lia_plan, eval_plan,
};
use crv_cuda::HellyEventInput;
use crv_parallel::{OnlineLiaRoute, OnlineLraRoute, compile_online_lia, compile_online_lra};
use crv_smt_baseline::paper_eval::{
    Rq2Config, count_bool_parity_mismatches, count_online_vs_ref_and_z3,
    count_z3_parity_mismatches, run_bench_rq2_with_bin,
};
use crv_smt_baseline::suite2::{gen_q_cross_since, gen_q_split_lia};
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig, Z3Logic, Z3Mode};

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
fn step_helly_event_lower_bound_delayed_activation_and_expiry() {
    let closed_iv = Interval {
        left: ExactRat::from_i64(1),
        right: RightBound::Finite(ExactRat::from_i64(2)),
        left_open: false,
        right_open: false,
    };
    let half_open_iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(2)),
        left_open: true,
        right_open: false,
    };

    let false_ev = HellyEventInput {
        guard_ok: false,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![],
    };
    let empty_true_ev = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![],
    };
    let ge_5_ev = HellyEventInput {
        guard_ok: true,
        lowers: vec![LowerBound::Finite {
            val: ExactRat::from_i64(5),
            strict: false,
        }],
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
    let le_5_ev = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![UpperBound::Finite {
            val: ExactRat::from_i64(5),
            strict: false,
        }],
        excluded: vec![],
    };

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        for iv in [&closed_iv, &half_open_iv] {
            let mut mon = IncrementalZ3Monitor::new(mode_cfg(mode));
            // ts=0: dt=0 is < lower bound (not in [1,2] nor (0,2]); active window is empty -> Sat!
            assert_eq!(
                mon.step_helly_event(ExactRat::from_i64(0), iv, &false_ev),
                Ok(StepVerdict::Sat),
                "expected Sat on ts=0 with false guard for {mode:?} {iv:?}"
            );
            // ts=1: slot(ts=0) enters window -> Unsat!
            assert_eq!(
                mon.step_helly_event(ExactRat::from_i64(1), iv, &empty_true_ev),
                Ok(StepVerdict::Unsat),
                "expected Unsat at ts=1 for {mode:?} {iv:?}"
            );
            // ts=3: slot(ts=0) expired (3 > 2), slot(ts=1) empty_true, slot(ts=3) pending -> Sat!
            assert_eq!(
                mon.step_helly_event(ExactRat::from_i64(3), iv, &ge_5_ev),
                Ok(StepVerdict::Sat),
                "expected Sat after retirement at ts=3 for {mode:?} {iv:?}"
            );
        }

        // Delayed conflict + expiry sequence on [1, 2]:
        // ts=0 (z>=10) -> Sat (pending)
        // ts=1 (z<=5)  -> Sat (only ts=0 active: z>=10)
        // ts=2 (true)  -> Unsat (ts=0 and ts=1 both in [1,2]: z>=10 && z<=5)
        // ts=3 (true)  -> Sat (ts=0 expired; ts=1 and ts=2 active: z<=5)
        let mut conflict_mon = IncrementalZ3Monitor::new(mode_cfg(mode));
        assert_eq!(
            conflict_mon.step_helly_event(ExactRat::from_i64(0), &closed_iv, &ge_10_ev),
            Ok(StepVerdict::Sat)
        );
        assert_eq!(
            conflict_mon.step_helly_event(ExactRat::from_i64(1), &closed_iv, &le_5_ev),
            Ok(StepVerdict::Sat)
        );
        assert_eq!(
            conflict_mon.step_helly_event(ExactRat::from_i64(2), &closed_iv, &empty_true_ev),
            Ok(StepVerdict::Unsat)
        );
        // Out-of-order regression at ts=1 (< 2) must be rejected cleanly without mutating state.
        assert!(
            conflict_mon
                .step_helly_event(ExactRat::from_i64(1), &closed_iv, &false_ev)
                .is_err()
        );
        assert_eq!(
            conflict_mon.step_helly_event(ExactRat::from_i64(3), &closed_iv, &empty_true_ev),
            Ok(StepVerdict::Sat)
        );
    }
}

#[test]
fn step_since_shared_translation_error_atomic_no_pollution() {
    let iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(5)),
        left_open: false,
        right_open: false,
    };
    let true_atom = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let false_atom = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::one()),
    });
    let nested_once = CoreFormula::Once(iv.clone(), Box::new(true_atom.clone()));
    let beta_tp1 = CoreFormula::Tp(1);
    let env = [ExactRat::zero()];
    let empty_snap = Snapshot::new();

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        // 1. Round-2 exact reproduction: translation error at step 0, then retry with β = Tp(1), env = [0].
        let mut mon = IncrementalZ3Monitor::new(mode_cfg(mode));
        let err = mon
            .step_since_shared(
                ExactRat::zero(),
                &iv,
                &nested_once,
                &beta_tp1,
                &empty_snap,
                &[],
                &env,
            )
            .expect_err("nested Once in lhs must error");
        assert!(err.contains("nested temporal"));
        assert_eq!(mon.active_len(), 0);
        assert_eq!(mon.retired_count(), 0);
        assert_eq!(mon.recorder().total_events, 0);

        let retry_v = mon
            .step_since_shared(
                ExactRat::zero(),
                &iv,
                &true_atom,
                &beta_tp1,
                &empty_snap,
                &[],
                &env,
            )
            .expect("retry must succeed");
        let mut fresh = IncrementalZ3Monitor::new(mode_cfg(mode));
        let fresh_v = fresh
            .step_since_shared(
                ExactRat::zero(),
                &iv,
                &true_atom,
                &beta_tp1,
                &empty_snap,
                &[],
                &env,
            )
            .expect("fresh must succeed");
        assert_eq!(retry_v, StepVerdict::Sat);
        assert_eq!(retry_v, fresh_v);

        // 2. Translation error at a high timestamp after valid history must NOT retire existing anchors.
        let mut hist_mon = IncrementalZ3Monitor::new(mode_cfg(mode));
        let anchor_z7 = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::from_i64(7)),
        });
        assert_eq!(
            hist_mon
                .step_since_shared(
                    ExactRat::from_i64(0),
                    &iv,
                    &true_atom,
                    &anchor_z7,
                    &empty_snap,
                    &[],
                    &[],
                )
                .unwrap(),
            StepVerdict::Sat
        );
        let active_before = hist_mon.active_len();
        let retired_before = hist_mon.retired_count();

        // Failing step at ts=100 (> 5) must NOT retire ts=0!
        assert!(
            hist_mon
                .step_since_shared(
                    ExactRat::from_i64(100),
                    &iv,
                    &true_atom,
                    &nested_once,
                    &empty_snap,
                    &[],
                    &[],
                )
                .is_err()
        );
        assert_eq!(hist_mon.active_len(), active_before);
        assert_eq!(hist_mon.retired_count(), retired_before);

        // Out-of-order error at ts=-1 must also leave state untouched.
        assert!(
            hist_mon
                .step_since_shared(
                    ExactRat::from_i64(-1),
                    &iv,
                    &true_atom,
                    &false_atom,
                    &empty_snap,
                    &[],
                    &[],
                )
                .is_err()
        );
        assert_eq!(hist_mon.active_len(), active_before);

        // Valid continuation at ts=2 still sees anchor ts=0 (dt=2 <= 5, z=7) -> Sat!
        assert_eq!(
            hist_mon
                .step_since_shared(
                    ExactRat::from_i64(2),
                    &iv,
                    &anchor_z7,
                    &false_atom,
                    &empty_snap,
                    &[],
                    &[],
                )
                .unwrap(),
            StepVerdict::Sat
        );
    }
}

#[test]
fn paper_eval_parity_helpers_and_rq2_non_hardcoded_zero() {
    // 1. Verify parity helpers actually detect mismatches (never hardcoded zero).
    assert_eq!(
        count_bool_parity_mismatches(&[true, false, true], &[true, true, false]),
        2
    );
    assert_eq!(
        count_z3_parity_mismatches(
            &[
                StepVerdict::Sat,
                StepVerdict::Unsat,
                StepVerdict::Timeout,
                StepVerdict::Sat,
            ],
            &[true, true, false, false],
            true,
        ),
        2
    );
    assert_eq!(
        count_online_vs_ref_and_z3(
            &[true, false, true],
            &[true, true, true],
            &[StepVerdict::Sat, StepVerdict::Unsat, StepVerdict::Unsat],
            true,
        ),
        2
    );

    // 2. Verify Q-CROSS & Q-SPLIT compile to real online incremental monitors and match eval_plan / eval_lia_plan.
    let (iv, lhs, rhs, cross_trace) = gen_q_cross_since(303, 40, 10);
    let full_cross = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv,
        Box::new(lhs),
        Box::new(rhs),
    )));
    let mut online_lra = compile_online_lra(&full_cross).expect("compile_online_lra");
    assert_eq!(online_lra.initial_route(), OnlineLraRoute::DynamicSharedSince);
    assert!(!online_lra.in_fallback());
    let lra_plan = compile_lra(&full_cross).expect("compile_lra");
    for i in 0..cross_trace.ts().len() {
        let on_v = online_lra
            .step(cross_trace.ts()[i].clone(), cross_trace.snapshots()[i].clone())
            .expect("online lra step");
        let ref_v = eval_plan(&lra_plan, &cross_trace, i, &[]);
        assert_eq!(on_v, ref_v, "Q-CROSS CompiledOnlineLraMonitor mismatch @ {i}");
    }

    let (lia_f, lia_trace) = gen_q_split_lia(404, 40, 10);
    let mut online_lia = compile_online_lia(&lia_f).expect("compile_online_lia");
    assert_eq!(online_lia.initial_route(), OnlineLiaRoute::LiaHellyWindow);
    assert!(!online_lia.in_fallback());
    let lia_plan = compile_lia(&lia_f).expect("compile_lia");
    for i in 0..lia_trace.len() {
        let on_v = online_lia
            .step(lia_trace.ts()[i].clone(), lia_trace.snapshots()[i].clone())
            .expect("online lia step");
        let ref_v = eval_lia_plan(&lia_plan, &lia_trace, i, &[]);
        assert_eq!(on_v, ref_v, "Q-SPLIT CompiledOnlineLiaMonitor mismatch @ {i}");
    }

    // Also verify universal LIA Helly policy (`Neg(Once(...)) && Congr`) compiles to `LiaHellyWindow` (`LiaHellyDeque`).
    let helly_lia_f = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Congr {
            expr: IntPoly::var(0),
            modulus: 2,
            rem: ExactInt::zero(),
        })),
        Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
            Interval {
                left: ExactRat::zero(),
                right: RightBound::Finite(ExactRat::from_i64(2)),
                left_open: false,
                right_open: false,
            },
            Box::new(IntFormula::ExAdom(Box::new(IntFormula::ExAdom(Box::new(
                IntFormula::Conj(
                    Box::new(IntFormula::Rel {
                        rel: "0".to_string(),
                        args: vec![1, 0],
                    }),
                    Box::new(IntFormula::Neg(Box::new(IntFormula::Conj(
                        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                            op: CmpOp::Le,
                            lhs: IntPoly::var(1),
                            rhs: IntPoly::var(2),
                        })),
                        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                            op: CmpOp::Le,
                            lhs: IntPoly::var(2),
                            rhs: IntPoly::var(0),
                        })),
                    )))),
                ),
            ))))),
        )))),
    )));
    let mut helly_online_lia = compile_online_lia(&helly_lia_f).expect("compile helly lia");
    assert_eq!(helly_online_lia.initial_route(), OnlineLiaRoute::LiaHellyWindow);
    let helly_lia_plan = compile_lia(&helly_lia_f).expect("compile_lia helly");
    let mut s0 = IntSnapshot::new();
    s0.insert("0", vec![vec![ExactInt::from_i64(2), ExactInt::from_i64(4)]]);
    let mut s1 = IntSnapshot::new();
    s1.insert("0", vec![vec![ExactInt::from_i64(3), ExactInt::from_i64(3)]]); // odd singleton trap -> Unsat!
    let mut s2 = IntSnapshot::new();
    s2.insert("0", vec![vec![ExactInt::from_i64(4), ExactInt::from_i64(6)]]);
    let mut s3 = IntSnapshot::new();
    s3.insert("0", vec![vec![ExactInt::from_i64(4), ExactInt::from_i64(6)]]); // s1 expired at ts=4 -> Sat!
    let helly_lia_trace = IntIndexedTrace::try_new(
        vec![
            ExactRat::from_i64(0),
            ExactRat::from_i64(1),
            ExactRat::from_i64(2),
            ExactRat::from_i64(4),
        ],
        vec![s0, s1, s2, s3],
        0,
    )
    .expect("helly_lia_trace");
    for i in 0..helly_lia_trace.len() {
        let on_v = helly_online_lia
            .step(helly_lia_trace.ts()[i].clone(), helly_lia_trace.snapshots()[i].clone())
            .expect("helly online lia step");
        let ref_v = eval_lia_plan(&helly_lia_plan, &helly_lia_trace, i, &[]);
        assert_eq!(on_v, ref_v, "LiaHellyWindow mismatch @ {i}");
        assert!(!helly_online_lia.in_fallback());
    }

    // 3. End-to-end run_bench_rq2 across windows [5, 10, 600] checking all CSV rows report real 0 mismatch.
    let tmp = std::env::temp_dir().join(format!(
        "crv_smt_round2_rq2_{}_{}",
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
            windows: vec![5, 10, 600],
            events: 35,
            tail_events: 20,
            timeout_ms: 500,
            rebuild_factor: 2,
        },
        &tmp,
        Some(Path::new(env!("CARGO_BIN_EXE_crv-smt-baseline"))),
    )
    .expect("run_bench_rq2");

    let csv_body = fs::read_to_string(tmp.join("rq2_window_scaling.csv")).expect("read rq2 csv");
    assert!(
        csv_body.lines().next().is_some_and(|l| l.starts_with("# provenance: ")),
        "expected `# provenance:` header in rq2_window_scaling.csv"
    );
    let lines: Vec<&str> = csv_body
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .collect();
    assert!(lines.len() > 1, "expected CSV data rows");
    let hdr: Vec<&str> = lines[0].split(',').collect();
    assert_eq!(hdr.len(), 15, "expected 15 columns in header `{}`", lines[0]);
    assert!(hdr.contains(&"peak_rss_mib"));
    assert!(!hdr.contains(&"peak_rss_mb"));
    assert!(hdr.contains(&"z3_peak_hwm_mib"));
    let idx = |name: &str| hdr.iter().position(|&c| c == name).unwrap();

    let mut seen_cross_agentic_600 = false;
    let mut seen_split_agentic_600 = false;
    let mut seen_cross_z3 = 0usize;
    let mut seen_split_z3 = 0usize;
    for row in &lines[1..] {
        let cols: Vec<&str> = row.split(',').collect();
        assert_eq!(cols.len(), hdr.len(), "expected {} columns in `{row}`", hdr.len());
        let ev_count: usize = cols[idx("events")].parse().expect("events usize");
        let mismatch: usize = cols[idx("parity_mismatch")].parse().expect("parity_mismatch usize");
        assert!(ev_count > 0, "expected non-zero events in `{row}`");
        assert_eq!(mismatch, 0, "expected 0 parity mismatch in `{row}`");
        if cols[idx("engine")] == "agentic-rv" {
            assert_eq!(cols[idx("z3_peak_hwm_mib")], "NA");
        } else {
            let hwm: f64 = cols[idx("z3_peak_hwm_mib")].parse().expect("z3_peak_hwm_mib f64");
            assert!(hwm > 0.0 && hwm.is_finite());
        }
        if cols[idx("workload")] == "Q-CROSS"
            && cols[idx("engine")] == "agentic-rv"
            && cols[idx("window_size")] == "600"
        {
            seen_cross_agentic_600 = true;
        }
        if cols[idx("workload")] == "Q-SPLIT"
            && cols[idx("engine")] == "agentic-rv"
            && cols[idx("window_size")] == "600"
        {
            seen_split_agentic_600 = true;
        }
        if cols[idx("workload")] == "Q-CROSS" && cols[idx("engine")] == "Z3-Inc-QF" {
            seen_cross_z3 += 1;
        }
        if cols[idx("workload")] == "Q-SPLIT" && cols[idx("engine")] == "Z3-Inc-QE" {
            seen_split_z3 += 1;
        }
    }
    assert!(seen_cross_agentic_600, "missing Q-CROSS agentic-rv w=600 row");
    assert!(seen_split_agentic_600, "missing Q-SPLIT agentic-rv w=600 row");
    assert_eq!(seen_cross_z3, 3, "expected 3 Q-CROSS z3-inc-qf rows");
    assert_eq!(seen_split_z3, 2, "expected 2 Q-SPLIT z3-inc-qe rows (w<=500)");

    let _ = fs::remove_dir_all(&tmp);
}
