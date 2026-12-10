use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Interval, Poly, RightBound, Snapshot,
};
use crv_cuda::HellyEventInput;
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig, Z3Logic, Z3Mode};

fn mode_cfg_real(mode: Z3Mode) -> Z3BaselineConfig {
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

fn mode_cfg_int(mode: Z3Mode) -> Z3BaselineConfig {
    Z3BaselineConfig {
        mode,
        logic: if mode == Z3Mode::IncQf {
            Z3Logic::QfLia
        } else {
            Z3Logic::Lia
        },
        rebuild_factor: 2,
        min_rebuild_cap: 4,
        timeout_ms: 2000,
    }
}

#[test]
fn round6_committed_horizon_locks_fixed_window_in_step_helly_and_since_shared() {
    let iv_0_0 = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::zero()),
        left_open: false,
        right_open: false,
    };
    let iv_0_2 = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(2)),
        left_open: false,
        right_open: false,
    };
    let iv_0_2_unreduced = Interval {
        left: ExactRat::Small { num: 0, den: 2 },
        right: RightBound::Finite(ExactRat::Small { num: 4, den: 2 }),
        left_open: false,
        right_open: false,
    };
    let iv_0_2_left_open = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(2)),
        left_open: true,
        right_open: false,
    };

    let false_helly = HellyEventInput {
        guard_ok: false,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![],
    };
    let true_helly = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![],
    };

    let false_core = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::one()),
    });
    let true_core = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let nested_once = CoreFormula::Once(iv_0_0.clone(), Box::new(true_core.clone()));
    let empty_snap = Snapshot::new();

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        // 1. Round-6 #3 reproduction on step_helly_event:
        //    [0, 0] (ts=0, false) -> Ok(Unsat)
        //    [0, 0] (ts=1, true)  -> Ok(Sat) (event 0 retired)
        //    [0, 2] (ts=2, true)  -> Err("...requires a fixed window horizon...") & zero state mutation!
        let mut h_mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            h_mon.step_helly_event(ExactRat::from_i64(0), &iv_0_0, &false_helly),
            Ok(StepVerdict::Unsat)
        );
        assert_eq!(
            h_mon.step_helly_event(ExactRat::from_i64(1), &iv_0_0, &true_helly),
            Ok(StepVerdict::Sat)
        );
        let active_before = h_mon.active_len();
        let retired_before = h_mon.retired_count();
        let next_before = h_mon.next_event_id();
        let total_before = h_mon.recorder().total_events;

        let err = h_mon
            .step_helly_event(ExactRat::from_i64(2), &iv_0_2, &true_helly)
            .expect_err("widening horizon [0,0] -> [0,2] must fail");
        assert!(
            err.contains("requires a fixed window horizon"),
            "unexpected error message: {err}"
        );
        assert_eq!(h_mon.active_len(), active_before);
        assert_eq!(h_mon.retired_count(), retired_before);
        assert_eq!(h_mon.next_event_id(), next_before);
        assert_eq!(h_mon.recorder().total_events, total_before);

        // Retrying ts=2 with the committed [0, 0] horizon still succeeds cleanly
        assert_eq!(
            h_mon.step_helly_event(ExactRat::from_i64(2), &iv_0_0, &true_helly),
            Ok(StepVerdict::Sat)
        );

        // Replay the same (false, true, true) events with fixed [0, 2] -> Ok(Unsat) at ts=2,
        // and mathematically equal unreduced 0/2..4/2 at ts=3 still matches [0, 2], while (0, 2] is rejected!
        let mut h_fixed = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            h_fixed.step_helly_event(ExactRat::from_i64(0), &iv_0_2, &false_helly),
            Ok(StepVerdict::Unsat)
        );
        assert_eq!(
            h_fixed.step_helly_event(ExactRat::from_i64(1), &iv_0_2, &true_helly),
            Ok(StepVerdict::Unsat)
        );
        assert_eq!(
            h_fixed.step_helly_event(ExactRat::from_i64(2), &iv_0_2, &true_helly),
            Ok(StepVerdict::Unsat)
        );
        assert_eq!(
            h_fixed.step_helly_event(ExactRat::from_i64(3), &iv_0_2_unreduced, &true_helly),
            Ok(StepVerdict::Sat)
        );
        assert!(
            h_fixed
                .step_helly_event(ExactRat::from_i64(4), &iv_0_2_left_open, &true_helly)
                .is_err()
        );

        // 2. Round-6 #3 reproduction on step_since_shared:
        //    First a failed translation must NOT lock committed_horizon, then [0,0] -> [0,0] -> [0,2] fails on step 2.
        let mut s_mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert!(
            s_mon
                .step_since_shared(
                    ExactRat::zero(),
                    &iv_0_0,
                    &nested_once,
                    &true_core,
                    &empty_snap,
                    &[],
                    &[],
                )
                .is_err()
        );
        // Failed first call did NOT lock [0, 0]; monitor can still commit [0, 0] or [0, 2].
        assert_eq!(
            s_mon.step_since_shared(
                ExactRat::from_i64(0),
                &iv_0_0,
                &true_core,
                &false_core,
                &empty_snap,
                &[],
                &[],
            ),
            Ok(StepVerdict::Unsat)
        );
        assert_eq!(
            s_mon.step_since_shared(
                ExactRat::from_i64(1),
                &iv_0_0,
                &true_core,
                &true_core,
                &empty_snap,
                &[],
                &[],
            ),
            Ok(StepVerdict::Sat)
        );
        let s_active = s_mon.active_len();
        let s_retired = s_mon.retired_count();
        let s_next = s_mon.next_event_id();
        let s_total = s_mon.recorder().total_events;
        let s_err = s_mon
            .step_since_shared(
                ExactRat::from_i64(2),
                &iv_0_2,
                &true_core,
                &true_core,
                &empty_snap,
                &[],
                &[],
            )
            .expect_err("widening horizon in step_since_shared must fail");
        assert!(s_err.contains("requires a fixed window horizon"));
        assert_eq!(s_mon.active_len(), s_active);
        assert_eq!(s_mon.retired_count(), s_retired);
        assert_eq!(s_mon.next_event_id(), s_next);
        assert_eq!(s_mon.recorder().total_events, s_total);

        // Fixed [0, 2] on Since(true_core, false_core) -> (true, false, false) stays Unsat at ts=0..2
        // (matching `true S_[0,2] false` which needs β=true at some anchor in [0,2]):
        // Test with β=true at ts=0, then α=true, β=false -> fixed [0,2] stays Sat at ts=2,
        // while [0,0] would retire ts=0 at ts=1!
        let mut s_fixed = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            s_fixed.step_since_shared(
                ExactRat::from_i64(0),
                &iv_0_2,
                &true_core,
                &true_core,
                &empty_snap,
                &[],
                &[],
            ),
            Ok(StepVerdict::Sat)
        );
        assert_eq!(
            s_fixed.step_since_shared(
                ExactRat::from_i64(1),
                &iv_0_2,
                &true_core,
                &false_core,
                &empty_snap,
                &[],
                &[],
            ),
            Ok(StepVerdict::Sat)
        );
        assert_eq!(
            s_fixed.step_since_shared(
                ExactRat::from_i64(2),
                &iv_0_2_unreduced,
                &true_core,
                &false_core,
                &empty_snap,
                &[],
                &[],
            ),
            Ok(StepVerdict::Sat)
        );
    }
}

#[test]
fn round6_out_of_range_anchor_in_step_core_and_int_does_not_panic_or_advance_event_id() {
    let real_f = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let real_trace =
        IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("real trace");

    let int_f = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::constant(ExactInt::zero()),
        rhs: IntPoly::constant(ExactInt::zero()),
    });
    let int_trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
            .expect("int trace");

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut core_mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            core_mon.step_core_at(&real_f, &real_trace, 1, &[]),
            StepVerdict::Unknown
        );
        assert_eq!(core_mon.next_event_id(), 0);
        assert_eq!(core_mon.active_len(), 0);
        assert_eq!(core_mon.retired_count(), 0);
        // Valid index 0 works cleanly right afterwards with event_id starting at 0 -> 1
        assert_eq!(
            core_mon.step_core_at(&real_f, &real_trace, 0, &[]),
            StepVerdict::Sat
        );
        assert_eq!(core_mon.next_event_id(), 1);

        let mut int_mon = IncrementalZ3Monitor::new(mode_cfg_int(mode));
        assert_eq!(
            int_mon.step_int_at(&int_f, &int_trace, 1, &[]),
            StepVerdict::Unknown
        );
        assert_eq!(int_mon.next_event_id(), 0);
        assert_eq!(int_mon.active_len(), 0);
        assert_eq!(int_mon.retired_count(), 0);
        assert_eq!(
            int_mon.step_int_at(&int_f, &int_trace, 0, &[]),
            StepVerdict::Sat
        );
        assert_eq!(int_mon.next_event_id(), 1);
    }
}
