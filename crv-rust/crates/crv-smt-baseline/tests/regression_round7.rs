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
fn round7_committed_mode_rejects_cross_api_mixing_and_act0_leakage() {
    let iv_0_1 = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::one()),
        left_open: false,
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

    // Exact Round-7 #4 formula: Once_[0, 1](∃x. Tp(x)) on timestamps [0, 1].
    let once_tp = CoreFormula::Once(
        iv_0_1.clone(),
        Box::new(CoreFormula::ExR(Box::new(CoreFormula::Tp(0)))),
    );
    let real_trace = IndexedTrace::try_new(
        vec![ExactRat::zero(), ExactRat::one()],
        vec![Snapshot::new(), Snapshot::new()],
        0,
    )
    .expect("real_trace");
    let true_core = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let int_true = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::constant(ExactInt::zero()),
        rhs: IntPoly::constant(ExactInt::zero()),
    });
    let int_trace = IntIndexedTrace::try_new(
        vec![ExactRat::zero(), ExactRat::one()],
        vec![IntSnapshot::new(), IntSnapshot::new()],
        0,
    )
    .expect("int_trace");
    let snap = Snapshot::new();

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        // 1. Exact Round-7 #4 reproduction: Helly false guard at ts=0 -> reject CoreTrace/IntTrace/SinceShared at ts=1
        let mut mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            mon.step_helly_event(ExactRat::zero(), &iv_0_1, &false_helly),
            Ok(StepVerdict::Unsat)
        );
        let retired_before = mon.retired_count();
        assert_eq!(mon.next_event_id(), 1);
        assert_eq!(mon.active_len(), 1);
        assert_eq!(mon.recorder().total_events, 1);

        assert!(mon.try_step_core_at(&once_tp, &real_trace, 1, &[]).is_err());
        assert_eq!(
            mon.step_core_at(&once_tp, &real_trace, 1, &[]),
            StepVerdict::Unknown,
            "step_core_at must NOT leak act_0 to return Unsat ({mode:?})"
        );
        assert!(mon.try_step_int_at(&int_true, &int_trace, 1, &[]).is_err());
        assert_eq!(
            mon.step_int_at(&int_true, &int_trace, 1, &[]),
            StepVerdict::Unknown
        );
        assert!(
            mon.step_since_shared(ExactRat::one(), &iv_0_1, &true_core, &true_core, &snap, &[], &[])
                .is_err()
        );

        // Zero state/metrics pollution after cross-API rejections
        assert_eq!(mon.next_event_id(), 1);
        assert_eq!(mon.active_len(), 1);
        assert_eq!(mon.retired_count(), retired_before);
        assert_eq!(mon.recorder().total_events, 1);
        assert_eq!(mon.recorder().timeout_events, 0);

        // Original monitor still continues cleanly on Helly
        assert_eq!(
            mon.step_helly_event(ExactRat::one(), &iv_0_1, &true_helly),
            Ok(StepVerdict::Unsat)
        );
        assert_eq!(
            mon.step_helly_event(ExactRat::from_i64(3), &iv_0_1, &true_helly),
            Ok(StepVerdict::Sat)
        );

        // 2. Fresh monitor running `Once_[0,1](∃x. Tp(x))` via step_core_at / try_step_core_at returns Sat
        let mut core_mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            core_mon.try_step_core_at(&once_tp, &real_trace, 0, &[]),
            Ok(StepVerdict::Sat)
        );
        assert_eq!(
            core_mon.try_step_core_at(&once_tp, &real_trace, 1, &[]),
            Ok(StepVerdict::Sat)
        );
        // CoreTrace rejects mixing into Helly, SinceShared, IntTrace
        assert!(
            core_mon
                .step_helly_event(ExactRat::from_i64(2), &iv_0_1, &true_helly)
                .is_err()
        );
        assert!(
            core_mon
                .step_since_shared(
                    ExactRat::from_i64(2),
                    &iv_0_1,
                    &true_core,
                    &true_core,
                    &snap,
                    &[],
                    &[]
                )
                .is_err()
        );
        assert!(
            core_mon
                .try_step_int_at(&int_true, &int_trace, 1, &[])
                .is_err()
        );
        assert_eq!(core_mon.next_event_id(), 2);

        // 3. IntTrace locks mode & rejects Helly/SinceShared/CoreTrace
        let mut int_mon = IncrementalZ3Monitor::new(mode_cfg_int(mode));
        assert_eq!(
            int_mon.try_step_int_at(&int_true, &int_trace, 0, &[]),
            Ok(StepVerdict::Sat)
        );
        assert!(
            int_mon
                .step_helly_event(ExactRat::one(), &iv_0_1, &true_helly)
                .is_err()
        );
        assert!(
            int_mon
                .step_since_shared(ExactRat::one(), &iv_0_1, &true_core, &true_core, &snap, &[], &[])
                .is_err()
        );
        assert!(int_mon.try_step_core_at(&once_tp, &real_trace, 1, &[]).is_err());

        // 4. SinceShared locks mode & rejects Helly/CoreTrace/IntTrace
        let mut since_mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            since_mon.step_since_shared(
                ExactRat::zero(),
                &iv_0_1,
                &true_core,
                &true_core,
                &snap,
                &[],
                &[]
            ),
            Ok(StepVerdict::Sat)
        );
        assert!(
            since_mon
                .step_helly_event(ExactRat::one(), &iv_0_1, &true_helly)
                .is_err()
        );
        assert!(since_mon.try_step_core_at(&once_tp, &real_trace, 1, &[]).is_err());
        assert!(since_mon.try_step_int_at(&int_true, &int_trace, 1, &[]).is_err());

        // 5. Rejected pre-validation on fresh monitor does NOT lock `committed_mode` or pollute `metrics`
        let mut blank = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert!(blank.try_step_core_at(&once_tp, &real_trace, 2, &[]).is_err());
        assert_eq!(
            blank.step_core_at(&once_tp, &real_trace, 2, &[]),
            StepVerdict::Unknown
        );
        assert_eq!(blank.next_event_id(), 0);
        assert_eq!(blank.recorder().total_events, 0);
        assert_eq!(blank.recorder().timeout_events, 0);
        // Still uncommitted -> Helly can now claim it!
        assert_eq!(
            blank.step_helly_event(ExactRat::zero(), &iv_0_1, &true_helly),
            Ok(StepVerdict::Sat)
        );
    }

    // 6. Out-of-range IntTrace anchor also leaves `committed_mode` and `metrics` completely untouched
    let mut int_blank = IncrementalZ3Monitor::new(mode_cfg_int(Z3Mode::IncQf));
    assert!(int_blank.try_step_int_at(&int_true, &int_trace, 2, &[]).is_err());
    assert_eq!(
        int_blank.step_int_at(&int_true, &int_trace, 2, &[]),
        StepVerdict::Unknown
    );
    assert_eq!(int_blank.next_event_id(), 0);
    assert_eq!(int_blank.recorder().total_events, 0);
    assert_eq!(int_blank.recorder().timeout_events, 0);
    assert_eq!(
        int_blank.step_helly_event(ExactRat::zero(), &iv_0_1, &true_helly),
        Ok(StepVerdict::Sat)
    );
}

#[test]
fn round7_unbounded_interval_ignores_right_open_across_all_modes_and_apis() {
    let iv_inf_true = Interval::unbounded(ExactRat::zero(), false); // right_open = true
    let iv_inf_false = Interval {
        left: ExactRat::zero(),
        right: RightBound::Infinite,
        left_open: false,
        right_open: false,
    };
    let iv_left_open = Interval::unbounded(ExactRat::zero(), true);
    let iv_shifted_left = Interval::unbounded(ExactRat::one(), false);
    let iv_finite = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(5)),
        left_open: false,
        right_open: false,
    };

    let true_helly = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![],
    };
    let true_core = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let snap = Snapshot::new();

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        // 1. step_helly_event: Interval::unbounded(0, false) -> right_open=false -> succeeds!
        let mut h_mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            h_mon.step_helly_event(ExactRat::zero(), &iv_inf_true, &true_helly),
            Ok(StepVerdict::Sat)
        );
        assert_eq!(
            h_mon.step_helly_event(ExactRat::one(), &iv_inf_false, &true_helly),
            Ok(StepVerdict::Sat)
        );
        // Changing left_open, left endpoint, or switching to Finite must still error
        assert!(
            h_mon
                .step_helly_event(ExactRat::from_i64(2), &iv_left_open, &true_helly)
                .is_err()
        );
        assert!(
            h_mon
                .step_helly_event(ExactRat::from_i64(2), &iv_shifted_left, &true_helly)
                .is_err()
        );
        assert!(
            h_mon
                .step_helly_event(ExactRat::from_i64(2), &iv_finite, &true_helly)
                .is_err()
        );

        // 2. step_since_shared: Interval::unbounded(0, false) -> right_open=false -> succeeds!
        let mut s_mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            s_mon.step_since_shared(
                ExactRat::zero(),
                &iv_inf_true,
                &true_core,
                &true_core,
                &snap,
                &[],
                &[],
            ),
            Ok(StepVerdict::Sat)
        );
        assert_eq!(
            s_mon.step_since_shared(
                ExactRat::one(),
                &iv_inf_false,
                &true_core,
                &true_core,
                &snap,
                &[],
                &[],
            ),
            Ok(StepVerdict::Sat)
        );
        assert!(
            s_mon
                .step_since_shared(
                    ExactRat::from_i64(2),
                    &iv_left_open,
                    &true_core,
                    &true_core,
                    &snap,
                    &[],
                    &[],
                )
                .is_err()
        );
        assert!(
            s_mon
                .step_since_shared(
                    ExactRat::from_i64(2),
                    &iv_shifted_left,
                    &true_core,
                    &true_core,
                    &snap,
                    &[],
                    &[],
                )
                .is_err()
        );
        assert!(
            s_mon
                .step_since_shared(
                    ExactRat::from_i64(2),
                    &iv_finite,
                    &true_core,
                    &true_core,
                    &snap,
                    &[],
                    &[],
                )
                .is_err()
        );
    }
}
