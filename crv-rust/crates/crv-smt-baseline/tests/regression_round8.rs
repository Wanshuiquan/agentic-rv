use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactRat, IndexedTrace, Interval, Poly, RightBound, Snapshot,
    compile_lra, try_eval_plan,
};
use crv_cuda::HellyEventInput;
use crv_smt_baseline::ast_bridge::translate_core_snapshot;
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig, Z3Logic, Z3Mode};
use z3::ast::Real;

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

#[test]
fn round8_since_shared_growing_adom_retranslates_surviving_ex_adom_slots() {
    // Round-8 #3 exact scenario:
    // ∃x. true S_[1, 1] (∃y∈adom. y = 1)
    // t=0: R={}, adom=[] -> Unsat
    // t=1: R={1}, adom=[1] -> Sat (anchor at t=0 must be re-translated under cumulative adom=[1]!)
    let iv = Interval {
        left: ExactRat::one(),
        right: RightBound::Finite(ExactRat::one()),
        left_open: false,
        right_open: false,
    };
    let lhs = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let rhs = CoreFormula::ExAdom(Box::new(CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(0),
        rhs: Poly::constant(ExactRat::one()),
    })));
    let full = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv.clone(),
        Box::new(lhs.clone()),
        Box::new(rhs.clone()),
    )));

    let mut s1 = Snapshot::new();
    s1.insert("R", vec![vec![ExactRat::one()]]);
    let trace = IndexedTrace::try_new(
        vec![ExactRat::zero(), ExactRat::one()],
        vec![Snapshot::new(), s1],
        0,
    )
    .expect("trace");
    let mut whole_trace_z3 = IncrementalZ3Monitor::new(mode_cfg_real(Z3Mode::IncQf));
    let expected: Vec<bool> = (0..trace.ts().len())
        .map(|i| {
            whole_trace_z3
                .step_core_at(&full, &trace, i, &[])
                .as_bool()
                .expect("whole-trace Z3 verdict")
        })
        .collect();
    assert_eq!(expected, vec![false, true]);

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            mon.step_since_shared(
                ExactRat::zero(),
                &iv,
                &lhs,
                &rhs,
                &trace.snapshots()[0],
                &[],
                &[],
            ),
            Ok(StepVerdict::Unsat)
        );
        assert_eq!(
            mon.step_since_shared(
                ExactRat::one(),
                &iv,
                &lhs,
                &rhs,
                &trace.snapshots()[1],
                &[ExactRat::one()],
                &[],
            ),
            Ok(StepVerdict::Sat),
            "growing adom must re-translate surviving slot 0 under {mode:?}"
        );
    }
}

#[test]
fn round8_since_shared_incremental_adom_equivalence_and_monotone_cumulative_union() {
    // Multi-step progressive adom: [] -> [2] -> [2, 1] (and equivalent unreduced [4/2, 2/2] with no extra rebuild)
    // Formula: ∃x. true S_[0, 2] (∃y∈adom. B(y) && y = 1)
    let iv = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::from_i64(2)),
        left_open: false,
        right_open: false,
    };
    let lhs = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let rhs = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "B".to_string(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::one()),
        })),
    )));
    let full = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv.clone(),
        Box::new(lhs.clone()),
        Box::new(rhs.clone()),
    )));

    // Step 0 has B(1) in snapshot while caller starts with adom=[] -> later steps supply [2] then [2, 1]
    let mut s0 = Snapshot::new();
    s0.insert("B", vec![vec![ExactRat::one()]]);
    let mut s1 = Snapshot::new();
    s1.insert("B", vec![vec![ExactRat::from_i64(2)]]);
    let s2 = Snapshot::new();
    let s3 = Snapshot::new();

    let trace = IndexedTrace::try_new(
        vec![
            ExactRat::from_i64(0),
            ExactRat::from_i64(1),
            ExactRat::from_i64(2),
            ExactRat::from_i64(3),
        ],
        vec![s0, s1, s2, s3],
        0,
    )
    .expect("trace");
    let plan = compile_lra(&full).expect("compile_lra");
    let full_expected: Vec<bool> = (0..trace.ts().len())
        .map(|i| try_eval_plan(&plan, &trace, i, &[]).expect("try_eval_plan"))
        .collect();
    // At t=0,1,2: anchor 0 (`B(1)`) in [0,2]; at t=3: anchor 0 expired!
    assert_eq!(full_expected, vec![true, true, true, false]);

    let step_adoms: [Vec<ExactRat>; 4] = [
        vec![],
        vec![ExactRat::from_i64(2)],
        vec![ExactRat::from_i64(2), ExactRat::one()],
        vec![
            ExactRat::Small { num: 2, den: 2 },
            ExactRat::Small { num: 4, den: 2 },
        ], // mathematically identical to [1, 2], reversed order & unreduced
    ];

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert_eq!(
            mon.step_since_shared(
                trace.ts()[0].clone(),
                &iv,
                &lhs,
                &rhs,
                &trace.snapshots()[0],
                &step_adoms[0],
                &[],
            ),
            Ok(StepVerdict::Unsat)
        );
        assert_eq!(
            mon.step_since_shared(
                trace.ts()[1].clone(),
                &iv,
                &lhs,
                &rhs,
                &trace.snapshots()[1],
                &step_adoms[1],
                &[],
            ),
            Ok(StepVerdict::Unsat)
        );
        // Step 2 adds `1` to adom -> surviving slot 0 (`B(1)`) becomes Sat!
        assert_eq!(
            mon.step_since_shared(
                trace.ts()[2].clone(),
                &iv,
                &lhs,
                &rhs,
                &trace.snapshots()[2],
                &step_adoms[2],
                &[],
            ),
            Ok(StepVerdict::Sat)
        );
        let rebuilds_after_step2 = mon.rebuild_count();
        // Step 3 passes unreduced reordered [2/2, 4/2] == [1, 2] -> NO extra rebuild, and slot 0 expires -> Unsat!
        assert_eq!(
            mon.step_since_shared(
                trace.ts()[3].clone(),
                &iv,
                &lhs,
                &rhs,
                &trace.snapshots()[3],
                &step_adoms[3],
                &[],
            ),
            Ok(StepVerdict::Unsat)
        );
        assert_eq!(
            mon.rebuild_count(),
            rebuilds_after_step2,
            "equivalent reordered unreduced adom must not trigger extra rebuild ({mode:?})"
        );
    }
}

#[test]
fn round8_empty_adom_rejects_nested_temporal_under_ex_adom_atomically() {
    // Round-8 #5 exact scenario:
    // ExAdom(Once_[0, 1](Tp(0))) passed with adom = &[] must STILL reject nested temporal operator!
    let iv_0_1 = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::one()),
        left_open: false,
        right_open: false,
    };
    let true_atom = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let nested_ex_adom = CoreFormula::ExAdom(Box::new(CoreFormula::Once(
        iv_0_1.clone(),
        Box::new(CoreFormula::Tp(0)),
    )));
    let snap = Snapshot::new();
    let true_helly = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![],
    };

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        // 1. Nested temporal inside ExAdom in rhs (and lhs) rejected with adom = &[]
        let mut mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        let err_rhs = mon
            .step_since_shared(
                ExactRat::zero(),
                &iv_0_1,
                &true_atom,
                &nested_ex_adom,
                &snap,
                &[],
                &[],
            )
            .expect_err("ExAdom(Once(..)) with empty adom must fail in rhs");
        assert!(err_rhs.contains("nested temporal"));
        assert_eq!(mon.next_event_id(), 0);
        assert_eq!(mon.active_len(), 0);
        assert_eq!(mon.retired_count(), 0);
        assert_eq!(mon.recorder().total_events, 0);
        assert_eq!(mon.recorder().timeout_events, 0);

        let err_lhs = mon
            .step_since_shared(
                ExactRat::zero(),
                &iv_0_1,
                &nested_ex_adom,
                &true_atom,
                &snap,
                &[],
                &[],
            )
            .expect_err("ExAdom(Once(..)) with empty adom must fail in lhs");
        assert!(err_lhs.contains("nested temporal"));
        assert_eq!(mon.next_event_id(), 0);
        assert_eq!(mon.recorder().total_events, 0);

        // `committed_mode` & `committed_horizon` remain unlocked -> Helly or valid SinceShared can claim!
        assert_eq!(
            mon.step_helly_event(ExactRat::zero(), &iv_0_1, &true_helly),
            Ok(StepVerdict::Sat)
        );

        let mut mon2 = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert!(
            mon2.step_since_shared(
                ExactRat::zero(),
                &iv_0_1,
                &true_atom,
                &nested_ex_adom,
                &snap,
                &[],
                &[],
            )
            .is_err()
        );
        assert_eq!(
            mon2.step_since_shared(
                ExactRat::zero(),
                &iv_0_1,
                &true_atom,
                &true_atom,
                &snap,
                &[],
                &[],
            ),
            Ok(StepVerdict::Sat)
        );

        // 2. Out-of-bounds Tp under empty ExAdom also rejected atomically (Tp(5) >= ext_env.len() + 1)
        let oob_ex_adom = CoreFormula::ExAdom(Box::new(CoreFormula::Tp(5)));
        let mut mon3 = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert!(
            mon3.step_since_shared(
                ExactRat::zero(),
                &iv_0_1,
                &true_atom,
                &oob_ex_adom,
                &snap,
                &[],
                &[],
            )
            .is_err()
        );
        assert_eq!(mon3.next_event_id(), 0);
        assert_eq!(mon3.recorder().total_events, 0);
    }
}

#[test]
fn round8_large_adom_skolem_counter_does_not_trip_ast_depth_and_rejects_malformed_inputs() {
    let true_atom = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    // First ExAdom(ExR(0=0)) increments the Skolem counter `depth` 1025 times (>= 1024);
    // sibling ExAdom(0=0) must NOT be falsely rejected by AST recursion depth validation.
    let sibling_formula = CoreFormula::Conj(
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExR(Box::new(
            true_atom.clone(),
        ))))),
        Box::new(CoreFormula::ExAdom(Box::new(true_atom.clone()))),
    );
    let adom_1025: Vec<ExactRat> = (0..1025).map(|i| ExactRat::from_i64(i)).collect();
    let empty_snap = Snapshot::new();
    let z0 = Real::new_const("z0");
    let mut depth = 0usize;
    let ast = translate_core_snapshot(
        &sibling_formula,
        &empty_snap,
        0,
        &adom_1025,
        &[z0.clone()],
        &mut depth,
    );
    assert!(
        ast.is_some(),
        "sibling ExAdom after >1024 ExR Skolem bumps must translate cleanly"
    );
    assert_eq!(depth, 1025);

    let iv_0_1 = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::one()),
        left_open: false,
        right_open: false,
    };
    let mut mon = IncrementalZ3Monitor::new(mode_cfg_real(Z3Mode::IncQf));
    assert_eq!(
        mon.step_since_shared(
            ExactRat::zero(),
            &iv_0_1,
            &true_atom,
            &sibling_formula,
            &empty_snap,
            &adom_1025,
            &[],
        ),
        Ok(StepVerdict::Sat)
    );

    // Direct translate_core_snapshot calls with malformed `0/0` in adom or snap return `None` cleanly.
    let malformed = ExactRat::Small { num: 0, den: 0 };
    let mut d_bad_adom = 0usize;
    assert!(
        translate_core_snapshot(
            &CoreFormula::ExAdom(Box::new(true_atom)),
            &empty_snap,
            0,
            &[malformed.clone()],
            &[z0.clone()],
            &mut d_bad_adom,
        )
        .is_none()
    );

    let mut bad_snap = Snapshot::new();
    bad_snap.insert("R", vec![vec![malformed]]);
    let mut d_bad_snap = 0usize;
    assert!(
        translate_core_snapshot(
            &CoreFormula::Rel {
                rel: "R".to_string(),
                args: vec![0],
            },
            &bad_snap,
            0,
            &[],
            &[z0],
            &mut d_bad_snap,
        )
        .is_none()
    );
}
