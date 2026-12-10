use std::time::Instant;

use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Interval, Poly, RightBound, Snapshot, compile_lra,
    try_eval_plan,
};
use crv_cuda::HellyEventInput;
use crv_smt_baseline::ast_bridge::{
    core_formula_to_z3_ast, int_formula_to_z3_ast, translate_core_formula,
    translate_core_snapshot, translate_int_formula,
};
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig, Z3Logic, Z3Mode};
use z3::{SatResult, Solver, ast::{Int, Real}};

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

fn solver_is_sat(ast: &z3::ast::Bool) -> bool {
    let s = Solver::new();
    s.assert(ast);
    s.check() == SatResult::Sat
}

#[test]
fn round9_m3_quantifier_capture_avoided_with_fresh_consts() {
    // M3: `∃y. y != e` where free variable `e` is explicitly named `"zs_0"`, `"z_0"`, `"iz_0"`.
    let real_exists_neq = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(
        ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(0),
            rhs: Poly::var(1),
        },
    )))));
    let snap = Snapshot::new();
    let real_trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![snap.clone()], 0)
        .expect("real_trace");

    // 1. translate_core_snapshot with e = Real::new_const("zs_0")
    let e_zs0 = Real::new_const("zs_0");
    let mut d1 = 0usize;
    let ast_snap = translate_core_snapshot(&real_exists_neq, &snap, 0, &[], &[e_zs0], &mut d1)
        .expect("translate_core_snapshot");
    assert!(
        solver_is_sat(&ast_snap),
        "translate_core_snapshot must not capture free Real(\"zs_0\")"
    );

    // 2. translate_core_formula with e = Real::new_const("z_0")
    let e_z0 = Real::new_const("z_0");
    let mut d2 = 0usize;
    let ast_core = translate_core_formula(&real_exists_neq, &real_trace, 0, &[e_z0], &mut d2)
        .expect("translate_core_formula");
    assert!(
        solver_is_sat(&ast_core),
        "translate_core_formula must not capture free Real(\"z_0\")"
    );

    // 3. translate_int_formula with e = Int::new_const("iz_0")
    let int_exists_neq = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(
        IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::var(0),
            rhs: IntPoly::var(1),
        },
    )))));
    let int_trace = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
        .expect("int_trace");
    let e_iz0 = Int::new_const("iz_0");
    let mut d3 = 0usize;
    let ast_int = translate_int_formula(&int_exists_neq, &int_trace, 0, &[e_iz0], &mut d3)
        .expect("translate_int_formula");
    assert!(
        solver_is_sat(&ast_int),
        "translate_int_formula must not capture free Int(\"iz_0\")"
    );
}

#[test]
fn round9_m2_depth_usize_max_does_not_overflow_or_wrap() {
    let f = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(0),
        rhs: Poly::constant(ExactRat::from_i64(7)),
    })));
    let snap = Snapshot::new();
    let trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![snap.clone()], 0).expect("trace");

    let mut depth = usize::MAX;
    let ast_snap = translate_core_snapshot(&f, &snap, 0, &[], &[], &mut depth)
        .expect("translate_core_snapshot with depth=usize::MAX");
    assert_eq!(depth, usize::MAX);
    assert!(solver_is_sat(&ast_snap));

    let mut depth2 = usize::MAX;
    let ast_core = translate_core_formula(&f, &trace, 0, &[], &mut depth2)
        .expect("translate_core_formula with depth=usize::MAX");
    assert_eq!(depth2, usize::MAX);
    assert!(solver_is_sat(&ast_core));

    let (_sk, ast_top) = core_formula_to_z3_ast(&f, &trace, 0, &[], true)
        .expect("core_formula_to_z3_ast");
    assert!(solver_is_sat(&ast_top));

    let int_f = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::var(0),
        rhs: IntPoly::constant(ExactInt::from_i64(7)),
    })));
    let int_trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
            .expect("int_trace");
    let mut depth3 = usize::MAX;
    let ast_int = translate_int_formula(&int_f, &int_trace, 0, &[], &mut depth3)
        .expect("translate_int_formula with depth=usize::MAX");
    assert_eq!(depth3, usize::MAX);
    assert!(solver_is_sat(&ast_int));
    let (_isk, ast_int_top) = int_formula_to_z3_ast(&int_f, &int_trace, 0, &[], true)
        .expect("int_formula_to_z3_ast");
    assert!(solver_is_sat(&ast_int_top));
}

#[test]
fn round9_m4_step_since_shared_retranslates_surviving_slots_on_env_change() {
    // M4 exact scenario: `∃x. true S_[1, 1] (e = 1)`
    // Under dynamic external `env = &[e]`:
    //   e: 0 -> 1 => Unsat, then Sat
    //   e: 1 -> 0 => Unsat, then Unsat
    //   e: 1 -> 1 => Unsat, then Sat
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
    let rhs = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(1),
        rhs: Poly::constant(ExactRat::one()),
    });
    let full = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv.clone(),
        Box::new(lhs.clone()),
        Box::new(rhs.clone()),
    )));
    let trace = IndexedTrace::try_new(
        vec![ExactRat::zero(), ExactRat::one()],
        vec![Snapshot::new(), Snapshot::new()],
        0,
    )
    .expect("trace");
    let plan = compile_lra(&full).expect("compile_lra");

    for (e0, e1, exp1) in [
        (ExactRat::zero(), ExactRat::one(), StepVerdict::Sat),
        (ExactRat::one(), ExactRat::zero(), StepVerdict::Unsat),
        (ExactRat::one(), ExactRat::one(), StepVerdict::Sat),
    ] {
        // Whole-trace ground truth at anchor=1 evaluated with env=[e1]
        assert_eq!(
            try_eval_plan(&plan, &trace, 1, &[e1.clone()]),
            Ok(exp1 == StepVerdict::Sat)
        );

        let mut prev_rebuilds: Option<usize> = None;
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
                    &[e0.clone()],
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
                    &[],
                    &[e1.clone()],
                ),
                Ok(exp1),
                "env transition ({e0} -> {e1}) failed under {mode:?}"
            );
            // Semantics-preserving rebuild on env change must not diverge GC rebuild_count between IncQf/IncQe
            match prev_rebuilds {
                None => prev_rebuilds = Some(mon.rebuild_count()),
                Some(r) => assert_eq!(mon.rebuild_count(), r),
            }
        }
    }
}

#[test]
fn round9_m5_incremental_adom_256_steps_fast_without_ex_adom_and_with_ex_adom() {
    let iv_0_0 = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::zero()),
        left_open: false,
        right_open: false,
    };
    let true_atom = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::constant(ExactRat::zero()),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let rhs_ex_adom = CoreFormula::ExAdom(Box::new(CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(0),
        rhs: Poly::constant(ExactRat::from_i64(255)),
    })));
    let snap = Snapshot::new();

    // Case 1: 256 steps growing adom WITHOUT ExAdom (O(n log n), zero Vec rebuilds)
    let t0 = Instant::now();
    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        for i in 0..256i64 {
            assert_eq!(
                mon.step_since_shared(
                    ExactRat::from_i64(i),
                    &iv_0_0,
                    &true_atom,
                    &true_atom,
                    &snap,
                    &[ExactRat::from_i64(i)],
                    &[],
                ),
                Ok(StepVerdict::Sat)
            );
        }
    }
    assert!(
        t0.elapsed().as_secs_f64() < 5.0,
        "256-step adom growth without ExAdom took too long: {:?}",
        t0.elapsed()
    );

    // Case 2: 256 steps growing adom WITH ExAdom in [0, 0] window (`255` hits at final step!)
    let t1 = Instant::now();
    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        let mut mon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        for i in 0..256i64 {
            let expected = if i == 255 {
                StepVerdict::Sat
            } else {
                StepVerdict::Unsat
            };
            assert_eq!(
                mon.step_since_shared(
                    ExactRat::from_i64(i),
                    &iv_0_0,
                    &true_atom,
                    &rhs_ex_adom,
                    &snap,
                    &[ExactRat::from_i64(i)],
                    &[],
                ),
                Ok(expected)
            );
        }
    }
    assert!(
        t1.elapsed().as_secs_f64() < 5.0,
        "256-step adom growth with ExAdom in [0,0] took too long: {:?}",
        t1.elapsed()
    );
}

#[test]
fn round9_m8_zero_modulus_congr_and_oob_vars_rejected_atomically() {
    let zero_mod_congr = IntFormula::Atom(IntArithAtom::Congr {
        expr: IntPoly::constant(ExactInt::zero()),
        modulus: 0,
        rem: ExactInt::zero(),
    });
    let neg_zero_mod = IntFormula::Neg(Box::new(zero_mod_congr.clone()));
    let oob_int_var = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::var(2),
        rhs: IntPoly::constant(ExactInt::zero()),
    });
    let valid_int = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::constant(ExactInt::zero()),
        rhs: IntPoly::constant(ExactInt::zero()),
    });
    let int_trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
            .expect("int_trace");

    let oob_core_var = CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(2),
        rhs: Poly::constant(ExactRat::zero()),
    });
    let real_trace =
        IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("real_trace");
    let true_helly = HellyEventInput {
        guard_ok: true,
        lowers: vec![],
        uppers: vec![],
        excluded: vec![],
    };
    let iv_0_1 = Interval {
        left: ExactRat::zero(),
        right: RightBound::Finite(ExactRat::one()),
        left_open: false,
        right_open: false,
    };

    for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
        // 1. try_step_int_at rejects `0 ≡ 0 mod 0`, `¬(0 ≡ 0 mod 0)`, and oob var without side effects
        let mut imon = IncrementalZ3Monitor::new(mode_cfg_int(mode));
        assert!(imon.try_step_int_at(&zero_mod_congr, &int_trace, 0, &[]).is_err());
        assert!(imon.try_step_int_at(&neg_zero_mod, &int_trace, 0, &[]).is_err());
        assert!(imon.try_step_int_at(&oob_int_var, &int_trace, 0, &[]).is_err());
        assert_eq!(imon.next_event_id(), 0);
        assert_eq!(imon.active_len(), 0);
        assert_eq!(imon.recorder().total_events, 0);

        // Uncommitted mode still accepts valid Helly or valid IntTrace step cleanly!
        assert_eq!(
            imon.try_step_int_at(&valid_int, &int_trace, 0, &[]),
            Ok(StepVerdict::Sat)
        );
        assert_eq!(imon.next_event_id(), 1);

        let mut imon2 = IncrementalZ3Monitor::new(mode_cfg_int(mode));
        assert!(imon2.try_step_int_at(&zero_mod_congr, &int_trace, 0, &[]).is_err());
        assert_eq!(
            imon2.step_helly_event(ExactRat::zero(), &iv_0_1, &true_helly),
            Ok(StepVerdict::Sat)
        );

        // 2. try_step_core_at rejects oob var cleanly
        let mut rmon = IncrementalZ3Monitor::new(mode_cfg_real(mode));
        assert!(rmon.try_step_core_at(&oob_core_var, &real_trace, 0, &[]).is_err());
        assert_eq!(rmon.next_event_id(), 0);
        assert_eq!(rmon.recorder().total_events, 0);
    }
}
