use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Interval, Poly, RightBound, Snapshot,
};
use crv_smt_baseline::ast_bridge::{
    core_formula_to_z3_ast, int_atom_to_bool, int_formula_to_z3_ast, int_poly_to_int, poly_to_real,
    translate_core_formula, translate_core_snapshot, translate_int_formula,
    try_translate_core_snapshot, validate_core_snapshot_shape,
};
use crv_smt_baseline::suite2::{IntFormulaSpec, IntPolySpec};
use crv_smt_baseline::{IncrementalZ3Monitor, StepVerdict, Z3BaselineConfig, Z3Logic, Z3Mode};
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

fn cfg_real(mode: Z3Mode) -> Z3BaselineConfig {
    Z3BaselineConfig {
        mode,
        logic: if mode == Z3Mode::IncQf {
            Z3Logic::QfLra
        } else {
            Z3Logic::Lra
        },
        rebuild_factor: 2,
        min_rebuild_cap: 16,
        timeout_ms: 5000,
    }
}

fn cfg_int(mode: Z3Mode) -> Z3BaselineConfig {
    Z3BaselineConfig {
        mode,
        logic: if mode == Z3Mode::IncQf {
            Z3Logic::QfLia
        } else {
            Z3Logic::Lia
        },
        rebuild_factor: 2,
        min_rebuild_cap: 16,
        timeout_ms: 5000,
    }
}

fn wrap_core_neg(mut f: CoreFormula, layers: usize) -> CoreFormula {
    for _ in 0..layers {
        f = CoreFormula::Neg(Box::new(f));
    }
    f
}

fn wrap_int_neg(mut f: IntFormula, layers: usize) -> IntFormula {
    for _ in 0..layers {
        f = IntFormula::Neg(Box::new(f));
    }
    f
}

fn chain_core_disj(leaf: CoreFormula, tail: CoreFormula, count: usize) -> CoreFormula {
    let mut acc = leaf;
    for _ in 1..count {
        acc = CoreFormula::Disj(Box::new(acc), Box::new(tail.clone()));
    }
    acc
}

fn chain_core_conj(leaf: CoreFormula, tail: CoreFormula, count: usize) -> CoreFormula {
    let mut acc = leaf;
    for _ in 1..count {
        acc = CoreFormula::Conj(Box::new(acc), Box::new(tail.clone()));
    }
    acc
}

fn chain_int_disj(leaf: IntFormula, tail: IntFormula, count: usize) -> IntFormula {
    let mut acc = leaf;
    for _ in 1..count {
        acc = IntFormula::Disj(Box::new(acc), Box::new(tail.clone()));
    }
    acc
}

fn chain_int_conj(leaf: IntFormula, tail: IntFormula, count: usize) -> IntFormula {
    let mut acc = leaf;
    for _ in 1..count {
        acc = IntFormula::Conj(Box::new(acc), Box::new(tail.clone()));
    }
    acc
}

fn chain_poly_add_zeros_plus_one(count: usize) -> Poly {
    let mut acc = Poly::constant(ExactRat::zero());
    for _ in 1..count {
        acc = Poly::Add(Box::new(acc), Box::new(Poly::constant(ExactRat::zero())));
    }
    Poly::Add(Box::new(acc), Box::new(Poly::constant(ExactRat::one())))
}

fn chain_int_poly_add_zeros_plus_one(count: usize) -> IntPoly {
    let mut acc = IntPoly::constant(ExactInt::zero());
    for _ in 1..count {
        acc = IntPoly::Add(Box::new(acc), Box::new(IntPoly::constant(ExactInt::zero())));
    }
    IntPoly::Add(Box::new(acc), Box::new(IntPoly::constant(ExactInt::one())))
}

#[test]
fn round13_major2_deep_32768_neg_chains_core_int_and_since_shared_on_2mib_stack() {
    run_on_2mib_stack("round13_neg_chains", || {
        let iv_0_0 = Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::zero()),
            left_open: false,
            right_open: false,
        };
        let core_atom_true = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::constant(ExactRat::zero()),
            rhs: Poly::constant(ExactRat::zero()),
        });
        let core_prev = CoreFormula::Prev(iv_0_0.clone(), Box::new(core_atom_true.clone()));
        let core_neg_even = wrap_core_neg(core_prev.clone(), DEEP_CHAIN);
        let core_neg_odd = wrap_core_neg(core_prev, DEEP_CHAIN - 1);

        let core_trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");

        let int_atom_true = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::constant(ExactInt::zero()),
            rhs: IntPoly::constant(ExactInt::zero()),
        });
        let int_prev = IntFormula::Prev(iv_0_0.clone(), Box::new(int_atom_true.clone()));
        let int_neg_even = wrap_int_neg(int_prev.clone(), DEEP_CHAIN);
        let int_neg_odd = wrap_int_neg(int_prev, DEEP_CHAIN - 1);

        let int_trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                .expect("int_trace");

        let since_lhs_even = wrap_core_neg(core_atom_true.clone(), DEEP_CHAIN);
        let since_rhs_false = wrap_core_neg(core_atom_true.clone(), DEEP_CHAIN - 1);
        let since_rhs_true = wrap_core_neg(core_atom_true, DEEP_CHAIN);
        let snap = Snapshot::new();

        for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
            let mut rmon = IncrementalZ3Monitor::new(cfg_real(mode));
            assert_eq!(
                rmon.try_step_core_at(&core_neg_even, &core_trace, 0, &[]),
                Ok(StepVerdict::Unsat)
            );
            assert_eq!(
                rmon.try_step_core_at(&core_neg_odd, &core_trace, 0, &[]),
                Ok(StepVerdict::Sat)
            );

            let mut imon = IncrementalZ3Monitor::new(cfg_int(mode));
            assert_eq!(
                imon.try_step_int_at(&int_neg_even, &int_trace, 0, &[]),
                Ok(StepVerdict::Unsat)
            );
            assert_eq!(
                imon.try_step_int_at(&int_neg_odd, &int_trace, 0, &[]),
                Ok(StepVerdict::Sat)
            );

            let mut smon = IncrementalZ3Monitor::new(cfg_real(mode));
            assert_eq!(
                smon.step_since_shared(
                    ExactRat::zero(),
                    &iv_0_0,
                    &since_lhs_even,
                    &since_rhs_false,
                    &snap,
                    &[],
                    &[],
                ),
                Ok(StepVerdict::Unsat)
            );
            assert_eq!(
                smon.step_since_shared(
                    ExactRat::one(),
                    &iv_0_0,
                    &since_lhs_even,
                    &since_rhs_true,
                    &snap,
                    &[],
                    &[],
                ),
                Ok(StepVerdict::Sat)
            );
        }
    });
}

#[test]
fn round13_major2_deep_32768_disj_conj_add_chains_on_2mib_stack() {
    run_on_2mib_stack("round13_nary_collapse", || {
        let iv_0_0 = Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::zero()),
            left_open: false,
            right_open: false,
        };
        let core_true = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::constant(ExactRat::zero()),
            rhs: Poly::constant(ExactRat::zero()),
        });
        let core_false = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::constant(ExactRat::zero()),
            rhs: Poly::constant(ExactRat::one()),
        });
        let core_disj_true = chain_core_disj(core_true.clone(), core_false.clone(), DEEP_CHAIN);
        let core_disj_false = chain_core_disj(core_false.clone(), core_false.clone(), DEEP_CHAIN);
        let core_conj_true = chain_core_conj(core_true.clone(), core_true.clone(), DEEP_CHAIN);
        let core_conj_false = chain_core_conj(core_false, core_true.clone(), DEEP_CHAIN);
        let core_add = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: chain_poly_add_zeros_plus_one(DEEP_CHAIN),
            rhs: Poly::constant(ExactRat::one()),
        });

        let core_trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");

        let int_true = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::constant(ExactInt::zero()),
            rhs: IntPoly::constant(ExactInt::zero()),
        });
        let int_false = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::constant(ExactInt::zero()),
            rhs: IntPoly::constant(ExactInt::one()),
        });
        let int_disj_true = chain_int_disj(int_true.clone(), int_false.clone(), DEEP_CHAIN);
        let int_disj_false = chain_int_disj(int_false.clone(), int_false.clone(), DEEP_CHAIN);
        let int_conj_true = chain_int_conj(int_true.clone(), int_true.clone(), DEEP_CHAIN);
        let int_conj_false = chain_int_conj(int_false, int_true, DEEP_CHAIN);
        let int_add = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: chain_int_poly_add_zeros_plus_one(DEEP_CHAIN),
            rhs: IntPoly::constant(ExactInt::one()),
        });

        let int_trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                .expect("int_trace");
        let snap = Snapshot::new();

        for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
            let mut rmon = IncrementalZ3Monitor::new(cfg_real(mode));
            assert_eq!(rmon.try_step_core_at(&core_disj_true, &core_trace, 0, &[]), Ok(StepVerdict::Sat));
            assert_eq!(rmon.try_step_core_at(&core_disj_false, &core_trace, 0, &[]), Ok(StepVerdict::Unsat));
            assert_eq!(rmon.try_step_core_at(&core_conj_true, &core_trace, 0, &[]), Ok(StepVerdict::Sat));
            assert_eq!(rmon.try_step_core_at(&core_conj_false, &core_trace, 0, &[]), Ok(StepVerdict::Unsat));
            assert_eq!(rmon.try_step_core_at(&core_add, &core_trace, 0, &[]), Ok(StepVerdict::Sat));

            let mut imon = IncrementalZ3Monitor::new(cfg_int(mode));
            assert_eq!(imon.try_step_int_at(&int_disj_true, &int_trace, 0, &[]), Ok(StepVerdict::Sat));
            assert_eq!(imon.try_step_int_at(&int_disj_false, &int_trace, 0, &[]), Ok(StepVerdict::Unsat));
            assert_eq!(imon.try_step_int_at(&int_conj_true, &int_trace, 0, &[]), Ok(StepVerdict::Sat));
            assert_eq!(imon.try_step_int_at(&int_conj_false, &int_trace, 0, &[]), Ok(StepVerdict::Unsat));
            assert_eq!(imon.try_step_int_at(&int_add, &int_trace, 0, &[]), Ok(StepVerdict::Sat));

            let mut smon = IncrementalZ3Monitor::new(cfg_real(mode));
            assert_eq!(
                smon.step_since_shared(
                    ExactRat::zero(),
                    &iv_0_0,
                    &core_conj_true,
                    &core_disj_true,
                    &snap,
                    &[],
                    &[],
                ),
                Ok(StepVerdict::Sat)
            );
            assert_eq!(
                smon.step_since_shared(
                    ExactRat::one(),
                    &iv_0_0,
                    &core_true,
                    &core_add,
                    &snap,
                    &[],
                    &[],
                ),
                Ok(StepVerdict::Sat)
            );
        }
    });
}

#[test]
fn round13_major2_deep_bad_leaf_atomically_rejected_on_2mib_stack() {
    run_on_2mib_stack("round13_bad_deep_leaves", || {
        let iv_0_0 = Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::zero()),
            left_open: false,
            right_open: false,
        };
        let core_good = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::constant(ExactRat::zero()),
            rhs: Poly::constant(ExactRat::zero()),
        });
        let core_false = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::constant(ExactRat::zero()),
            rhs: Poly::constant(ExactRat::one()),
        });
        let deep_bad_core_var = CoreFormula::Conj(
            Box::new(core_false.clone()),
            Box::new(wrap_core_neg(
                CoreFormula::Prev(
                    iv_0_0.clone(),
                    Box::new(CoreFormula::Atom(ArithAtom {
                        op: CmpOp::Eq,
                        lhs: Poly::var(99),
                        rhs: Poly::constant(ExactRat::zero()),
                    })),
                ),
                DEEP_CHAIN,
            )),
        );
        let deep_bad_core_rat = wrap_core_neg(
            CoreFormula::Atom(ArithAtom {
                op: CmpOp::Eq,
                lhs: Poly::constant(ExactRat::Small { num: 1, den: 0 }),
                rhs: Poly::constant(ExactRat::zero()),
            }),
            DEEP_CHAIN,
        );
        let deep_bad_core_temporal_snap = wrap_core_neg(
            CoreFormula::Prev(iv_0_0.clone(), Box::new(core_good.clone())),
            DEEP_CHAIN,
        );

        let core_trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");

        let int_good = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::constant(ExactInt::zero()),
            rhs: IntPoly::constant(ExactInt::zero()),
        });
        let int_false = IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::constant(ExactInt::zero()),
            rhs: IntPoly::constant(ExactInt::one()),
        });
        let deep_bad_int_var = IntFormula::Conj(
            Box::new(int_false),
            Box::new(wrap_int_neg(
                IntFormula::Prev(iv_0_0.clone(), Box::new(IntFormula::Tp(99))),
                DEEP_CHAIN,
            )),
        );
        let deep_bad_int_mod = wrap_int_neg(
            IntFormula::Atom(IntArithAtom::Congr {
                expr: IntPoly::constant(ExactInt::zero()),
                modulus: 0,
                rem: ExactInt::zero(),
            }),
            DEEP_CHAIN,
        );
        let int_trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                .expect("int_trace");
        let snap = Snapshot::new();

        for mode in [Z3Mode::IncQf, Z3Mode::IncQe] {
            let mut rmon = IncrementalZ3Monitor::new(cfg_real(mode));
            assert!(rmon.try_step_core_at(&deep_bad_core_var, &core_trace, 0, &[]).is_err());
            assert!(rmon.try_step_core_at(&deep_bad_core_rat, &core_trace, 0, &[]).is_err());
            assert_eq!(rmon.next_event_id(), 0);
            assert_eq!(rmon.recorder().total_events, 0);
            assert_eq!(
                rmon.try_step_core_at(&core_good, &core_trace, 0, &[]),
                Ok(StepVerdict::Sat)
            );

            let mut imon = IncrementalZ3Monitor::new(cfg_int(mode));
            assert!(imon.try_step_int_at(&deep_bad_int_var, &int_trace, 0, &[]).is_err());
            assert!(imon.try_step_int_at(&deep_bad_int_mod, &int_trace, 0, &[]).is_err());
            assert_eq!(imon.next_event_id(), 0);
            assert_eq!(imon.recorder().total_events, 0);
            assert_eq!(
                imon.try_step_int_at(&int_good, &int_trace, 0, &[]),
                Ok(StepVerdict::Sat)
            );

            let mut smon = IncrementalZ3Monitor::new(cfg_real(mode));
            assert!(
                smon.step_since_shared(
                    ExactRat::zero(),
                    &iv_0_0,
                    &core_good,
                    &deep_bad_core_var,
                    &snap,
                    &[],
                    &[],
                )
                .is_err()
            );
            assert!(
                smon.step_since_shared(
                    ExactRat::zero(),
                    &iv_0_0,
                    &core_good,
                    &deep_bad_core_temporal_snap,
                    &snap,
                    &[],
                    &[],
                )
                .is_err()
            );
            assert_eq!(smon.next_event_id(), 0);
            assert_eq!(smon.recorder().total_events, 0);
            assert_eq!(
                smon.step_since_shared(
                    ExactRat::zero(),
                    &iv_0_0,
                    &core_good,
                    &core_good,
                    &snap,
                    &[],
                    &[],
                ),
                Ok(StepVerdict::Sat)
            );
        }
    });
}

#[test]
fn round13_major2_no_arbitrary_1024_snapshot_limit_and_no_silent_zero_extension() {
    run_on_2mib_stack("round13_snapshot_deep_and_oob_err", || {
        let true_atom = CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::constant(ExactRat::zero()),
            rhs: Poly::constant(ExactRat::zero()),
        });
        let deep_snap_f = wrap_core_neg(true_atom.clone(), 2048);
        assert!(validate_core_snapshot_shape(&deep_snap_f, 0, 0));

        let snap = Snapshot::new();
        let mut depth = 0usize;
        let ast_opt = translate_core_snapshot(&deep_snap_f, &snap, 0, &[], &[], &mut depth);
        let ast_res = try_translate_core_snapshot(&deep_snap_f, &snap, 0, &[], &[], &mut depth)
            .expect("deep snapshot > 1024 must succeed cleanly");
        assert!(ast_opt.is_some());
        let solver = Solver::new();
        solver.assert(&ast_res);
        assert_eq!(solver.check(), SatResult::Sat);

        // Zero silent zero-extension on any OOB Var / Tp / Rel across all direct bridge entry points.
        assert!(poly_to_real(&Poly::var(0), &[]).is_err());
        assert!(int_poly_to_int(&IntPoly::var(0), &[]).is_err());
        assert!(
            int_atom_to_bool(
                &IntArithAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: IntPoly::var(1),
                    rhs: IntPoly::constant(ExactInt::zero()),
                },
                &[z3::ast::Int::from_i64(0)],
            )
            .is_err()
        );

        let core_trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![snap.clone()], 0).expect("trace");
        let int_trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                .expect("int_trace");

        let oob_core_tp = CoreFormula::Tp(0);
        let oob_core_rel = CoreFormula::Rel {
            rel: "R".to_string(),
            args: vec![1],
        };
        let mut d = 0usize;
        assert!(translate_core_formula(&oob_core_tp, &core_trace, 0, &[], &mut d).is_err());
        assert!(translate_core_formula(&oob_core_rel, &core_trace, 0, &[z3::ast::Real::from_rational(0, 1)], &mut d).is_err());
        assert!(core_formula_to_z3_ast(&oob_core_tp, &core_trace, 0, &[], true).is_err());
        assert!(translate_core_snapshot(&oob_core_tp, &snap, 0, &[], &[], &mut d).is_none());
        assert!(try_translate_core_snapshot(&oob_core_tp, &snap, 0, &[], &[], &mut d).is_err());

        let oob_int_tp = IntFormula::Tp(0);
        let oob_int_rel = IntFormula::Rel {
            rel: "R".to_string(),
            args: vec![0],
        };
        assert!(translate_int_formula(&oob_int_tp, &int_trace, 0, &[], &mut d).is_err());
        assert!(translate_int_formula(&oob_int_rel, &int_trace, 0, &[], &mut d).is_err());
        assert!(int_formula_to_z3_ast(&oob_int_tp, &int_trace, 0, &[], true).is_err());
    });
}

#[test]
fn round13_major2_int_formula_spec_deep_drop_clone_debug_to_int_formula_on_2mib_stack() {
    run_on_2mib_stack("round13_int_spec_deep", || {
        let mut spec = IntFormulaSpec::IntCmp {
            poly: IntPolySpec {
                constant: "0".to_string(),
                terms: vec![],
            },
            cmp: "eq".to_string(),
        };
        for _ in 0..DEEP_CHAIN {
            spec = IntFormulaSpec::Neg {
                sub: Box::new(spec),
            };
        }
        let cloned = spec.clone();
        let dbg = format!("{cloned:?}");
        assert!(dbg.starts_with("Neg { sub: "));
        let int_f = cloned
            .to_int_formula()
            .expect("deep IntFormulaSpec::to_int_formula");
        let trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                .expect("trace");
        let mut mon = IncrementalZ3Monitor::new(cfg_int(Z3Mode::IncQf));
        assert_eq!(mon.try_step_int_at(&int_f, &trace, 0, &[]), Ok(StepVerdict::Sat));
        drop(int_f);
        drop(cloned);
        drop(spec);
    });
}

#[test]
fn round13_step4b_deep_32768_skolemize_ex_r_and_ex_z_linear_time_on_2mib_stack() {
    run_on_2mib_stack("round13_skolem_32768_linear", || {
        let t0 = std::time::Instant::now();

        // ExR^32768(x_0 == 42 && x_32767 == 7 && env[0] == 99)
        let inner_real = CoreFormula::Conj(
            Box::new(CoreFormula::Atom(ArithAtom {
                op: CmpOp::Eq,
                lhs: Poly::var(0),
                rhs: Poly::constant(ExactRat::from_i64(42)),
            })),
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Atom(ArithAtom {
                    op: CmpOp::Eq,
                    lhs: Poly::var(DEEP_CHAIN - 1),
                    rhs: Poly::constant(ExactRat::from_i64(7)),
                })),
                Box::new(CoreFormula::Atom(ArithAtom {
                    op: CmpOp::Eq,
                    lhs: Poly::var(DEEP_CHAIN),
                    rhs: Poly::constant(ExactRat::from_i64(99)),
                })),
            )),
        );
        let mut real_f = inner_real;
        for _ in 0..DEEP_CHAIN {
            real_f = CoreFormula::ExR(Box::new(real_f));
        }

        let core_trace =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");
        let caller_r = [ExactRat::from_i64(99)];
        let (sk_r, body_r) = core_formula_to_z3_ast(&real_f, &core_trace, 0, &caller_r, true)
            .expect("ExR^32768 core_formula_to_z3_ast");
        assert_eq!(sk_r.len(), DEEP_CHAIN);
        let s_r = Solver::new();
        s_r.assert(&body_r);
        // Verify skolem index mapping: sk[0] is outermost (`Var(DEEP_CHAIN - 1) == 7`),
        // sk[DEEP_CHAIN - 1] is innermost (`Var(0) == 42`).
        s_r.assert(&sk_r[0].eq(&z3::ast::Real::from_rational(7, 1)));
        s_r.assert(&sk_r[DEEP_CHAIN - 1].eq(&z3::ast::Real::from_rational(42, 1)));
        assert_eq!(s_r.check(), SatResult::Sat);

        let mut rmon = IncrementalZ3Monitor::new(cfg_real(Z3Mode::IncQf));
        assert_eq!(
            rmon.try_step_core_at(&real_f, &core_trace, 0, &caller_r),
            Ok(StepVerdict::Sat)
        );

        // ExZ^32768(x_0 == 42 && x_32767 == 7 && env[0] == 99)
        let inner_int = IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::var(0),
                rhs: IntPoly::constant(ExactInt::from_i64(42)),
            })),
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: IntPoly::var(DEEP_CHAIN - 1),
                    rhs: IntPoly::constant(ExactInt::from_i64(7)),
                })),
                Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: IntPoly::var(DEEP_CHAIN),
                    rhs: IntPoly::constant(ExactInt::from_i64(99)),
                })),
            )),
        );
        let mut int_f = inner_int;
        for _ in 0..DEEP_CHAIN {
            int_f = IntFormula::ExZ(Box::new(int_f));
        }

        let int_trace =
            IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                .expect("int_trace");
        let caller_i = [ExactInt::from_i64(99)];
        let (sk_i, body_i) = int_formula_to_z3_ast(&int_f, &int_trace, 0, &caller_i, true)
            .expect("ExZ^32768 int_formula_to_z3_ast");
        assert_eq!(sk_i.len(), DEEP_CHAIN);
        let s_i = Solver::new();
        s_i.assert(&body_i);
        s_i.assert(&sk_i[0].eq(&z3::ast::Int::from_i64(7)));
        s_i.assert(&sk_i[DEEP_CHAIN - 1].eq(&z3::ast::Int::from_i64(42)));
        assert_eq!(s_i.check(), SatResult::Sat);

        let mut imon = IncrementalZ3Monitor::new(cfg_int(Z3Mode::IncQf));
        assert_eq!(
            imon.try_step_int_at(&int_f, &int_trace, 0, &caller_i),
            Ok(StepVerdict::Sat)
        );

        assert!(
            t0.elapsed().as_secs_f64() < 10.0,
            "ExR^32768 + ExZ^32768 Skolemization must stay strictly O(k), took {:?}",
            t0.elapsed()
        );
    });
}
