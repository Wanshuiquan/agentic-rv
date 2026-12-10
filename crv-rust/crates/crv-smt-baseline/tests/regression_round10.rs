use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Poly, Snapshot,
};
use crv_smt_baseline::ast_bridge::{
    bool_and, core_formula_to_z3_ast, int_formula_to_z3_ast, translate_core_formula,
    translate_core_snapshot, translate_int_formula,
};
use z3::ast::{Ast, Int, Real, exists_const};
use z3::{SatResult, Solver};

fn solver_is_sat(ast: &z3::ast::Bool) -> bool {
    let s = Solver::new();
    s.assert(ast);
    s.check() == SatResult::Sat
}

#[test]
fn round10_z3_fresh_const_naming_sanity() {
    let explicit = Real::new_const("z!0");
    assert_eq!(
        explicit.safe_decl().expect("app decl").name(),
        "z!0",
        "FuncDecl::name must return exact symbol string for z!0"
    );
    let fresh = Real::fresh_const("z");
    assert!(
        fresh.safe_decl().expect("app decl").name().starts_with("z!"),
        "Z3 fresh_const emits bang-suffixed symbols that collide with caller z!0 constants"
    );
}

#[test]
fn round10_m2_no_capture_real_formula_and_snapshot() {
    // `∃y. y != e` where `e` is variably env[1] (y is env[0]).
    let exists_neq = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(
        ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(0),
            rhs: Poly::var(1),
        },
    )))));

    // Nested `∃y. ∃w. (y != e ∧ w != e ∧ y != w)`:
    // innermost env: [w (0), y (1), e (2)]
    let nested_exists = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom {
                op: CmpOp::Eq,
                lhs: Poly::var(1),
                rhs: Poly::var(2),
            })))),
            Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom {
                op: CmpOp::Eq,
                lhs: Poly::var(0),
                rhs: Poly::var(2),
            })))),
        )),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(0),
            rhs: Poly::var(1),
        })))),
    )))));

    let snap = Snapshot::new();
    let trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![snap.clone()], 0)
        .expect("trace");

    let q_var = Real::new_const("quant_dummy");
    let q_pred = exists_const(&[&q_var], &[], &q_var.eq(&Real::from_rational(1, 1)));
    let ite_with_quant = q_pred.ite(&Real::new_const("z!0"), &Real::new_const("__crv_b_z_2"));

    let adversarial_reals: Vec<(&str, Real)> = vec![
        ("z!0", Real::new_const("z!0")),
        ("zs!0", Real::new_const("zs!0")),
        ("iz!0", Real::new_const("iz!0")),
        ("__crv_b_z_0", Real::new_const("__crv_b_z_0")),
        ("__crv_b_zs_0", Real::new_const("__crv_b_zs_0")),
        ("__crv_b_iz_0", Real::new_const("__crv_b_iz_0")),
        (
            "z!0 + __crv_b_z_1",
            Real::new_const("z!0") + Real::new_const("__crv_b_z_1"),
        ),
        (
            "zs!0 + __crv_b_zs_1",
            Real::new_const("zs!0") + Real::new_const("__crv_b_zs_1"),
        ),
        ("ite(exists ..., z!0, __crv_b_z_2)", ite_with_quant),
    ];

    for (label, expr) in &adversarial_reals {
        for initial_depth in [0usize, usize::MAX] {
            let mut d_cf = initial_depth;
            let ast_cf =
                translate_core_formula(&exists_neq, &trace, 0, &[expr.clone()], &mut d_cf)
                    .expect("translate_core_formula");
            assert!(
                solver_is_sat(&ast_cf),
                "translate_core_formula failed Sat for `{label}` at depth={initial_depth}"
            );
            assert_eq!(d_cf, usize::MAX.min(initial_depth.saturating_add(1)));

            let mut d_cf_nested = initial_depth;
            let ast_cf_nested = translate_core_formula(
                &nested_exists,
                &trace,
                0,
                &[expr.clone()],
                &mut d_cf_nested,
            )
            .expect("nested translate_core_formula");
            assert!(
                solver_is_sat(&ast_cf_nested),
                "nested translate_core_formula failed Sat for `{label}` at depth={initial_depth}"
            );

            let mut d_snap = initial_depth;
            let ast_snap = translate_core_snapshot(
                &exists_neq,
                &snap,
                0,
                &[],
                &[expr.clone()],
                &mut d_snap,
            )
            .expect("translate_core_snapshot");
            assert!(
                solver_is_sat(&ast_snap),
                "translate_core_snapshot failed Sat for `{label}` at depth={initial_depth}"
            );
            assert_eq!(d_snap, usize::MAX.min(initial_depth.saturating_add(1)));

            let mut d_snap_nested = initial_depth;
            let ast_snap_nested = translate_core_snapshot(
                &nested_exists,
                &snap,
                0,
                &[],
                &[expr.clone()],
                &mut d_snap_nested,
            )
            .expect("nested translate_core_snapshot");
            assert!(
                solver_is_sat(&ast_snap_nested),
                "nested translate_core_snapshot failed Sat for `{label}` at depth={initial_depth}"
            );
        }
    }
}

#[test]
fn round10_m2_no_capture_int_formula() {
    // `∃y. y != e` in integer arithmetic.
    let exists_neq = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(
        IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::var(0),
            rhs: IntPoly::var(1),
        },
    )))));

    let nested_exists = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(
                IntArithAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: IntPoly::var(1),
                    rhs: IntPoly::var(2),
                },
            )))),
            Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(
                IntArithAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: IntPoly::var(0),
                    rhs: IntPoly::var(2),
                },
            )))),
        )),
        Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(
            IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::var(0),
                rhs: IntPoly::var(1),
            },
        )))),
    )))));

    let snap = IntSnapshot::new();
    let trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![snap], 0).expect("int_trace");

    let q_var = Int::new_const("int_quant_dummy");
    let q_pred = exists_const(&[&q_var], &[], &q_var.eq(&Int::from_i64(7)));
    let ite_with_quant = q_pred.ite(&Int::new_const("iz!0"), &Int::new_const("__crv_b_iz_2"));

    let adversarial_ints: Vec<(&str, Int)> = vec![
        ("z!0", Int::new_const("z!0")),
        ("zs!0", Int::new_const("zs!0")),
        ("iz!0", Int::new_const("iz!0")),
        ("__crv_b_z_0", Int::new_const("__crv_b_z_0")),
        ("__crv_b_zs_0", Int::new_const("__crv_b_zs_0")),
        ("__crv_b_iz_0", Int::new_const("__crv_b_iz_0")),
        (
            "iz!0 + __crv_b_iz_1",
            Int::new_const("iz!0") + Int::new_const("__crv_b_iz_1"),
        ),
        (
            "z!0 + __crv_b_z_1",
            Int::new_const("z!0") + Int::new_const("__crv_b_z_1"),
        ),
        ("ite(exists ..., iz!0, __crv_b_iz_2)", ite_with_quant),
    ];

    for (label, expr) in &adversarial_ints {
        for initial_depth in [0usize, usize::MAX] {
            let mut d = initial_depth;
            let ast = translate_int_formula(&exists_neq, &trace, 0, &[expr.clone()], &mut d)
                .expect("translate_int_formula");
            assert!(
                solver_is_sat(&ast),
                "translate_int_formula failed Sat for `{label}` at depth={initial_depth}"
            );
            assert_eq!(d, usize::MAX.min(initial_depth.saturating_add(1)));

            let mut d_nested = initial_depth;
            let ast_nested =
                translate_int_formula(&nested_exists, &trace, 0, &[expr.clone()], &mut d_nested)
                    .expect("nested translate_int_formula");
            assert!(
                solver_is_sat(&ast_nested),
                "nested translate_int_formula failed Sat for `{label}` at depth={initial_depth}"
            );
        }
    }
}

#[test]
fn round10_m2_skolem_outer_and_inner_binders_remain_distinct() {
    // ∃x. ∃y. y != x  (outer x skolemized, inner y quantified)
    let real_f = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Neg(
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(0),
            rhs: Poly::var(1),
        })),
    )))));
    let real_trace =
        IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");
    let (sk_r, body_r) = core_formula_to_z3_ast(&real_f, &real_trace, 0, &[], true)
        .expect("core_formula_to_z3_ast");
    assert_eq!(sk_r.len(), 2);
    assert_ne!(
        sk_r[0].safe_decl().unwrap().name(),
        sk_r[1].safe_decl().unwrap().name()
    );
    assert!(solver_is_sat(&body_r));

    // Unskolemized outer + inner: check solver Sat as well
    let real_outer_inner = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::from_i64(42)),
        })),
        Box::new(CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(
            CoreFormula::Atom(ArithAtom {
                op: CmpOp::Eq,
                lhs: Poly::var(0),
                rhs: Poly::var(1),
            }),
        ))))),
    )));
    let (sk_r1, body_r1) = core_formula_to_z3_ast(&real_outer_inner, &real_trace, 0, &[], true)
        .expect("core_formula_to_z3_ast");
    assert_eq!(sk_r1.len(), 1);
    assert!(solver_is_sat(&body_r1));

    let int_outer_inner = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::var(0),
            rhs: IntPoly::constant(ExactInt::from_i64(42)),
        })),
        Box::new(IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(
            IntFormula::Atom(IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::var(0),
                rhs: IntPoly::var(1),
            }),
        ))))),
    )));
    let int_trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
            .expect("int_trace");
    let (sk_i1, body_i1) = int_formula_to_z3_ast(&int_outer_inner, &int_trace, 0, &[], true)
        .expect("int_formula_to_z3_ast");
    assert_eq!(sk_i1.len(), 1);
    assert!(solver_is_sat(&body_i1));
}

#[test]
fn round10_quantifier_child_free_symbol_not_captured_by_outer_exists() {
    // ∃y. (y == 0 ∧ e == 1): if `e` wraps `exists([w], w > free_c ∧ free_c != 0)` inside `ite(..., 1, 0)`
    // and outer `y` captures `free_c`, then `y == 0` forces `free_c == 0`, making `e == 0` and the formula Unsat.
    let real_exists_conj = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(0),
            rhs: Poly::constant(ExactRat::zero()),
        })),
        Box::new(CoreFormula::Atom(ArithAtom {
            op: CmpOp::Eq,
            lhs: Poly::var(1),
            rhs: Poly::constant(ExactRat::one()),
        })),
    )));
    let snap = Snapshot::new();
    let real_trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![snap.clone()], 0)
        .expect("real_trace");

    // Probe the current nonce via a Skolemized ExR so we target the exact next `__crv_b_*_{k}` range.
    let probe_formula = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(0),
        rhs: Poly::constant(ExactRat::zero()),
    })));
    let (sk, _) = core_formula_to_z3_ast(&probe_formula, &real_trace, 0, &[], true)
        .expect("probe core_formula_to_z3_ast");
    let sk_name = sk[0].safe_decl().expect("skolem decl").name();
    assert!(
        sk_name.starts_with("__crv_b_sk_"),
        "expected __crv_b_sk_ prefix, got {sk_name}"
    );
    let base_id: u64 = sk_name
        .rsplit('_')
        .next()
        .expect("numeric nonce")
        .parse()
        .expect("numeric nonce");

    let w_real = Real::new_const("q_guard_w");
    let zero_r = Real::from_rational(0, 1);
    let one_r = Real::from_rational(1, 1);
    let mut guard_conjs = Vec::new();
    for offset in 1..=64u64 {
        let id = base_id + offset;
        for pfx in ["z", "zs"] {
            let next_name = format!("__crv_b_{pfx}_{id}");
            let c = Real::new_const(next_name);
            guard_conjs.push(w_real.gt(&c));
            guard_conjs.push(c.eq(&zero_r).not());
        }
    }
    let q_pred_real = exists_const(&[&w_real], &[], &bool_and(&guard_conjs));
    let env_real_expr = q_pred_real.ite(&one_r, &zero_r);

    let mut d_cf = 0usize;
    let ast_cf = translate_core_formula(
        &real_exists_conj,
        &real_trace,
        0,
        &[env_real_expr.clone()],
        &mut d_cf,
    )
    .expect("translate_core_formula");
    assert!(
        solver_is_sat(&ast_cf),
        "translate_core_formula must collect free `__crv_b_z_*` inside Quantifier children and stay Sat"
    );

    let mut d_snap = 0usize;
    let ast_snap = translate_core_snapshot(
        &real_exists_conj,
        &snap,
        0,
        &[],
        &[env_real_expr],
        &mut d_snap,
    )
    .expect("translate_core_snapshot");
    assert!(
        solver_is_sat(&ast_snap),
        "translate_core_snapshot must collect free `__crv_b_zs_*` inside Quantifier children and stay Sat"
    );

    // Same regression check for IntFormula / `ExZ` (`__crv_b_iz_*`).
    let int_exists_conj = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::var(0),
            rhs: IntPoly::constant(ExactInt::zero()),
        })),
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::var(1),
            rhs: IntPoly::constant(ExactInt::one()),
        })),
    )));
    let int_snap = IntSnapshot::new();
    let int_trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![int_snap], 0).expect("int_trace");

    let int_probe = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::var(0),
        rhs: IntPoly::constant(ExactInt::zero()),
    })));
    let (sk_i, _) = int_formula_to_z3_ast(&int_probe, &int_trace, 0, &[], true)
        .expect("probe int_formula_to_z3_ast");
    let sk_i_name = sk_i[0].safe_decl().expect("int skolem decl").name();
    assert!(
        sk_i_name.starts_with("__crv_b_isk_"),
        "expected __crv_b_isk_ prefix, got {sk_i_name}"
    );
    let base_int_id: u64 = sk_i_name
        .rsplit('_')
        .next()
        .expect("numeric nonce")
        .parse()
        .expect("numeric nonce");

    let w_int = Int::new_const("q_guard_wi");
    let zero_i = Int::from_i64(0);
    let one_i = Int::from_i64(1);
    let mut int_guard_conjs = Vec::new();
    for offset in 1..=64u64 {
        let next_name = format!("__crv_b_iz_{}", base_int_id + offset);
        let c = Int::new_const(next_name);
        int_guard_conjs.push(w_int.gt(&c));
        int_guard_conjs.push(c.eq(&zero_i).not());
    }
    let q_pred_int = exists_const(&[&w_int], &[], &bool_and(&int_guard_conjs));
    let env_int_expr = q_pred_int.ite(&one_i, &zero_i);

    let mut d_int = 0usize;
    let ast_int = translate_int_formula(&int_exists_conj, &int_trace, 0, &[env_int_expr], &mut d_int)
        .expect("translate_int_formula");
    assert!(
        solver_is_sat(&ast_int),
        "translate_int_formula must collect free `__crv_b_iz_*` inside Quantifier children and stay Sat"
    );
}
