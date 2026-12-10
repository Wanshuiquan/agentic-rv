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

fn assert_crv_b_hex32_name(name: &str, prefix: &str) -> (String, u64) {
    let expected_prefix = format!("__crv_b_{prefix}_");
    let rest = name
        .strip_prefix(&expected_prefix)
        .unwrap_or_else(|| panic!("expected `{expected_prefix}...`, got `{name}`"));
    let (hex32, id_str) = rest
        .split_once('_')
        .unwrap_or_else(|| panic!("expected `<hex32>_<id>` in `{name}`"));
    assert_eq!(hex32.len(), 32, "expected 128-bit hex32 in `{name}`");
    assert!(
        hex32.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f')),
        "expected lowercase hex32 in `{name}`"
    );
    let id = id_str
        .parse::<u64>()
        .unwrap_or_else(|_| panic!("expected trailing u64 nonce in `{name}`"));
    (hex32.to_string(), id)
}

#[test]
fn round11_major2_escaped_pipe_and_quote_before_semicolon_do_not_hide_free_vars() {
    // Major #2: if `collect_smtlib_tokens` breaks early on `\|` inside `|a\|;decor|` or on `\"`
    // inside `"a\";decor"`, `;decor ...` gets treated as an SMT-LIB comment and swallows `c`.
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
    let real_trace =
        IndexedTrace::try_new(vec![ExactRat::zero()], vec![snap.clone()], 0).expect("real_trace");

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

    let tricky_names = ["a|;decor", "a\\|;decor", "a\";decor", "a\"\";decor"];

    let zero_r = Real::from_rational(0, 1);
    let one_r = Real::from_rational(1, 1);
    let zero_i = Int::from_i64(0);
    let one_i = Int::from_i64(1);

    for name in tricky_names {
        let a_r = Real::new_const(name);
        let c_r = Real::new_const("c");
        let w_r = Real::new_const("round11_w_r");
        let q_r = exists_const(
            &[&w_r],
            &[],
            &bool_and(&[w_r.gt(&a_r), c_r.eq(&zero_r).not()]),
        );
        let e_r = q_r.ite(&one_r, &zero_r);

        let mut d_cf = 0usize;
        let ast_cf =
            translate_core_formula(&real_exists_conj, &real_trace, 0, &[e_r.clone()], &mut d_cf)
                .expect("translate_core_formula");
        assert!(
            solver_is_sat(&ast_cf),
            "translate_core_formula must stay Sat when quantifier contains `{name}` + `c`"
        );

        let mut d_snap = 0usize;
        let ast_snap =
            translate_core_snapshot(&real_exists_conj, &snap, 0, &[], &[e_r], &mut d_snap)
                .expect("translate_core_snapshot");
        assert!(
            solver_is_sat(&ast_snap),
            "translate_core_snapshot must stay Sat when quantifier contains `{name}` + `c`"
        );

        let a_i = Int::new_const(name);
        let c_i = Int::new_const("c_int");
        let w_i = Int::new_const("round11_w_i");
        let q_i = exists_const(
            &[&w_i],
            &[],
            &bool_and(&[w_i.gt(&a_i), c_i.eq(&zero_i).not()]),
        );
        let e_i = q_i.ite(&one_i, &zero_i);

        let mut d_int = 0usize;
        let ast_int =
            translate_int_formula(&int_exists_conj, &int_trace, 0, &[e_i], &mut d_int)
                .expect("translate_int_formula");
        assert!(
            solver_is_sat(&ast_int),
            "translate_int_formula must stay Sat when quantifier contains `{name}` + `c_int`"
        );
    }
}

#[test]
fn round11_major3_csprng_skolem_and_binder_names_resist_same_context_preallocation() {
    // Major #3: caller pre-allocates predictable `__crv_b_sk_0` / `__crv_b_isk_0` as well as a
    // constant matching the previous Skolem name in the same Z3 context. Every new call must
    // yield a distinct AST constant with fresh 128-bit CSPRNG entropy so `body && caller != 0` is Sat.
    let real_f = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(0),
        rhs: Poly::constant(ExactRat::zero()),
    })));
    let real_trace =
        IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).expect("trace");

    let caller_real_0 = Real::new_const("__crv_b_sk_0");
    let (sk_r1, body_r1) = core_formula_to_z3_ast(&real_f, &real_trace, 0, &[], true)
        .expect("core_formula_to_z3_ast");
    assert_eq!(sk_r1.len(), 1);
    assert_ne!(sk_r1[0], caller_real_0);
    let name_r1 = sk_r1[0].safe_decl().expect("sk_r1 decl").name();
    assert_ne!(name_r1, "__crv_b_sk_0");
    let (hex_r1, id_r1) = assert_crv_b_hex32_name(&name_r1, "sk");

    let zero_r = Real::from_rational(0, 1);
    assert!(
        solver_is_sat(&bool_and(&[body_r1, caller_real_0.eq(&zero_r).not()])),
        "Skolem var must not collide with pre-allocated `__crv_b_sk_0`"
    );

    let caller_real_prev = Real::new_const(name_r1.clone());
    let (sk_r2, body_r2) = core_formula_to_z3_ast(&real_f, &real_trace, 0, &[], true)
        .expect("core_formula_to_z3_ast");
    assert_eq!(sk_r2.len(), 1);
    assert_ne!(sk_r2[0], caller_real_prev);
    let name_r2 = sk_r2[0].safe_decl().expect("sk_r2 decl").name();
    assert_ne!(name_r2, name_r1);
    let (hex_r2, id_r2) = assert_crv_b_hex32_name(&name_r2, "sk");
    assert_ne!(hex_r1, hex_r2);
    assert!(id_r2 > id_r1);
    assert!(
        solver_is_sat(&bool_and(&[body_r2, caller_real_prev.eq(&zero_r).not()])),
        "consecutive call Skolem var must not collide with caller-reused previous Skolem constant"
    );

    // Same verification for IntFormula / `int_formula_to_z3_ast`
    let int_f = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::var(0),
        rhs: IntPoly::constant(ExactInt::zero()),
    })));
    let int_trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
            .expect("int_trace");

    let caller_int_0 = Int::new_const("__crv_b_isk_0");
    let (sk_i1, body_i1) = int_formula_to_z3_ast(&int_f, &int_trace, 0, &[], true)
        .expect("int_formula_to_z3_ast");
    assert_eq!(sk_i1.len(), 1);
    assert_ne!(sk_i1[0], caller_int_0);
    let name_i1 = sk_i1[0].safe_decl().expect("sk_i1 decl").name();
    assert_ne!(name_i1, "__crv_b_isk_0");
    let (hex_i1, id_i1) = assert_crv_b_hex32_name(&name_i1, "isk");

    let zero_i = Int::from_i64(0);
    assert!(
        solver_is_sat(&bool_and(&[body_i1, caller_int_0.eq(&zero_i).not()])),
        "Int Skolem var must not collide with pre-allocated `__crv_b_isk_0`"
    );

    let caller_int_prev = Int::new_const(name_i1.clone());
    let (sk_i2, body_i2) = int_formula_to_z3_ast(&int_f, &int_trace, 0, &[], true)
        .expect("int_formula_to_z3_ast");
    assert_eq!(sk_i2.len(), 1);
    assert_ne!(sk_i2[0], caller_int_prev);
    let name_i2 = sk_i2[0].safe_decl().expect("sk_i2 decl").name();
    assert_ne!(name_i2, name_i1);
    let (hex_i2, id_i2) = assert_crv_b_hex32_name(&name_i2, "isk");
    assert_ne!(hex_i1, hex_i2);
    assert!(id_i2 > id_i1);
    assert!(
        solver_is_sat(&bool_and(&[body_i2, caller_int_prev.eq(&zero_i).not()])),
        "consecutive Int Skolem var must not collide with caller-reused previous Skolem constant"
    );
}
