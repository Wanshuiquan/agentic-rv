use std::collections::HashSet;
use std::thread;

use crv_core::{
    ArithAtom, CmpOp, CoreFormula, ExactInt, ExactRat, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Poly, Snapshot,
};
use crv_smt_baseline::ast_bridge::{
    core_formula_to_z3_ast, int_formula_to_z3_ast, translate_core_formula,
    translate_core_snapshot, translate_int_formula,
};
use z3::ast::{Ast, Int, Real};
use z3::{SatResult, Solver};

fn parse_crv_b_name(name: &str, prefix: &str) -> (String, u64) {
    let expected = format!("__crv_b_{prefix}_");
    let rest = name
        .strip_prefix(&expected)
        .unwrap_or_else(|| panic!("expected `{expected}...`, got `{name}`"));
    let (hex32, id_str) = rest
        .split_once('_')
        .unwrap_or_else(|| panic!("expected `<hex32>_<id>` in `{name}`"));
    assert_eq!(hex32.len(), 32, "expected 32 hex chars in `{name}`");
    assert!(
        hex32.chars().all(|c| matches!(c, '0'..='9' | 'a'..='f')),
        "expected lowercase hex32 in `{name}`"
    );
    let id = id_str
        .parse::<u64>()
        .unwrap_or_else(|_| panic!("expected u64 nonce in `{name}`"));
    (hex32.to_string(), id)
}

fn solver_is_sat(ast: &z3::ast::Bool) -> bool {
    let s = Solver::new();
    s.assert(ast);
    s.check() == SatResult::Sat
}

#[test]
fn round12_minor3_real_urandom_path_produces_distinct_entropy_without_fd_leak() {
    let snap = Snapshot::new();
    let real_trace =
        IndexedTrace::try_new(vec![ExactRat::zero()], vec![snap.clone()], 0).expect("real_trace");
    let int_snap = IntSnapshot::new();
    let int_trace =
        IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![int_snap], 0).expect("int_trace");

    let real_sk_f = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom {
        op: CmpOp::Eq,
        lhs: Poly::var(0),
        rhs: Poly::constant(ExactRat::zero()),
    })));
    let int_sk_f = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::var(0),
        rhs: IntPoly::constant(ExactInt::zero()),
    })));

    // Warm up once so lazy URANDOM handle is initialized before measuring FD count.
    let _ = core_formula_to_z3_ast(&real_sk_f, &real_trace, 0, &[], true)
        .expect("warmup core_formula_to_z3_ast");
    let fd_before = std::fs::read_dir("/proc/self/fd").ok().map(|d| d.count());

    let mut seen_hex = HashSet::new();
    let mut prev_real_id = None;
    let mut prev_int_id = None;

    for idx in 0..48 {
        let (sk_r, body_r) = core_formula_to_z3_ast(&real_sk_f, &real_trace, 0, &[], true)
            .expect("core_formula_to_z3_ast");
        let name_r = sk_r[0].safe_decl().expect("real skolem decl").name();
        let (hex_r, id_r) = parse_crv_b_name(&name_r, "sk");
        assert_ne!(hex_r, "00000000000000000000000000000000");
        assert!(seen_hex.insert(hex_r));
        if let Some(prev) = prev_real_id {
            assert!(id_r > prev);
        }
        prev_real_id = Some(id_r);
        assert!(solver_is_sat(&body_r));

        let (sk_i, body_i) = int_formula_to_z3_ast(&int_sk_f, &int_trace, 0, &[], true)
            .expect("int_formula_to_z3_ast");
        let name_i = sk_i[0].safe_decl().expect("int skolem decl").name();
        let (hex_i, id_i) = parse_crv_b_name(&name_i, "isk");
        assert_ne!(hex_i, "00000000000000000000000000000000");
        assert!(seen_hex.insert(hex_i));
        if let Some(prev) = prev_int_id {
            assert!(id_i > prev);
        }
        prev_int_id = Some(id_i);
        assert!(solver_is_sat(&body_i));

        // Exercise quantified binder paths (z, zs, iz) as well.
        let real_ex = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(
            ArithAtom {
                op: CmpOp::Eq,
                lhs: Poly::var(0),
                rhs: Poly::var(1),
            },
        )))));
        let int_ex = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(
            IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::var(0),
                rhs: IntPoly::var(1),
            },
        )))));
        let mut d = 0usize;
        let e_r = Real::new_const(format!("round12_e_{idx}"));
        let e_i = Int::new_const(format!("round12_ei_{idx}"));
        assert!(solver_is_sat(
            &translate_core_formula(&real_ex, &real_trace, 0, &[e_r.clone()], &mut d)
                .expect("translate_core_formula"),
        ));
        assert!(solver_is_sat(
            &translate_core_snapshot(&real_ex, &snap, 0, &[], &[e_r], &mut d)
                .expect("snapshot"),
        ));
        assert!(solver_is_sat(
            &translate_int_formula(&int_ex, &int_trace, 0, &[e_i], &mut d)
                .expect("translate_int_formula"),
        ));
    }

    if let (Some(before), Ok(after_dir)) = (fd_before, std::fs::read_dir("/proc/self/fd")) {
        let after = after_dir.count();
        assert!(
            after <= before + 2,
            "URANDOM caching should not leak FDs: before={before}, after={after}"
        );
    }
}

#[test]
fn round12_minor3_concurrent_threads_share_cached_urandom_safely() {
    let handles: Vec<_> = (0..6)
        .map(|tid| {
            thread::spawn(move || {
                let real_trace =
                    IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0)
                        .expect("real_trace");
                let int_trace =
                    IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0)
                        .expect("int_trace");
                let real_f = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom {
                    op: CmpOp::Eq,
                    lhs: Poly::var(0),
                    rhs: Poly::constant(ExactRat::from_i64(tid)),
                })));
                let int_f = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: IntPoly::var(0),
                    rhs: IntPoly::constant(ExactInt::from_i64(tid)),
                })));

                let mut hexes = Vec::with_capacity(32);
                for _ in 0..16 {
                    let (sk_r, body_r) =
                        core_formula_to_z3_ast(&real_f, &real_trace, 0, &[], true)
                            .expect("core_formula_to_z3_ast");
                    assert!(solver_is_sat(&body_r));
                    let name_r = sk_r[0].safe_decl().expect("real decl").name();
                    hexes.push(parse_crv_b_name(&name_r, "sk").0);

                    let (sk_i, body_i) =
                        int_formula_to_z3_ast(&int_f, &int_trace, 0, &[], true)
                            .expect("int_formula_to_z3_ast");
                    assert!(solver_is_sat(&body_i));
                    let name_i = sk_i[0].safe_decl().expect("int decl").name();
                    hexes.push(parse_crv_b_name(&name_i, "isk").0);
                }
                hexes
            })
        })
        .collect();

    let mut all_hexes = HashSet::new();
    for h in handles {
        for hex in h.join().expect("worker thread") {
            assert!(all_hexes.insert(hex));
        }
    }
    assert_eq!(all_hexes.len(), 6 * 16 * 2);
}
