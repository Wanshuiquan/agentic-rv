use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::compiler::{
    ConstAffineAtom, ConstAffineExpr, ExecutableQuery, QFLinearFormula, QueryPlan, and_all,
    compile_lra, eval_plan, or_all, try_eval_plan,
};
use crv_core::formula::{ArithAtom, CoreFormula, Poly};
use crv_core::interval::{Interval, RightBound};
use crv_core::num::{BigRat, ExactRat};
use crv_core::rqc::{
    BoolLRA, CmpOp, LinearAtom1D, LowerBound, RqcTierUsed, UpperBound, build_sample_points,
    helly_decide, helly_decide_bounds, sign_split_bound, tiered_decide_1,
};
use crv_core::trace::{IndexedTrace, Snapshot};
use crv_core::{CompileError, NraEvalError};
use num_bigint::BigInt;
use num_rational::BigRational;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OracleOutcome {
    Matched,
    Inconclusive,
    Mismatch,
}

struct Lcg(u64);

impl Lcg {
    fn next_u32(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 32) as u32
    }

    fn gen_range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + ((self.next_u32() as u64) % span) as i64
    }

    fn gen_rat(&mut self, max_num: i64) -> ExactRat {
        let num = self.gen_range(-max_num, max_num) as i128;
        let dens = [1i128, 2, 3, 4, 5, 6];
        let den = dens[(self.next_u32() as usize) % dens.len()];
        ExactRat::new(num, den)
    }
}

fn cmp_op_smt(op: CmpOp, lhs: &str, rhs: &str) -> String {
    match op {
        CmpOp::Eq => format!("(= {lhs} {rhs})"),
        CmpOp::Ne => format!("(not (= {lhs} {rhs}))"),
        CmpOp::Lt => format!("(< {lhs} {rhs})"),
        CmpOp::Le => format!("(<= {lhs} {rhs})"),
        CmpOp::Gt => format!("(> {lhs} {rhs})"),
        CmpOp::Ge => format!("(>= {lhs} {rhs})"),
    }
}

fn bool_lra_smt(p: &BoolLRA, var: &str) -> String {
    match p {
        BoolLRA::Guard(b) => if *b { "true" } else { "false" }.to_string(),
        BoolLRA::Atom(a) => {
            let lhs = format!("(* {} {var})", a.a.to_smtlib_real());
            let rhs = a.b.to_smtlib_real();
            cmp_op_smt(a.op, &lhs, &rhs)
        }
        BoolLRA::Neg(inner) => format!("(not {})", bool_lra_smt(inner, var)),
        BoolLRA::Conj(a, b) => format!("(and {} {})", bool_lra_smt(a, var), bool_lra_smt(b, var)),
        BoolLRA::Disj(a, b) => format!("(or {} {})", bool_lra_smt(a, var), bool_lra_smt(b, var)),
    }
}

fn qf_lra_smt(f: &QFLinearFormula, free_names: &[&str]) -> String {
    fn expr_smt(e: &ConstAffineExpr, names: &[&str]) -> String {
        match e {
            ConstAffineExpr::Const(q) => q.to_smtlib_real(),
            ConstAffineExpr::Var(v) => names[*v].to_string(),
            ConstAffineExpr::Add(a, b) => format!("(+ {} {})", expr_smt(a, names), expr_smt(b, names)),
            ConstAffineExpr::Sub(a, b) => format!("(- {} {})", expr_smt(a, names), expr_smt(b, names)),
            ConstAffineExpr::Smul(q, a) => format!("(* {} {})", q.to_smtlib_real(), expr_smt(a, names)),
        }
    }
    match f {
        QFLinearFormula::Atom(a) => cmp_op_smt(
            a.op,
            &expr_smt(&a.lhs, free_names),
            &expr_smt(&a.rhs, free_names),
        ),
        QFLinearFormula::Neg(inner) => format!("(not {})", qf_lra_smt(inner, free_names)),
        QFLinearFormula::Conj(a, b) => {
            format!("(and {} {})", qf_lra_smt(a, free_names), qf_lra_smt(b, free_names))
        }
        QFLinearFormula::Disj(a, b) => {
            format!("(or {} {})", qf_lra_smt(a, free_names), qf_lra_smt(b, free_names))
        }
    }
}

/// Runs a batch of SMT-LIB2 `(set-logic LRA)` `(check-sat)` queries in one `/usr/bin/z3 -in` invocation.
fn run_z3_batch(assertions: &[String]) -> Vec<Option<bool>> {
    let mut script = String::from("(set-logic LRA)\n");
    for a in assertions {
        script.push_str("(push 1)\n");
        script.push_str("(assert ");
        script.push_str(a);
        script.push_str(")\n(check-sat)\n(pop 1)\n");
    }
    let mut child = Command::new("/usr/bin/z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("failed to spawn /usr/bin/z3");
    {
        let stdin = child.stdin.as_mut().expect("z3 stdin");
        stdin.write_all(script.as_bytes()).expect("write to z3");
    }
    let output = child.wait_with_output().expect("wait on z3");
    assert!(
        output.status.success(),
        "z3 exited with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    stdout
        .lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| match line.trim() {
            "sat" => Some(true),
            "unsat" => Some(false),
            _ => None,
        })
        .collect()
}

fn check_outcome(rust_val: bool, z3_val: Option<bool>) -> OracleOutcome {
    match z3_val {
        None => OracleOutcome::Inconclusive,
        Some(v) => {
            if v == rust_val {
                OracleOutcome::Matched
            } else {
                OracleOutcome::Mismatch
            }
        }
    }
}

#[test]
fn z3_exact_rat_small_and_big_overflow_promotion() {
    let huge_a = ExactRat::from_i128(i128::MAX);
    let huge_b = ExactRat::new(1, 3);
    let sum = huge_a.add(&huge_b);
    let prod = ExactRat::from_i128(i128::MAX / 2 + 17).mul(&ExactRat::from_i128(i128::MAX / 3 + 11));
    let mid = ExactRat::from_i128(i128::MIN).midpoint(&ExactRat::from_i128(i128::MAX));

    assert!(matches!(sum, ExactRat::Big(_)));
    assert!(matches!(prod, ExactRat::Big(_)));
    assert_eq!(mid, ExactRat::new(-1, 2));

    let a_over_two = ExactRat::new(i128::MAX, 2);
    let mid_half = a_over_two.midpoint(&ExactRat::from_i128(i128::MAX));

    let queries = vec![
        format!("(= (+ {} {}) {})", huge_a.to_smtlib_real(), huge_b.to_smtlib_real(), sum.to_smtlib_real()),
        format!(
            "(= (/ (+ {} {}) 2.0) {})",
            a_over_two.to_smtlib_real(),
            huge_a.to_smtlib_real(),
            mid_half.to_smtlib_real()
        ),
        format!(
            "(= (* {} {}) {})",
            ExactRat::from_i128(i128::MAX / 2 + 17).to_smtlib_real(),
            ExactRat::from_i128(i128::MAX / 3 + 11).to_smtlib_real(),
            prod.to_smtlib_real()
        ),
    ];
    let z3_out = run_z3_batch(&queries);
    assert_eq!(z3_out, vec![Some(true), Some(true), Some(true)]);
}

#[test]
fn z3_sign_split_and_helly_tier2_120_cases() {
    let mut rng = Lcg(0xDEAD_BEEF_1234_5678);
    let mut smt_queries = Vec::new();
    let mut rust_results = Vec::new();

    // Fixed corner cases: closed singleton with/without excluded point, open gap with excluded point inside
    {
        let three = ExactRat::from_i64(3);
        let lowers = vec![LowerBound::Finite {
            val: three.clone(),
            strict: false,
        }];
        let uppers = vec![UpperBound::Finite {
            val: three.clone(),
            strict: false,
        }];
        let (sat_hit, scanned_hit) = helly_decide(true, &lowers, &uppers, &[three.clone()]);
        assert!(!sat_hit);
        let _ = scanned_hit;
        assert_eq!(
            helly_decide_bounds(&lowers[0], &uppers[0], &[three.clone()]),
            (false, true)
        );
        let (sat_miss, _) = helly_decide(true, &lowers, &uppers, &[ExactRat::from_i64(4)]);
        assert!(sat_miss);

        // Open interval (1, 2) with dense excluded points inside -> must be true and skip E scan!
        let open_formula = BoolLRA::Conj(
            Box::new(BoolLRA::Conj(
                Box::new(BoolLRA::Atom(LinearAtom1D {
                    a: ExactRat::one(),
                    b: ExactRat::one(),
                    op: CmpOp::Gt,
                })),
                Box::new(BoolLRA::Atom(LinearAtom1D {
                    a: ExactRat::one(),
                    b: ExactRat::from_i64(2),
                    op: CmpOp::Lt,
                })),
            )),
            Box::new(BoolLRA::Atom(LinearAtom1D {
                a: ExactRat::from_i64(2),
                b: ExactRat::from_i64(3),
                op: CmpOp::Ne,
            })),
        );
        let (sat_open, tier) = tiered_decide_1(&open_formula);
        assert!(sat_open);
        assert_eq!(tier, RqcTierUsed::Helly { scanned_excl: false });
    }

    let ops = [CmpOp::Eq, CmpOp::Ne, CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge];
    for _ in 0..120 {
        let mut conj: Option<BoolLRA> = None;
        let num_atoms = rng.gen_range(1, 5) as usize;
        for _ in 0..num_atoms {
            let a = if rng.gen_range(0, 5) == 0 {
                ExactRat::zero()
            } else {
                rng.gen_rat(4)
            };
            let b = rng.gen_rat(6);
            let op = ops[(rng.next_u32() as usize) % ops.len()];
            let atom = BoolLRA::Atom(LinearAtom1D { a: a.clone(), b: b.clone(), op });
            // Sanity check sign_split_bound at sample points too
            let sb = sign_split_bound(&a, &b, op);
            let test_z = rng.gen_rat(5);
            let lhs = a.mul(&test_z);
            let expected = op.eval_rat(&lhs, &b);
            let got = match sb {
                crv_core::rqc::SignSplitBound::Guard(g) => g,
                crv_core::rqc::SignSplitBound::Bound { op: norm_op, threshold } => {
                    norm_op.eval_rat(&test_z, &threshold)
                }
            };
            assert_eq!(got, expected);

            conj = Some(match conj {
                None => atom,
                Some(prev) => BoolLRA::Conj(Box::new(prev), Box::new(atom)),
            });
        }
        let formula = conj.unwrap();
        let (ans, tier) = tiered_decide_1(&formula);
        assert!(matches!(tier, RqcTierUsed::Helly { .. }));
        rust_results.push(ans);
        smt_queries.push(format!("(exists ((z Real)) {})", bool_lra_smt(&formula, "z")));
    }

    let z3_out = run_z3_batch(&smt_queries);
    assert_eq!(z3_out.len(), rust_results.len());
    let mut mismatches = 0usize;
    let mut inconclusive = 0usize;
    for (&r, &z) in rust_results.iter().zip(z3_out.iter()) {
        match check_outcome(r, z) {
            OracleOutcome::Matched => {}
            OracleOutcome::Inconclusive => inconclusive += 1,
            OracleOutcome::Mismatch => mismatches += 1,
        }
    }
    assert_eq!(inconclusive, 0);
    assert_eq!(mismatches, 0);
}

#[test]
fn z3_sorted_cell_tier3_bool_lra_80_cases() {
    let mut rng = Lcg(0xCAFE_BABE_9988_7766);
    let ops = [CmpOp::Eq, CmpOp::Ne, CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge];
    let mut smt_queries = Vec::new();
    let mut rust_results = Vec::new();

    for case_idx in 0..80 {
        let mut nodes = Vec::new();
        for _ in 0..3 {
            let a = rng.gen_rat(3);
            let b = rng.gen_rat(5);
            let op = ops[(rng.next_u32() as usize) % ops.len()];
            let atom = BoolLRA::Atom(LinearAtom1D { a, b, op });
            nodes.push(if (rng.next_u32() % 2) == 0 {
                BoolLRA::Neg(Box::new(atom))
            } else {
                atom
            });
        }
        // Force Disj / Neg so Tier 3 SortedCell triggers
        let formula = if case_idx % 2 == 0 {
            BoolLRA::Disj(
                Box::new(BoolLRA::Conj(Box::new(nodes[0].clone()), Box::new(nodes[1].clone()))),
                Box::new(BoolLRA::Neg(Box::new(nodes[2].clone()))),
            )
        } else {
            BoolLRA::Conj(
                Box::new(BoolLRA::Disj(Box::new(nodes[0].clone()), Box::new(nodes[1].clone()))),
                Box::new(nodes[2].clone()),
            )
        };

        let roots = formula.roots_of();
        let samples = build_sample_points(&roots);
        assert!(!samples.is_empty());
        assert!(samples.len() <= 2 * roots.len() + 1);
        for w in samples.windows(2) {
            assert!(w[0].lt_rat(&w[1]), "samples must be strictly increasing");
        }
        for r in &roots {
            assert!(samples.iter().any(|s| s.eq_rat(r)), "root {r} missing from samples");
        }

        let (ans, tier) = tiered_decide_1(&formula);
        assert!(matches!(tier, RqcTierUsed::SortedCell { .. }));
        rust_results.push(ans);
        smt_queries.push(format!("(exists ((z Real)) {})", bool_lra_smt(&formula, "z")));
    }

    let z3_out = run_z3_batch(&smt_queries);
    let mut mismatches = 0usize;
    let mut inconclusive = 0usize;
    for (&r, &z) in rust_results.iter().zip(z3_out.iter()) {
        match check_outcome(r, z) {
            OracleOutcome::Matched => {}
            OracleOutcome::Inconclusive => inconclusive += 1,
            OracleOutcome::Mismatch => mismatches += 1,
        }
    }
    assert_eq!(inconclusive, 0);
    assert_eq!(mismatches, 0);
}

#[test]
fn z3_nested_m1_and_relational_compilation() {
    // [M-1]: ∃x ∃y. x + y == 3 && x - y == 1  (unique solution x = 2, y = 1)
    let x_plus_y_eq_3 = ArithAtom::new(
        CmpOp::Eq,
        Poly::var(1).add(Poly::var(0)),
        Poly::constant(ExactRat::from_i64(3)),
    );
    let x_minus_y_eq_1 = ArithAtom::new(
        CmpOp::Eq,
        Poly::var(1).sub(Poly::var(0)),
        Poly::constant(ExactRat::from_i64(1)),
    );
    let m1_body = CoreFormula::Conj(
        Box::new(CoreFormula::Atom(x_plus_y_eq_3.clone())),
        Box::new(CoreFormula::Atom(x_minus_y_eq_1.clone())),
    );
    let m1_formula = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(m1_body))));
    let plan = compile_lra(&m1_formula).expect("compile m1");

    let snap = Snapshot::new();
    let trace = IndexedTrace::from_parts(vec![ExactRat::zero()], vec![snap], 0).unwrap();
    assert!(eval_plan(&plan, &trace, 0, &[]));

    // Also test symbolic_elim_many directly and compare with Z3
    let qf = QFLinearFormula::Conj(
        Box::new(QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Add(
                Box::new(ConstAffineExpr::Var(1)),
                Box::new(ConstAffineExpr::Var(0)),
            ),
            rhs: ConstAffineExpr::Const(ExactRat::from_i64(3)),
        })),
        Box::new(QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Sub(
                Box::new(ConstAffineExpr::Var(1)),
                Box::new(ConstAffineExpr::Var(0)),
            ),
            rhs: ConstAffineExpr::Const(ExactRat::from_i64(1)),
        })),
    );
    let elim1 = qf.symbolic_elim_1();
    assert_eq!(elim1.eval_rat(&[ExactRat::from_i64(1)]), Some(false));
    assert_eq!(elim1.eval_rat(&[ExactRat::from_i64(2)]), Some(true));
    assert_eq!(qf.symbolic_elim_many(2).eval_rat(&[]), Some(true));

    let smt = vec![
        format!("(exists ((x Real) (y Real)) {})", qf_lra_smt(&qf, &["y", "x"])),
    ];
    assert_eq!(run_z3_batch(&smt), vec![Some(true)]);

    // Inconsistent parallel lines: ∃x ∃y. x + y == 3 && x + y == 4
    let unsat_nested = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(x_plus_y_eq_3)),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(1).add(Poly::var(0)),
            Poly::constant(ExactRat::from_i64(4)),
        ))),
    )))));
    let unsat_plan = compile_lra(&unsat_nested).expect("compile unsat");
    assert!(!eval_plan(&unsat_plan, &trace, 0, &[]));

    // [m-1] Relational instantiation: positive vs negated ∃z. ¬P(z)
    let mut s_pos = Snapshot::new();
    s_pos.insert("P", vec![vec![ExactRat::from_i64(7)]]);
    let tr_pos = IndexedTrace::from_parts(vec![ExactRat::zero()], vec![s_pos], 0).unwrap();

    let mut s_neg = Snapshot::new();
    s_neg.insert("P", vec![vec![ExactRat::zero()]]);
    let tr_neg = IndexedTrace::from_parts(vec![ExactRat::zero()], vec![s_neg], 0).unwrap();

    let pos_rel = CoreFormula::ExR(Box::new(CoreFormula::Rel {
        rel: "P".to_string(),
        args: vec![0],
    }));
    let neg_rel = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Rel {
        rel: "P".to_string(),
        args: vec![0],
    }))));
    let plan_pos = compile_lra(&pos_rel).unwrap();
    let plan_neg = compile_lra(&neg_rel).unwrap();
    assert!(eval_plan(&plan_pos, &tr_pos, 0, &[]));
    assert!(!eval_plan(&plan_pos, &IndexedTrace::from_parts(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap(), 0, &[]));
    assert!(eval_plan(&plan_neg, &tr_neg, 0, &[]));

    // Parametric fallback inside ExAdom: ∃_adom y. P(y) ∧ (∃_R z. y * z > 1)
    let param_formula = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "P".to_string(),
            args: vec![0],
        }),
        Box::new(CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Gt,
            Poly::var(1).mul(Poly::var(0)),
            Poly::constant(ExactRat::one()),
        ))))),
    )));
    let param_plan = compile_lra(&param_formula).expect("parametric fallback under exAdom");
    assert!(eval_plan(&param_plan, &tr_pos, 0, &[])); // y=7, 7*z>1 satisfiable
    assert!(!eval_plan(&param_plan, &tr_neg, 0, &[])); // y=0, 0*z>1 unsatisfiable
}

#[test]
fn two_sided_temporal_slice_tp_and_compile_errors() {
    let mut s0 = Snapshot::new();
    s0.insert("Q", vec![vec![ExactRat::from_i64(1)]]);
    let mut s1 = Snapshot::new();
    s1.insert("P", vec![vec![ExactRat::from_i64(10)]]);
    let mut s2 = Snapshot::new();
    s2.insert("R", vec![vec![ExactRat::from_i64(10)]]);

    let trace = IndexedTrace::from_parts(
        vec![ExactRat::from_i64(0), ExactRat::from_i64(5), ExactRat::from_i64(9)],
        vec![s0, s1, s2],
        100, // base_idx = 100
    )
    .unwrap();
    assert!(trace.is_strict_mono());

    // At i=1 (ts=5, global_idx=101): Past(0..=5, Q(x)) ∧ Eventually(0..=5, R(y) ∧ y == x) ∧ Tp(t) with t == 101
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let formula = CoreFormula::Conj(
        Box::new(CoreFormula::Once(
            iv.clone(),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Rel {
                rel: "Q".to_string(),
                args: vec![0],
            }))),
        )),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Eventually(
                iv.clone(),
                Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Rel {
                    rel: "R".to_string(),
                    args: vec![0],
                }))),
            )),
            Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Tp(0)),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Eq,
                    Poly::var(0),
                    Poly::constant(ExactRat::from_i64(101)),
                ))),
            )))),
        )),
    );
    let plan = compile_lra(&formula).unwrap();
    assert!(eval_plan(&plan, &trace, 1, &[]));
    assert!(!eval_plan(&plan, &trace, 2, &[])); // global_idx is 102, not 101

    // Error paths
    let bad_iv = Interval {
        left: ExactRat::from_i64(5),
        right: RightBound::Finite(ExactRat::from_i64(2)),
        left_open: false,
        right_open: false,
    };
    assert_eq!(
        compile_lra(&CoreFormula::Once(
            bad_iv,
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::constant(ExactRat::zero()),
                Poly::constant(ExactRat::zero())
            )))
        )),
        Err(CompileError::MalformedInterval)
    );

    let unguarded = CoreFormula::ExAdom(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::var(0),
        Poly::constant(ExactRat::zero()),
    ))));
    assert_eq!(compile_lra(&unguarded), Err(CompileError::UnguardedAdom));

    let unbounded = CoreFormula::Once(
        Interval::unbounded(ExactRat::zero(), false),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::constant(ExactRat::zero()),
            Poly::constant(ExactRat::zero()),
        ))),
    );
    assert_eq!(compile_lra(&unbounded), Err(CompileError::UnboundedHorizon));

    let non_affine = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Gt,
        Poly::var(0).mul(Poly::var(0)),
        Poly::constant(ExactRat::one()),
    ));
    assert_eq!(compile_lra(&non_affine), Err(CompileError::NonAffineProduct));
}

fn assert_z3_lra_equiv_batch(queries: &[(Vec<String>, String, String)]) {
    let mut script = String::from("(set-logic LRA)\n");
    for (free_decls, lhs_smt, rhs_smt) in queries {
        script.push_str("(push 1)\n");
        for decl in free_decls {
            script.push_str(&format!("(declare-const {decl} Real)\n"));
        }
        script.push_str(&format!(
            "(assert (xor {lhs_smt} {rhs_smt}))\n(check-sat-using (then qe smt))\n(pop 1)\n"
        ));
    }
    let mut child = Command::new("/usr/bin/z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("failed to spawn /usr/bin/z3");
    {
        let stdin = child.stdin.as_mut().expect("z3 stdin");
        stdin.write_all(script.as_bytes()).expect("write to z3");
    }
    let output = child.wait_with_output().expect("wait on z3");
    assert!(
        output.status.success(),
        "z3 exited with {}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let results: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect();
    assert_eq!(
        results.len(),
        queries.len(),
        "expected {} z3 answers, got {}: {:?}",
        queries.len(),
        results.len(),
        results
    );
    for (idx, res) in results.iter().enumerate() {
        assert_eq!(
            *res, "unsat",
            "query {idx} failed equivalence check (got {res}): lhs={}, rhs={}",
            queries[idx].1, queries[idx].2
        );
    }
}

fn qf_node_count(f: &QFLinearFormula) -> usize {
    match f {
        QFLinearFormula::Atom(_) => 1,
        QFLinearFormula::Neg(inner) => 1 + qf_node_count(inner),
        QFLinearFormula::Conj(lhs, rhs) | QFLinearFormula::Disj(lhs, rhs) => {
            1 + qf_node_count(lhs) + qf_node_count(rhs)
        }
    }
}

fn qf_atom(op: CmpOp, lhs: ConstAffineExpr, rhs: ConstAffineExpr) -> QFLinearFormula {
    QFLinearFormula::Atom(ConstAffineAtom { op, lhs, rhs })
}

fn gen_small_rat(rng: &mut Lcg) -> ExactRat {
    let num = rng.gen_range(-3, 3) as i128;
    let dens = [1i128, 2, 3];
    let den = dens[(rng.next_u32() as usize) % dens.len()];
    ExactRat::new(num, den)
}

fn gen_free_affine_expr(rng: &mut Lcg, start_var: usize, total_vars: usize) -> ConstAffineExpr {
    let mut acc = ConstAffineExpr::Const(gen_small_rat(rng));
    for v in start_var..total_vars {
        if rng.gen_range(0, 1) == 1 || v == start_var {
            let c = gen_small_rat(rng);
            if !c.is_zero() {
                acc = ConstAffineExpr::Add(
                    Box::new(acc),
                    Box::new(ConstAffineExpr::Smul(c, Box::new(ConstAffineExpr::Var(v)))),
                );
            }
        }
    }
    acc
}

fn gen_random_lra_atom(rng: &mut Lcg, total_vars: usize) -> QFLinearFormula {
    let ops = [
        CmpOp::Eq,
        CmpOp::Ne,
        CmpOp::Lt,
        CmpOp::Le,
        CmpOp::Gt,
        CmpOp::Ge,
    ];
    let op = ops[(rng.next_u32() as usize) % ops.len()];
    let kind = rng.gen_range(0, 4);
    let rest_l = gen_free_affine_expr(rng, 1, total_vars);
    let rest_r = gen_free_affine_expr(rng, 1, total_vars);
    match kind {
        // Effective k = 0 with explicit Var(0) cancellation on both sides
        0 => qf_atom(
            op,
            ConstAffineExpr::Add(Box::new(ConstAffineExpr::Var(0)), Box::new(rest_l)),
            ConstAffineExpr::Add(Box::new(ConstAffineExpr::Var(0)), Box::new(rest_r)),
        ),
        // Independent of Var(0)
        1 => qf_atom(op, rest_l, rest_r),
        // Positive or negative coefficient on Var(0)
        _ => {
            let mut k = gen_small_rat(rng);
            if k.is_zero() {
                k = ExactRat::from_i64(if kind % 2 == 0 { 1 } else { -2 });
            }
            let lhs = ConstAffineExpr::Add(
                Box::new(ConstAffineExpr::Smul(k, Box::new(ConstAffineExpr::Var(0)))),
                Box::new(rest_l),
            );
            qf_atom(op, lhs, rest_r)
        }
    }
}

fn gen_random_lra_matrix(rng: &mut Lcg, binders: usize, free_vars: usize) -> QFLinearFormula {
    let total_vars = binders + free_vars;
    let num_clauses = rng.gen_range(2, 4) as usize;
    let mut clauses = Vec::with_capacity(num_clauses);
    for _ in 0..num_clauses {
        let width = rng.gen_range(1, 3) as usize;
        let mut lits = Vec::with_capacity(width);
        for _ in 0..width {
            let atom = gen_random_lra_atom(rng, total_vars);
            if rng.gen_range(0, 3) == 0 {
                lits.push(QFLinearFormula::Neg(Box::new(atom)));
            } else {
                lits.push(atom);
            }
        }
        let clause = if width == 1 {
            lits.pop().unwrap()
        } else {
            or_all(lits)
        };
        clauses.push(clause);
    }
    and_all(clauses)
}

#[test]
fn z3_lra_vsubst_open_param_xor_and_cnf_guard() {
    let mut queries: Vec<(Vec<String>, String, String)> = Vec::new();

    // 1. Tag-collision regression: ∃z. z >= a ∧ ((u = 0 ∧ z <= a) ∨ (u != 0 ∧ z != a))
    // Bindings: Var(0)=z, Var(1)=a, Var(2)=u
    let tag_matrix = QFLinearFormula::Conj(
        Box::new(qf_atom(
            CmpOp::Ge,
            ConstAffineExpr::Var(0),
            ConstAffineExpr::Var(1),
        )),
        Box::new(or_all(vec![
            and_all(vec![
                qf_atom(
                    CmpOp::Eq,
                    ConstAffineExpr::Var(2),
                    ConstAffineExpr::Const(ExactRat::zero()),
                ),
                qf_atom(
                    CmpOp::Le,
                    ConstAffineExpr::Var(0),
                    ConstAffineExpr::Var(1),
                ),
            ]),
            and_all(vec![
                qf_atom(
                    CmpOp::Ne,
                    ConstAffineExpr::Var(2),
                    ConstAffineExpr::Const(ExactRat::zero()),
                ),
                qf_atom(
                    CmpOp::Ne,
                    ConstAffineExpr::Var(0),
                    ConstAffineExpr::Var(1),
                ),
            ]),
        ])),
    );
    let tag_elim = tag_matrix.symbolic_elim_1();
    let tag_quant = format!(
        "(exists ((z Real)) {})",
        qf_lra_smt(&tag_matrix, &["z", "a", "u"])
    );
    let tag_elim_smt = qf_lra_smt(&tag_elim, &["a", "u"]);
    queries.push((
        vec!["a".to_string(), "u".to_string()],
        tag_quant,
        tag_elim_smt.clone(),
    ));
    queries.push((
        vec!["a".to_string(), "u".to_string()],
        tag_elim_smt,
        "true".to_string(),
    ));

    // 2. gpt-6.2-astra 2-binder regression:
    // ∃x ∃z. 2x = u ∧ z >= x ∧ z != x ∧ z <= v  <->  u < 2v
    // Bindings: Var(0)=z, Var(1)=x, Var(2)=u, Var(3)=v
    let two_binder = and_all(vec![
        qf_atom(
            CmpOp::Eq,
            ConstAffineExpr::Smul(ExactRat::from_i64(2), Box::new(ConstAffineExpr::Var(1))),
            ConstAffineExpr::Var(2),
        ),
        qf_atom(
            CmpOp::Ge,
            ConstAffineExpr::Var(0),
            ConstAffineExpr::Var(1),
        ),
        qf_atom(
            CmpOp::Ne,
            ConstAffineExpr::Var(0),
            ConstAffineExpr::Var(1),
        ),
        qf_atom(
            CmpOp::Le,
            ConstAffineExpr::Var(0),
            ConstAffineExpr::Var(3),
        ),
    ]);
    let elim2 = two_binder.symbolic_elim_many(2);
    let two_quant = format!(
        "(exists ((x Real) (z Real)) {})",
        qf_lra_smt(&two_binder, &["z", "x", "u", "v"])
    );
    let elim2_smt = qf_lra_smt(&elim2, &["u", "v"]);
    queries.push((
        vec!["u".to_string(), "v".to_string()],
        two_quant,
        elim2_smt.clone(),
    ));
    queries.push((
        vec!["u".to_string(), "v".to_string()],
        elim2_smt,
        "(< u (* 2.0 v))".to_string(),
    ));

    // 3. gpt-6.2-astra 3-binder regression:
    // ∃x ∃y ∃z. 2x = u ∧ 3y = x ∧ z + y = z + v ∧ -2z < -2y ∧ z < w  <->  u = 6v ∧ v < w
    // Bindings: Var(0)=z, Var(1)=y, Var(2)=x, Var(3)=u, Var(4)=v, Var(5)=w
    let three_binder = and_all(vec![
        qf_atom(
            CmpOp::Eq,
            ConstAffineExpr::Smul(ExactRat::from_i64(2), Box::new(ConstAffineExpr::Var(2))),
            ConstAffineExpr::Var(3),
        ),
        qf_atom(
            CmpOp::Eq,
            ConstAffineExpr::Smul(ExactRat::from_i64(3), Box::new(ConstAffineExpr::Var(1))),
            ConstAffineExpr::Var(2),
        ),
        qf_atom(
            CmpOp::Eq,
            ConstAffineExpr::Add(
                Box::new(ConstAffineExpr::Var(0)),
                Box::new(ConstAffineExpr::Var(1)),
            ),
            ConstAffineExpr::Add(
                Box::new(ConstAffineExpr::Var(0)),
                Box::new(ConstAffineExpr::Var(4)),
            ),
        ),
        qf_atom(
            CmpOp::Lt,
            ConstAffineExpr::Smul(ExactRat::from_i64(-2), Box::new(ConstAffineExpr::Var(0))),
            ConstAffineExpr::Smul(ExactRat::from_i64(-2), Box::new(ConstAffineExpr::Var(1))),
        ),
        qf_atom(
            CmpOp::Lt,
            ConstAffineExpr::Var(0),
            ConstAffineExpr::Var(5),
        ),
    ]);
    let elim3 = three_binder.symbolic_elim_many(3);
    let three_quant = format!(
        "(exists ((x Real) (y Real) (z Real)) {})",
        qf_lra_smt(&three_binder, &["z", "y", "x", "u", "v", "w"])
    );
    let elim3_smt = qf_lra_smt(&elim3, &["u", "v", "w"]);
    queries.push((
        vec!["u".to_string(), "v".to_string(), "w".to_string()],
        three_quant,
        elim3_smt.clone(),
    ));
    queries.push((
        vec!["u".to_string(), "v".to_string(), "w".to_string()],
        elim3_smt,
        "(and (= u (* 6.0 v)) (< v w))".to_string(),
    ));

    // 4. 10-clause CNF blowup guard: must stay polynomial (< 500 nodes) and exact.
    // Bindings: Var(0)=z, Var(1)=u, Var(2)=v
    let mut cnf_factors = vec![qf_atom(
        CmpOp::Le,
        ConstAffineExpr::Var(1),
        ConstAffineExpr::Add(
            Box::new(ConstAffineExpr::Var(2)),
            Box::new(ConstAffineExpr::Const(ExactRat::from_i64(5))),
        ),
    )];
    for k in 0..10i64 {
        let left_branch = qf_atom(
            CmpOp::Le,
            ConstAffineExpr::Smul(
                ExactRat::from_i64(k + 1),
                Box::new(ConstAffineExpr::Var(0)),
            ),
            ConstAffineExpr::Add(
                Box::new(ConstAffineExpr::Const(ExactRat::from_i64(k))),
                Box::new(ConstAffineExpr::Var(1)),
            ),
        );
        let right_branch = qf_atom(
            CmpOp::Le,
            ConstAffineExpr::Smul(ExactRat::from_i64(-2), Box::new(ConstAffineExpr::Var(0))),
            ConstAffineExpr::Sub(
                Box::new(ConstAffineExpr::Const(ExactRat::from_i64(3 * k))),
                Box::new(ConstAffineExpr::Var(2)),
            ),
        );
        cnf_factors.push(or_all(vec![left_branch, right_branch]));
    }
    let cnf = and_all(cnf_factors);
    let cnf_elim = cnf.symbolic_elim_1();
    assert!(
        qf_node_count(&cnf_elim) < 500,
        "10-clause CNF elimination blew up to {} nodes",
        qf_node_count(&cnf_elim)
    );
    queries.push((
        vec!["u".to_string(), "v".to_string()],
        format!("(exists ((z Real)) {})", qf_lra_smt(&cnf, &["z", "u", "v"])),
        qf_lra_smt(&cnf_elim, &["u", "v"]),
    ));

    // 5. 45 randomized open-parameter 2-binder (25) and 3-binder (20) LRA formulas
    let mut rng = Lcg(0x9E37_79B9_7F4A_7C15);
    for _ in 0..25 {
        let matrix = gen_random_lra_matrix(&mut rng, 2, 2);
        let elim = matrix.symbolic_elim_many(2);
        queries.push((
            vec!["u".to_string(), "v".to_string()],
            format!(
                "(exists ((x Real) (z Real)) {})",
                qf_lra_smt(&matrix, &["z", "x", "u", "v"])
            ),
            qf_lra_smt(&elim, &["u", "v"]),
        ));
    }
    for _ in 0..20 {
        let matrix = gen_random_lra_matrix(&mut rng, 3, 2);
        let elim = matrix.symbolic_elim_many(3);
        queries.push((
            vec!["u".to_string(), "v".to_string()],
            format!(
                "(exists ((x Real) (y Real) (z Real)) {})",
                qf_lra_smt(&matrix, &["z", "y", "x", "u", "v"])
            ),
            qf_lra_smt(&elim, &["u", "v"]),
        ));
    }

    assert_z3_lra_equiv_batch(&queries);
}

#[test]
fn balanced_and_all_2048_helly_tier2_flatten() {
    // 1. Wide open/satisfiable 2048-atom balanced conjunction -> Tier 2 Helly skips E
    let mut atoms = Vec::with_capacity(2048);
    for i in 0..1024i64 {
        atoms.push(qf_atom(
            CmpOp::Ge,
            ConstAffineExpr::Var(0),
            ConstAffineExpr::Const(ExactRat::new(i as i128, 4)),
        ));
    }
    for i in 0..1023i64 {
        atoms.push(qf_atom(
            CmpOp::Le,
            ConstAffineExpr::Var(0),
            ConstAffineExpr::Const(ExactRat::from_i64(300 + i)),
        ));
    }
    atoms.push(qf_atom(
        CmpOp::Ne,
        ConstAffineExpr::Var(0),
        ConstAffineExpr::Const(ExactRat::from_i64(280)),
    ));
    let conj_qf = and_all(atoms);
    let lra = conj_qf.linearize(&[]).expect("well-formed linearize");
    let bounds = lra.flatten_conj().expect("pure conj must flatten");
    assert_eq!(bounds.lowers.len(), 1024);
    assert_eq!(bounds.uppers.len(), 1023);
    assert_eq!(bounds.excluded.len(), 1);
    assert_eq!(
        tiered_decide_1(&lra),
        (
            true,
            RqcTierUsed::Helly {
                scanned_excl: false,
            }
        )
    );

    // 2. Closed singleton [280, 280] \ {280} -> Tier 2 Helly scans E -> false
    let mut singleton_atoms = Vec::with_capacity(2048);
    for i in 0..1024i64 {
        // Max lower is i=1023 -> 280
        let val = ExactRat::from_i64(280 - (1023 - i));
        singleton_atoms.push(qf_atom(
            CmpOp::Ge,
            ConstAffineExpr::Var(0),
            ConstAffineExpr::Const(val),
        ));
    }
    for i in 0..1023i64 {
        // Min upper is i=0 -> 280
        let val = ExactRat::from_i64(280 + i);
        singleton_atoms.push(qf_atom(
            CmpOp::Le,
            ConstAffineExpr::Var(0),
            ConstAffineExpr::Const(val),
        ));
    }
    singleton_atoms.push(qf_atom(
        CmpOp::Ne,
        ConstAffineExpr::Var(0),
        ConstAffineExpr::Const(ExactRat::from_i64(280)),
    ));
    let singleton_lra = and_all(singleton_atoms)
        .linearize(&[])
        .expect("well-formed linearize");
    let singleton_bounds = singleton_lra.flatten_conj().expect("singleton must flatten");
    assert_eq!(singleton_bounds.lowers.len(), 1024);
    assert_eq!(singleton_bounds.uppers.len(), 1023);
    assert_eq!(singleton_bounds.excluded.len(), 1);
    assert_eq!(
        tiered_decide_1(&singleton_lra),
        (
            false,
            RqcTierUsed::Helly {
                scanned_excl: true,
            }
        )
    );
}

#[test]
fn coupled_two_sided_temporal_nested_project_hand_oracle() {
    let mut s0 = Snapshot::new();
    s0.insert("L", vec![vec![ExactRat::from_i64(1)]]);
    s0.insert("Flag", vec![vec![]]);

    let mut s1 = Snapshot::new();
    s1.insert("L", vec![vec![ExactRat::from_i64(4)]]);
    s1.insert("U", vec![vec![ExactRat::from_i64(4)]]);

    let mut s2 = Snapshot::new();
    s2.insert("Flag", vec![vec![]]);
    s2.insert("U", vec![vec![ExactRat::from_i64(3)]]);

    let mut s3 = Snapshot::new();
    s3.insert("L", vec![vec![ExactRat::from_i64(2)]]);
    s3.insert("Flag", vec![vec![]]);

    let mut s4 = Snapshot::new();
    s4.insert(
        "U",
        vec![vec![ExactRat::from_i64(2)], vec![ExactRat::from_i64(6)]],
    );

    let trace = IndexedTrace::from_parts(
        vec![
            ExactRat::from_i64(0),
            ExactRat::from_i64(2),
            ExactRat::from_i64(2),
            ExactRat::from_i64(5),
            ExactRat::from_i64(8),
        ],
        vec![s0, s1, s2, s3, s4],
        50,
    )
    .unwrap();

    // Inner context: z=Var(0), x=Var(1), w=Var(2)
    let past_arm = CoreFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(2)),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "L".to_string(),
                args: vec![1],
            }),
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Rel {
                    rel: "Flag".to_string(),
                    args: vec![],
                }),
                Box::new(CoreFormula::Conj(
                    Box::new(CoreFormula::Neg(Box::new(CoreFormula::Rel {
                        rel: "Empty".to_string(),
                        args: vec![0],
                    }))),
                    Box::new(CoreFormula::Conj(
                        Box::new(CoreFormula::Atom(ArithAtom::new(
                            CmpOp::Ge,
                            Poly::var(0),
                            Poly::var(1),
                        ))),
                        Box::new(CoreFormula::Atom(ArithAtom::new(
                            CmpOp::Ne,
                            Poly::var(0),
                            Poly::var(1),
                        ))),
                    )),
                )),
            )),
        )),
    );

    // FutureArm binder u=Var(0), z=Var(1), x=Var(2), w=Var(3)
    let future_arm = CoreFormula::Eventually(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(3)),
        Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "U".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Le,
                    Poly::var(1),
                    Poly::var(0),
                ))),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Le,
                    Poly::var(0).add(Poly::var(2)),
                    Poly::var(3),
                ))),
            )),
        )))),
    );

    // AnchorTpArm binder g=Var(0), z=Var(1), x=Var(2), w=Var(3)
    let anchor_tp_arm = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Tp(0)),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Le,
            Poly::var(0).add(Poly::var(1)),
            Poly::var(3).add(Poly::constant(ExactRat::from_i64(53))),
        ))),
    )));

    let formula = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(past_arm),
        Box::new(CoreFormula::Conj(
            Box::new(future_arm),
            Box::new(anchor_tp_arm),
        )),
    )))));

    let plan = compile_lra(&formula).expect("compile coupled nested temporal ExR");
    assert!(
        matches!(
            plan.body(),
            ExecutableQuery::Affine(QueryPlan::Project(inner))
                if matches!(inner.as_ref(), QueryPlan::Project(_))
        ),
        "expected nested QueryPlan::Project, got {:?}",
        plan.body()
    );

    let hand_oracle = |i: usize, w: &ExactRat| -> bool {
        let (xs, us): (&[i64], &[i64]) = match i {
            0 => (&[1], &[4, 3]),
            1 => (&[1], &[4, 3]),
            2 => (&[1], &[3]),
            3 => (&[2], &[2, 6]),
            4 => (&[], &[2, 6]),
            _ => unreachable!(),
        };
        xs.iter().any(|&x| {
            us.iter().any(|&u| {
                ExactRat::from_i64(u + x).le_rat(w)
                    && x < u
                    && ExactRat::from_i64(x).lt_rat(&w.add(&ExactRat::from_i64(3 - i as i64)))
            })
        })
    };

    let w_values = [
        ExactRat::from_i64(-2),
        ExactRat::from_i64(0),
        ExactRat::from_i64(3),
        ExactRat::new(7, 2),
        ExactRat::from_i64(4),
        ExactRat::new(9, 2),
        ExactRat::from_i64(5),
        ExactRat::from_i64(8),
        ExactRat::from_i64(12),
    ];

    assert!(!eval_plan(&plan, &trace, 3, &[ExactRat::from_i64(4)]));
    assert!(eval_plan(&plan, &trace, 3, &[ExactRat::from_i64(8)]));

    for i in 0..5 {
        for w in &w_values {
            let expected = hand_oracle(i, w);
            let actual = eval_plan(&plan, &trace, i, &[w.clone()]);
            assert_eq!(actual, expected, "mismatch at anchor i={i}, w={w:?}");
            assert_eq!(try_eval_plan(&plan, &trace, i, &[w.clone()]), Ok(expected));
        }
    }

    // Round-4 Finding #3: compile_lra rejects non-wf constants and try_eval_plan rejects 1/0 env.
    let bad_lit = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::var(0).add(Poly::constant(ExactRat::Small { num: 1, den: 0 })),
        Poly::constant(ExactRat::zero()),
    ));
    assert_eq!(compile_lra(&bad_lit), Err(CompileError::MalformedInterval));

    let x_plus_1 = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::var(0).add(Poly::constant(ExactRat::one())),
        Poly::constant(ExactRat::zero()),
    ));
    let x_plan = compile_lra(&x_plus_1).unwrap();
    let unit_tr = IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
    assert_eq!(
        try_eval_plan(&x_plan, &unit_tr, 0, &[ExactRat::Small { num: 1, den: 0 }]),
        Err(NraEvalError::MalformedEnv)
    );
    let big_raw_div0 = ExactRat::Big(BigRat(BigRational::new_raw(
        BigInt::from(1),
        BigInt::from(0),
    )));
    assert_eq!(
        try_eval_plan(&x_plan, &unit_tr, 0, &[big_raw_div0]),
        Err(NraEvalError::MalformedEnv)
    );
    assert_eq!(
        try_eval_plan(&x_plan, &unit_tr, 1, &[ExactRat::from_i64(-1)]),
        Err(NraEvalError::MalformedTrace)
    );

    // Round-5 Finding #5: Snapshot::insert("R", [[1/0]]) suppresses malformed values
    let mut bad_snap = Snapshot::new();
    bad_snap.insert("R", vec![vec![ExactRat::Small { num: 1, den: 0 }]]);
    assert!(!bad_snap.holds("R", &[ExactRat::Small { num: 1, den: 0 }]));
    assert!(bad_snap.active_domain_values().is_empty());
    assert!(!ExactRat::Small { num: 0, den: 0 }.is_zero());
}

#[test]
fn lra_option_eval_rat_and_instantiate_reject_malformed_rationals() {
    use crv_core::compiler::{ParametricAtom, ParametricMatrix};

    let bad_values = [
        ExactRat::Small { num: 0, den: 0 },
        ExactRat::Small { num: 1, den: 0 },
        ExactRat::Small { num: 1, den: -2 },
        ExactRat::Big(BigRat(BigRational::new_raw(BigInt::from(0), BigInt::from(0)))),
        ExactRat::Big(BigRat(BigRational::new_raw(BigInt::from(1), BigInt::from(0)))),
        ExactRat::Big(BigRat(BigRational::new_raw(
            BigInt::from(1),
            BigInt::from(-2),
        ))),
    ];
    for bad in &bad_values {
        let bad_expr = ConstAffineExpr::Const(bad.clone());
        assert_eq!(bad_expr.try_eval_const(), None);
        assert_eq!(bad_expr.eval_rat(&[]), None);

        let wrapped_add = ConstAffineExpr::Add(
            Box::new(ConstAffineExpr::Const(ExactRat::zero())),
            Box::new(bad_expr.clone()),
        );
        assert_eq!(wrapped_add.try_eval_const(), None);
        assert_eq!(wrapped_add.eval_rat(&[]), None);

        let well_expr = ConstAffineExpr::Var(0);
        assert_eq!(well_expr.eval_rat(std::slice::from_ref(bad)), None);

        let bad_atom = ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: bad_expr.clone(),
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        };
        assert_eq!(bad_atom.eval_rat(&[]), None);
        let well_atom = ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Var(0),
            rhs: ConstAffineExpr::Var(0),
        };
        assert_eq!(well_atom.eval_rat(std::slice::from_ref(bad)), None);

        let qf_bad = QFLinearFormula::Atom(bad_atom);
        let qf_neg = QFLinearFormula::Neg(Box::new(qf_bad.clone()));
        assert_eq!(qf_bad.eval_rat(&[]), None);
        assert_eq!(qf_neg.eval_rat(&[]), None);

        let qf_well = QFLinearFormula::Atom(well_atom);
        assert_eq!(qf_well.eval_rat(std::slice::from_ref(bad)), None);

        let pa = ParametricAtom {
            slope: Some(Poly::Const(bad.clone())),
            bound: Poly::Const(ExactRat::zero()),
            op: CmpOp::Eq,
        };
        assert_eq!(pa.instantiate(&[]), None);
        let pm = ParametricMatrix::Atom(ParametricAtom {
            slope: Some(Poly::Var(0)),
            bound: Poly::Const(ExactRat::zero()),
            op: CmpOp::Eq,
        });
        assert_eq!(pm.instantiate(std::slice::from_ref(bad)), None);
        let pm_bad = ParametricMatrix::Neg(Box::new(ParametricMatrix::Atom(pa)));
        assert_eq!(pm_bad.instantiate(&[]), None);

        // QFLinearFormula::as_const_bool and subst_zero must NOT short-circuit away malformed terms.
        let false_atom = QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Const(ExactRat::zero()),
            rhs: ConstAffineExpr::Const(ExactRat::one()),
        });
        let true_atom = QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Const(ExactRat::zero()),
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        });
        let bad_atom_qf = QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: bad_expr.clone(),
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        });
        let conj_false_bad = QFLinearFormula::Conj(
            Box::new(false_atom.clone()),
            Box::new(bad_atom_qf.clone()),
        );
        let disj_true_bad = QFLinearFormula::Disj(
            Box::new(true_atom.clone()),
            Box::new(bad_atom_qf.clone()),
        );
        assert_eq!(conj_false_bad.as_const_bool(), None);
        assert_eq!(disj_true_bad.as_const_bool(), None);
        assert!(!conj_false_bad.subst_zero(&ConstAffineExpr::Const(ExactRat::zero())).all_rats_wf());
        assert!(!disj_true_bad.subst_zero(&ConstAffineExpr::Const(ExactRat::zero())).all_rats_wf());

        let var0_eq_0 = QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Var(0),
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        });
        let conj_false_var0 = QFLinearFormula::Conj(Box::new(false_atom), Box::new(var0_eq_0.clone()));
        let disj_true_var0 = QFLinearFormula::Disj(Box::new(true_atom), Box::new(var0_eq_0));
        let sub_conj = conj_false_var0.subst_zero(&bad_expr);
        let sub_disj = disj_true_var0.subst_zero(&bad_expr);
        assert!(!sub_conj.all_rats_wf());
        assert!(!sub_disj.all_rats_wf());
        assert_eq!(sub_conj.as_const_bool(), None);
        assert_eq!(sub_disj.as_const_bool(), None);
        assert_eq!(sub_conj.eval_rat(&[]), None);
        assert_eq!(sub_disj.eval_rat(&[]), None);

        // Minor #4 & #5: ConstAffineExpr::split_zero, ConstAffineAtom::{boundary, try_linearize, linearize},
        // QFLinearFormula::linearize, and QueryPlan::eval_local must return None on malformed inputs.
        let bad_scaled_expr = ConstAffineExpr::Smul(bad.clone(), Box::new(ConstAffineExpr::Var(0)));
        assert_eq!(bad_scaled_expr.split_zero(), None);
        assert_eq!(
            ConstAffineExpr::Add(Box::new(ConstAffineExpr::Var(0)), Box::new(bad_expr.clone())).split_zero(),
            None
        );
        let bad_scaled_atom = ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: bad_scaled_expr.clone(),
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        };
        assert_eq!(bad_scaled_atom.boundary(), None);
        assert_eq!(bad_scaled_atom.try_linearize(&[]), None);
        assert_eq!(bad_scaled_atom.linearize(&[]), None);
        let eq_bad_bad = ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: bad_expr.clone(),
            rhs: bad_expr.clone(),
        };
        assert_eq!(eq_bad_bad.boundary(), None);
        assert_eq!(eq_bad_bad.try_linearize(&[]), None);
        assert_eq!(eq_bad_bad.linearize(&[]), None);

        let wf_var0_eq_0 = ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Var(0),
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        };
        let wf_var1_eq_0 = ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Var(1),
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        };
        assert_eq!(wf_var1_eq_0.try_linearize(std::slice::from_ref(bad)), None);
        assert_eq!(wf_var1_eq_0.linearize(std::slice::from_ref(bad)), None);

        assert_eq!(QFLinearFormula::Atom(bad_scaled_atom).linearize(&[]), None);
        assert_eq!(QFLinearFormula::Atom(eq_bad_bad).linearize(&[]), None);
        assert_eq!(conj_false_bad.linearize(&[]), None);
        assert_eq!(disj_true_bad.linearize(&[]), None);
        assert_eq!(
            QFLinearFormula::Atom(wf_var1_eq_0).linearize(std::slice::from_ref(bad)),
            None
        );

        let wf_trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
        let mut bad_snap = Snapshot::new();
        bad_snap.insert("R", vec![vec![bad.clone()]]);
        assert!(!bad_snap.is_wf());
        assert!(IndexedTrace::try_new(vec![ExactRat::zero()], vec![bad_snap.clone()], 0).is_none());
        assert!(IndexedTrace::from_parts(vec![ExactRat::zero()], vec![bad_snap], 0).is_err());
        let bad_plan = QueryPlan::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: bad_scaled_expr,
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        });
        let wf_plan = QueryPlan::Atom(wf_var0_eq_0);
        assert_eq!(bad_plan.eval_local(&wf_trace, 0, &[]), None);
        assert_eq!(wf_plan.eval_local(&wf_trace, 1, &[]), None);
        assert_eq!(wf_plan.eval_local(&wf_trace, 0, std::slice::from_ref(bad)), None);

        // Blocking #2: dead-branch malformed QueryPlan at i = 0 (e.g. Prev at index 0) must return None.
        let bad_iv = Interval {
            left: bad.clone(),
            left_open: false,
            right: RightBound::Finite(ExactRat::zero()),
            right_open: false,
        };
        let dead_bad_iv = QueryPlan::Prev(bad_iv.clone(), Box::new(wf_plan.clone()));
        let dead_bad_child = QueryPlan::Prev(
            Interval::closed(ExactRat::zero(), ExactRat::zero()),
            Box::new(bad_plan.clone()),
        );
        let dead_bad_both = QueryPlan::Prev(bad_iv, Box::new(bad_plan));
        assert!(!dead_bad_iv.is_wf());
        assert!(!dead_bad_child.is_wf());
        assert!(!dead_bad_both.is_wf());
        assert_eq!(dead_bad_iv.eval_local(&wf_trace, 0, &[]), None);
        assert_eq!(dead_bad_child.eval_local(&wf_trace, 0, &[]), None);
        assert_eq!(dead_bad_both.eval_local(&wf_trace, 0, &[]), None);
    }
}

#[test]
fn lra_deep_ast_32768_on_2mib_stack() {
    let handle = std::thread::Builder::new()
        .name("lra_deep_32768".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const DEPTH: usize = 32_768;
            let trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();

            // 1. Direct QueryPlan
            let mut qp = QueryPlan::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: ConstAffineExpr::Const(ExactRat::zero()),
                rhs: ConstAffineExpr::Const(ExactRat::zero()),
            });
            for _ in 0..DEPTH {
                qp = QueryPlan::Neg(Box::new(qp));
            }
            let qp_cloned = qp.clone();
            assert!(qp_cloned.is_wf());
            assert_eq!(qp_cloned.eval_local(&trace, 0, &[]).map(|x| x.0), Some(true));
            drop(qp_cloned);
            drop(qp);

            // 2. Direct ExecutableQuery
            let mut eq = ExecutableQuery::Affine(QueryPlan::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: ConstAffineExpr::Const(ExactRat::zero()),
                rhs: ConstAffineExpr::Const(ExactRat::zero()),
            }));
            for _ in 0..DEPTH {
                eq = ExecutableQuery::Neg(Box::new(eq));
            }
            let eq_cloned = eq.clone();
            assert!(eq_cloned.is_wf());
            drop(eq_cloned);
            drop(eq);

            // 3. Full CoreFormula -> compile_lra -> try_eval_plan -> drop
            let mut cf = CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::constant(ExactRat::zero()),
                Poly::constant(ExactRat::zero()),
            ));
            for _ in 0..DEPTH {
                cf = CoreFormula::Neg(Box::new(cf));
            }
            let cf_cloned = cf.clone();
            let plan = compile_lra(&cf_cloned).expect("compile_lra 32768");
            let plan_cloned = plan.clone();
            assert!(plan_cloned.body().is_wf());
            assert_eq!(try_eval_plan(&plan_cloned, &trace, 0, &[]), Ok(true));
            assert_eq!(
                crv_core::classify_lra_online(&cf_cloned),
                crv_core::OnlineLraClass::PropSinceZeroIn
            );

            // Round-13 Minor #1: iterative `core::fmt::Debug` for LRA recursive ASTs on 2 MiB stack
            // + shallow derived-format equivalence checks.
            let mut deep_poly = Poly::Var(0);
            for _ in 0..DEPTH {
                deep_poly = Poly::Add(Box::new(Poly::Const(ExactRat::zero())), Box::new(deep_poly));
            }
            let s_deep_poly = format!("{deep_poly:?}");
            assert!(s_deep_poly.starts_with("Add(Const("));
            drop(deep_poly);

            let zero_rat = ExactRat::zero();
            let shallow_poly = Poly::Add(Box::new(Poly::Var(0)), Box::new(Poly::Const(zero_rat.clone())));
            assert_eq!(format!("{shallow_poly:?}"), format!("Add(Var(0), Const({zero_rat:?}))"));

            let shallow_atom = ArithAtom::new(CmpOp::Eq, Poly::Const(zero_rat.clone()), Poly::Const(zero_rat.clone()));
            let zero_iv = Interval::closed(zero_rat.clone(), zero_rat.clone());
            let shallow_cf = CoreFormula::Neg(Box::new(CoreFormula::Prev(
                zero_iv.clone(),
                Box::new(CoreFormula::Atom(shallow_atom.clone())),
            )));
            assert_eq!(
                format!("{shallow_cf:?}"),
                format!("Neg(Prev({zero_iv:?}, Atom({shallow_atom:?})))")
            );
            let s_deep_cf = format!("{cf_cloned:?}");
            assert!(s_deep_cf.starts_with("Neg(Neg("));

            let mut deep_qfl = QFLinearFormula::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: ConstAffineExpr::Const(zero_rat.clone()),
                rhs: ConstAffineExpr::Const(zero_rat.clone()),
            });
            let shallow_qfl = QFLinearFormula::Disj(Box::new(deep_qfl.clone()), Box::new(QFLinearFormula::Neg(Box::new(deep_qfl.clone()))));
            assert_eq!(
                format!("{shallow_qfl:?}"),
                format!("Disj({deep_qfl:?}, Neg({deep_qfl:?}))")
            );
            for _ in 0..DEPTH {
                deep_qfl = QFLinearFormula::Neg(Box::new(deep_qfl));
            }
            let s_deep_qfl = format!("{deep_qfl:?}");
            assert!(s_deep_qfl.starts_with("Neg(Neg("));
            drop(deep_qfl);

            let shallow_qp = QueryPlan::Prev(
                zero_iv.clone(),
                Box::new(QueryPlan::Atom(ConstAffineAtom {
                    op: CmpOp::Eq,
                    lhs: ConstAffineExpr::Const(zero_rat.clone()),
                    rhs: ConstAffineExpr::Const(zero_rat.clone()),
                })),
            );
            assert_eq!(
                format!("{shallow_qp:?}"),
                format!(
                    "Prev({zero_iv:?}, Atom({:?}))",
                    ConstAffineAtom {
                        op: CmpOp::Eq,
                        lhs: ConstAffineExpr::Const(zero_rat.clone()),
                        rhs: ConstAffineExpr::Const(zero_rat.clone()),
                    }
                )
            );
            let s_deep_plan_body = format!("{:?}", plan_cloned.body());
            assert!(s_deep_plan_body.contains("Neg("));

            let mut deep_qp = QueryPlan::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: ConstAffineExpr::Const(zero_rat.clone()),
                rhs: ConstAffineExpr::Const(zero_rat.clone()),
            });
            for _ in 0..DEPTH {
                deep_qp = QueryPlan::Neg(Box::new(deep_qp));
            }
            let s_deep_qp = format!("{deep_qp:?}");
            assert!(s_deep_qp.starts_with("Neg(Neg("));
            drop(deep_qp);

            let bool_lra_atom = LinearAtom1D {
                a: ExactRat::one(),
                b: ExactRat::zero(),
                op: CmpOp::Eq,
            };
            let shallow_bl = BoolLRA::Conj(
                Box::new(BoolLRA::Atom(bool_lra_atom.clone())),
                Box::new(BoolLRA::Neg(Box::new(BoolLRA::Guard(true)))),
            );
            assert_eq!(
                format!("{shallow_bl:?}"),
                format!("Conj(Atom({bool_lra_atom:?}), Neg(Guard(true)))")
            );
            let mut deep_bl = BoolLRA::Atom(bool_lra_atom);
            for _ in 0..DEPTH {
                deep_bl = BoolLRA::Neg(Box::new(deep_bl));
            }
            let s_deep_bl = format!("{deep_bl:?}");
            assert!(s_deep_bl.starts_with("Neg(Neg("));
            drop(deep_bl);

            drop(plan_cloned);
            drop(plan);
            drop(cf_cloned);
            drop(cf);

            let pm_shallow = crv_core::compiler::ParametricMatrix::Neg(Box::new(
                crv_core::compiler::ParametricMatrix::Atom(
                    crv_core::compiler::ParametricAtom {
                        slope: None,
                        bound: Poly::Const(zero_rat.clone()),
                        op: CmpOp::Eq,
                    },
                ),
            ));
            let s_pm = format!("{pm_shallow:?}");
            assert!(s_pm.starts_with("Neg(Atom(ParametricAtom"));
            let mut deep_eq = ExecutableQuery::Affine(QueryPlan::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: ConstAffineExpr::Const(zero_rat.clone()),
                rhs: ConstAffineExpr::Const(zero_rat),
            }));
            for _ in 0..DEPTH {
                deep_eq = ExecutableQuery::Neg(Box::new(deep_eq));
            }
            let s_deep_eq = format!("{deep_eq:?}");
            assert!(s_deep_eq.starts_with("Neg(Neg("));
            drop(deep_eq);
            // ... keep thread cleanup below:

            // 4. Parametric non-affine fallback inside deep Neg^32768
            let mut cf_param = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0).mul(Poly::var(1)),
                Poly::constant(ExactRat::zero()),
            ))));
            for _ in 0..DEPTH {
                cf_param = CoreFormula::Neg(Box::new(cf_param));
            }
            let param_plan = compile_lra(&cf_param).expect("compile_lra parametric 32768");
            assert_eq!(
                try_eval_plan(&param_plan, &trace, 0, &[ExactRat::one()]),
                Ok(true)
            );
            assert_eq!(
                crv_core::classify_lra_online(&cf_param),
                crv_core::OnlineLraClass::GeneralFallback
            );
            drop(param_plan);
            drop(cf_param);

            // 5. Blocking #1: 32768-deep ConstAffineExpr (Add / Sub / Smul) through
            // LraEventWitnessTemplate::extract and extract_shared_since_template on 2 MiB stack.
            let mut deep_expr_poly = Poly::var(1);
            for step in 0..DEPTH {
                match step % 3 {
                    0 => {
                        deep_expr_poly = Poly::Add(Box::new(Poly::var(1)), Box::new(deep_expr_poly));
                    }
                    1 => {
                        deep_expr_poly = Poly::Sub(Box::new(deep_expr_poly), Box::new(Poly::var(1)));
                    }
                    _ => {
                        deep_expr_poly = Poly::Mul(
                            Box::new(Poly::constant(ExactRat::from_i64(-1))),
                            Box::new(deep_expr_poly),
                        );
                    }
                }
            }
            let rhs_deep = CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ge,
                deep_expr_poly,
                Poly::var(0),
            ));
            let lhs_true = CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::constant(ExactRat::zero()),
                Poly::constant(ExactRat::zero()),
            ));
            let ex_since_deep = CoreFormula::ExR(Box::new(CoreFormula::Since(
                Interval::closed(ExactRat::zero(), ExactRat::zero()),
                Box::new(lhs_true),
                Box::new(rhs_deep.clone()),
            )));
            let tpl = crv_core::LraEventWitnessTemplate::extract(&rhs_deep)
                .expect("LraEventWitnessTemplate::extract depth 32768");
            assert_eq!(tpl.branches().len(), 1);
            let shared = crv_core::extract_shared_since_template(&ex_since_deep)
                .expect("extract_shared_since_template depth 32768");
            assert_eq!(shared.rhs().branches().len(), 1);
            drop(shared);
            drop(tpl);
            drop(ex_since_deep);
            drop(rhs_deep);
        })
        .expect("spawn lra_deep_32768 thread");
    handle.join().expect("lra_deep_32768 thread panicked");
}

#[test]
fn lra_strict_env_bounds_reject_short_env_without_zero_ext() {
    use crv_core::compiler::{ParametricAtom, ParametricMatrix};
    use crv_core::{
        ExAdomIntervalClause, LraHellyMonitorSpec, TemplateVar, TupleAtomConstraint,
        extract_shared_since_template,
    };

    let zero = ExactRat::zero();
    let one = ExactRat::one();
    let mut snap = Snapshot::new();
    snap.insert("R", vec![vec![zero.clone()]]);
    let trace = IndexedTrace::try_new(vec![zero.clone()], vec![snap.clone()], 0).unwrap();

    // 1. Direct Poly & ArithAtom (including 0 * Var(1))
    let p_var1 = Poly::Var(1);
    let p_zero_mul_v1 = Poly::Mul(Box::new(Poly::Const(zero.clone())), Box::new(Poly::Var(1)));
    assert_eq!(p_var1.try_eval_rat(&[]), None);
    assert_eq!(p_var1.eval_rat(&[]), None);
    assert_eq!(p_var1.try_eval_rat(std::slice::from_ref(&zero)), None);
    assert_eq!(p_var1.try_eval_rat(&[zero.clone(), one.clone()]), Some(one.clone()));
    assert_eq!(p_zero_mul_v1.try_eval_rat(&[]), None);
    assert_eq!(p_zero_mul_v1.try_eval_rat(std::slice::from_ref(&zero)), None);
    assert_eq!(p_zero_mul_v1.eval_rat(&[zero.clone(), one.clone()]), Some(zero.clone()));

    let atom_zero_v1 = ArithAtom::new(CmpOp::Eq, p_zero_mul_v1, Poly::Const(zero.clone()));
    assert_eq!(atom_zero_v1.try_eval_rat(&[]), None);
    assert_eq!(atom_zero_v1.eval_rat(&[zero.clone(), zero.clone()]), Some(true));

    // 2. ConstAffineExpr, ConstAffineAtom, QFLinearFormula (including linearize Var(1) & dead branches)
    let cae_v1 = ConstAffineExpr::Var(1);
    let cae_zero_v1 = ConstAffineExpr::Smul(zero.clone(), Box::new(ConstAffineExpr::Var(1)));
    assert_eq!(cae_v1.try_eval_rat(&[]), None);
    assert_eq!(cae_v1.eval_rat(std::slice::from_ref(&zero)), None);
    assert_eq!(cae_zero_v1.try_eval_rat(&[]), None);

    let ca_v1 = ConstAffineAtom {
        op: CmpOp::Eq,
        lhs: cae_v1,
        rhs: ConstAffineExpr::Const(zero.clone()),
    };
    let ca_zero_v1 = ConstAffineAtom {
        op: CmpOp::Eq,
        lhs: cae_zero_v1,
        rhs: ConstAffineExpr::Const(zero.clone()),
    };
    assert_eq!(ca_v1.try_eval_rat(std::slice::from_ref(&zero)), None);
    assert_eq!(ca_v1.try_linearize(&[]), None);
    assert_eq!(ca_v1.linearize(&[]), None);
    assert_eq!(ca_v1.linearize(std::slice::from_ref(&zero)), Some(LinearAtom1D { a: zero.clone(), b: zero.clone(), op: CmpOp::Eq }));
    assert_eq!(ca_zero_v1.try_linearize(&[]), None);

    let qf_disj_dead = QFLinearFormula::Disj(
        Box::new(QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Const(zero.clone()),
            rhs: ConstAffineExpr::Const(zero.clone()),
        })),
        Box::new(QFLinearFormula::Atom(ca_v1.clone())),
    );
    assert_eq!(qf_disj_dead.try_eval_rat(&[]), None);
    assert_eq!(qf_disj_dead.eval_rat(std::slice::from_ref(&zero)), None);
    assert_eq!(qf_disj_dead.try_linearize(&[]), None);
    assert_eq!(qf_disj_dead.linearize(&[]), None);
    assert!(qf_disj_dead.eval_rat(&[zero.clone(), zero.clone()]).is_some());

    // 3. ParametricAtom & ParametricMatrix
    let pa = ParametricAtom {
        slope: Some(Poly::Const(one.clone())),
        bound: Poly::Var(0),
        op: CmpOp::Eq,
    };
    let pm = ParametricMatrix::Conj(
        Box::new(ParametricMatrix::Atom(ParametricAtom {
            slope: None,
            bound: Poly::Const(zero.clone()),
            op: CmpOp::Ne,
        })),
        Box::new(ParametricMatrix::Atom(pa.clone())),
    );
    assert_eq!(pa.try_instantiate(&[]), None);
    assert_eq!(pa.instantiate(&[]), None);
    assert_eq!(pm.try_instantiate(&[]), None);
    assert_eq!(pm.instantiate(&[]), None);
    assert!(pm.instantiate(std::slice::from_ref(&zero)).is_some());

    // 4. CoreFormula -> compile_lra -> try_eval_plan & QueryPlan::eval_local under dead/tautology/Prev branches
    let cf_true = CoreFormula::Atom(ArithAtom::new(CmpOp::Eq, Poly::Const(zero.clone()), Poly::Const(zero.clone())));
    let cf_v1 = CoreFormula::Atom(ArithAtom::new(CmpOp::Eq, Poly::Var(1), Poly::Const(zero.clone())));
    let cf_disj_taut = CoreFormula::Disj(Box::new(cf_true.clone()), Box::new(cf_v1.clone()));
    let plan_taut = compile_lra(&cf_disj_taut).unwrap();
    assert_eq!(try_eval_plan(&plan_taut, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_plan(&plan_taut, &trace, 0, std::slice::from_ref(&zero)), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_plan(&plan_taut, &trace, 0, &[zero.clone(), one.clone()]), Ok(true));

    let zero_iv = Interval::closed(zero.clone(), zero.clone());
    let cf_prev_dead = CoreFormula::Prev(zero_iv.clone(), Box::new(cf_v1));
    let plan_prev_dead = compile_lra(&cf_prev_dead).unwrap();
    assert_eq!(try_eval_plan(&plan_prev_dead, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(
        QueryPlan::Prev(
            zero_iv.clone(),
            Box::new(QueryPlan::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: ConstAffineExpr::Var(1),
                rhs: ConstAffineExpr::Const(zero.clone()),
            })),
        )
        .eval_local(&trace, 0, &[]),
        None
    );
    assert_eq!(try_eval_plan(&plan_prev_dead, &trace, 0, &[zero.clone(), zero.clone()]), Ok(false));

    let cf_tp1 = CoreFormula::Tp(1);
    let plan_tp1 = compile_lra(&cf_tp1).unwrap();
    assert_eq!(try_eval_plan(&plan_tp1, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_plan(&plan_tp1, &trace, 0, &[zero.clone(), zero.clone()]), Ok(true));

    // 5. online_classifier: LraHellyMonitorSpec & SharedSinceTemplate reject short env
    let helly_cf = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            zero_iv.clone(),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::Var(0),
                Poly::Const(zero.clone()),
            ))),
        )))),
        Box::new(CoreFormula::Atom(atom_zero_v1.clone())),
    )));
    let helly_spec = LraHellyMonitorSpec::extract(&helly_cf).expect("extract helly");
    assert_eq!(helly_spec.eval_event(&snap, &[]), None);
    assert!(helly_spec.eval_event(&snap, &[zero.clone()]).is_some());

    let shared_cf = CoreFormula::ExR(Box::new(CoreFormula::Since(
        zero_iv,
        Box::new(CoreFormula::Conj(
            Box::new(cf_true),
            Box::new(CoreFormula::Atom(atom_zero_v1)),
        )),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "R".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ge,
                Poly::Var(1),
                Poly::Var(0),
            ))),
        )))),
    )));
    let shared_tpl = extract_shared_since_template(&shared_cf).expect("extract shared template");
    assert_eq!(shared_tpl.eval_convex_at_event(&snap, 0, &[]), None);
    assert!(shared_tpl.eval_convex_at_event(&snap, 0, &[zero]).is_some());

    // Direct ExAdomIntervalClause with OuterEnv(1) under unused slot
    let clause = ExAdomIntervalClause::try_new(
        1,
        vec![TupleAtomConstraint::Guard {
            op: CmpOp::Eq,
            expr: crv_core::SlotAffineExpr {
                constant: ExactRat::zero(),
                coeffs: vec![(TemplateVar::OuterEnv(1), ExactRat::zero())],
            },
        }],
    )
    .unwrap();
    assert_eq!(clause.min_outer_env_len(), 2);

    // 6. Round-14 Minor m5 & m6 regressions (LRA):
    // (0*x_0 = 0) \/ (0 = 0) and (0*x_0 < 0) /\ (0 < 0) preserve min_env_len == 1 through compile_lra.
    let zero_r = ExactRat::zero();
    let one_r = ExactRat::one();
    let atom_zero_x0_eq = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Mul(Box::new(Poly::Const(zero_r.clone())), Box::new(Poly::Var(0))),
        Poly::Const(zero_r.clone()),
    ));
    let atom_zero_eq = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Const(zero_r.clone()),
        Poly::Const(zero_r.clone()),
    ));
    let atom_zero_x0_lt = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Lt,
        Poly::Mul(Box::new(Poly::Const(zero_r.clone())), Box::new(Poly::Var(0))),
        Poly::Const(zero_r.clone()),
    ));
    let atom_zero_lt = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Lt,
        Poly::Const(zero_r.clone()),
        Poly::Const(zero_r.clone()),
    ));
    let disj_m5 = CoreFormula::Disj(Box::new(atom_zero_x0_eq), Box::new(atom_zero_eq));
    let conj_m5 = CoreFormula::Conj(Box::new(atom_zero_x0_lt), Box::new(atom_zero_lt));
    let plan_disj_m5 = compile_lra(&disj_m5).unwrap();
    let plan_conj_m5 = compile_lra(&conj_m5).unwrap();
    assert_eq!(plan_disj_m5.body().min_env_len(), 1);
    assert_eq!(plan_conj_m5.body().min_env_len(), 1);
    assert_eq!(try_eval_plan(&plan_disj_m5, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_plan(&plan_conj_m5, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_plan(&plan_disj_m5, &trace, 0, std::slice::from_ref(&one_r)), Ok(true));
    assert_eq!(try_eval_plan(&plan_conj_m5, &trace, 0, std::slice::from_ref(&one_r)), Ok(false));

    // m6: u128 depth arithmetic avoids usize::MAX saturation loss (`Var(usize::MAX)` at depth `usize::MAX` returns 1).
    let cf_var_max = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Var(usize::MAX),
        Poly::Const(zero_r.clone()),
    ));
    let cf_tp_max = CoreFormula::Tp(usize::MAX);
    assert_eq!(cf_var_max.min_env_len_at(usize::MAX), 1);
    assert_eq!(cf_tp_max.min_env_len_at(usize::MAX), 1);
    let cf_ex_var_max = CoreFormula::ExR(Box::new(cf_var_max));
    assert_eq!(cf_ex_var_max.min_env_len_at(usize::MAX - 1), 1);
    assert_eq!(cf_ex_var_max.min_env_len(), usize::MAX);
    let cf_ex_zero_var_max = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Mul(Box::new(Poly::Const(zero_r.clone())), Box::new(Poly::Var(usize::MAX))),
        Poly::Const(zero_r),
    ))));
    let plan_ex_zero_max = compile_lra(&cf_ex_zero_var_max).unwrap();
    assert_eq!(plan_ex_zero_max.body().min_env_len(), cf_ex_zero_var_max.min_env_len());
    assert_eq!(plan_ex_zero_max.body().min_env_len(), usize::MAX);
}

#[test]
fn lra_batch_trace_eval_equiv_rejections_and_8000_steps() {
    use crv_core::try_eval_plan_trace;

    // 1. Binary-search IndexedTrace::slice_trace boundary checks including duplicate timestamps.
    let ts_dup = vec![
        ExactRat::from_i64(0),
        ExactRat::from_i64(5),
        ExactRat::from_i64(5),
        ExactRat::from_i64(5),
        ExactRat::from_i64(9),
        ExactRat::from_i64(12),
    ];
    let mut snaps_dup = Vec::new();
    for k in 0..ts_dup.len() {
        let mut s = Snapshot::new();
        if k % 2 == 0 {
            s.insert("P", vec![vec![ExactRat::from_i64(k as i64)]]);
        }
        if k >= 2 {
            s.insert("Q", vec![vec![ExactRat::from_i64((k + 10) as i64)]]);
        }
        snaps_dup.push(s);
    }
    let trace_dup = IndexedTrace::try_new(ts_dup, snaps_dup, 42).unwrap();
    let (w0, l0) = trace_dup.slice_trace(2, &ExactRat::zero(), &ExactRat::zero());
    assert_eq!(w0.ts().len(), 3);
    assert_eq!(w0.base_idx(), 43);
    assert_eq!(l0, 1);

    // 2. Full-trace batch equivalence against per-anchor try_eval_plan on two-sided + ExR + ExAdom policy.
    let p_two_sided = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Ge,
            Poly::Var(0),
            Poly::Var(1),
        ))),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Since(
                Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(5)),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Le,
                    Poly::Var(0),
                    Poly::constant(ExactRat::from_i64(10)),
                ))),
                Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                    Box::new(CoreFormula::Rel {
                        rel: "P".to_string(),
                        args: vec![0],
                    }),
                    Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Le,
                        Poly::Var(0),
                        Poly::Var(1),
                    ))),
                )))),
            )),
            Box::new(CoreFormula::Until(
                Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(4)),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Le,
                    Poly::Var(0),
                    Poly::constant(ExactRat::from_i64(20)),
                ))),
                Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                    Box::new(CoreFormula::Rel {
                        rel: "Q".to_string(),
                        args: vec![0],
                    }),
                    Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Ge,
                        Poly::Var(0),
                        Poly::Var(2),
                    ))),
                )))),
            )),
        )),
    )));
    let plan_dup = compile_lra(&p_two_sided).unwrap();
    let env_dup = vec![ExactRat::from_i64(12)];
    let batch_dup = try_eval_plan_trace(&plan_dup, &trace_dup, &env_dup).unwrap();
    assert_eq!(batch_dup.len(), trace_dup.ts().len());
    for anchor in 0..trace_dup.ts().len() {
        assert_eq!(
            Ok(batch_dup[anchor]),
            try_eval_plan(&plan_dup, &trace_dup, anchor, &env_dup),
            "mismatch at anchor {anchor}"
        );
    }

    // Also verify short env & malformed env rejection on try_eval_plan_trace.
    assert_eq!(
        try_eval_plan_trace(&plan_dup, &trace_dup, &[]),
        Err(NraEvalError::MalformedEnv)
    );
    assert_eq!(
        try_eval_plan_trace(&plan_dup, &trace_dup, &[ExactRat::Small { num: 1, den: 0 }]),
        Err(NraEvalError::MalformedEnv)
    );

    // 3. 8,000-step trace batch evaluation (two-sided bounded temporal policy).
    const N: usize = 8_000;
    let mut ts_big = Vec::with_capacity(N);
    let mut snaps_big = Vec::with_capacity(N);
    for k in 0..N {
        ts_big.push(ExactRat::from_i64(k as i64));
        let mut s = Snapshot::new();
        if k % 3 == 0 {
            s.insert("P", vec![vec![ExactRat::from_i64(1)]]);
        }
        if k % 5 == 0 {
            s.insert("Q", vec![vec![ExactRat::from_i64(2)]]);
        }
        snaps_big.push(s);
    }
    let trace_big = IndexedTrace::try_new(ts_big, snaps_big, 0).unwrap();
    let policy_big = CoreFormula::Conj(
        Box::new(CoreFormula::Once(
            Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(4)),
            Box::new(CoreFormula::Rel {
                rel: "P".to_string(),
                args: vec![0],
            }),
        )),
        Box::new(CoreFormula::Eventually(
            Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(4)),
            Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Eq,
                    Poly::Var(0),
                    Poly::constant(ExactRat::from_i64(2)),
                ))),
                Box::new(CoreFormula::Rel {
                    rel: "Q".to_string(),
                    args: vec![0],
                }),
            )))),
        )),
    );
    let plan_big = compile_lra(&policy_big).unwrap();
    let env_big = vec![ExactRat::from_i64(1)];
    let batch_big = try_eval_plan_trace(&plan_big, &trace_big, &env_big).unwrap();
    assert_eq!(batch_big.len(), N);
    for &probe in &[0usize, 1, 2, 100, 3999, 7998, 7999] {
        assert_eq!(
            Ok(batch_big[probe]),
            try_eval_plan(&plan_big, &trace_big, probe, &env_big),
            "8000-step probe mismatch at {probe}"
        );
    }
}
