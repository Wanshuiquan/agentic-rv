use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::compiler::{
    ConstAffineAtom, ConstAffineExpr, QFLinearFormula, compile_lra, eval_plan,
};
use crv_core::formula::{ArithAtom, CoreFormula, Poly};
use crv_core::interval::{Interval, RightBound};
use crv_core::num::ExactRat;
use crv_core::rqc::{
    BoolLRA, CmpOp, LinearAtom1D, LowerBound, RqcTierUsed, UpperBound, build_sample_points,
    helly_decide, helly_decide_bounds, sign_split_bound, tiered_decide_1,
};
use crv_core::trace::{IndexedTrace, Snapshot};
use crv_core::CompileError;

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
    assert!(!elim1.eval_rat(&[ExactRat::from_i64(1)]));
    assert!(elim1.eval_rat(&[ExactRat::from_i64(2)]));
    assert!(qf.symbolic_elim_many(2).eval_rat(&[]));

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
