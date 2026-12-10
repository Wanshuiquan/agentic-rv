use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::compiler::eval_plan;
use crv_core::formula::{ArithAtom, CoreFormula, Poly, VarRenameError};
use crv_core::int_num::{ExactInt, gcd_usize, lcm_checked_usize};
use crv_core::interval::{Interval, RightBound};
use crv_core::lia_compiler::{
    ConstIntAffineExpr, ConstIntAtom, IntArithAtom, IntFormula, IntIndexedTrace, IntPoly,
    IntSnapshot, LiaCompileError, LiaEvalError, LiaExecutableQuery, ParametricLiaAtom,
    ParametricLiaMatrix, QFIntFormula, compile_lia, eval_lia_plan, try_eval_lia_plan,
};
use crv_core::lia_rqc::{
    BoolLIA, CongrIntAtom1D, LiaRqcTierUsed, LiaSplitBound, LinearIntAtom1D, MAX_LIA_ENUM_PERIOD,
    build_lia_sample_points, ceil_div_pos, floor_div_pos, lia_helly_decide,
    lia_helly_decide_with_probe, lia_sign_split_bound, tiered_lia_decide_1,
    try_build_lia_sample_points,
};
use crv_core::num::ExactRat;
use crv_core::rqc::CmpOp;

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

    fn gen_int(&mut self, lo: i64, hi: i64) -> ExactInt {
        ExactInt::from_i64(self.gen_range(lo, hi))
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

fn bool_lia_smt(p: &BoolLIA, var: &str) -> String {
    match p {
        BoolLIA::Guard(b) => if *b { "true" } else { "false" }.to_string(),
        BoolLIA::Cmp(a) => {
            let lhs = format!("(* {} {var})", a.a.to_smtlib_int());
            let rhs = a.b.to_smtlib_int();
            cmp_op_smt(a.op, &lhs, &rhs)
        }
        BoolLIA::Congr(c) => {
            let expr = format!(
                "(+ (* {} {var}) {})",
                c.a.to_smtlib_int(),
                c.b.to_smtlib_int()
            );
            format!(
                "(= (mod {expr} {}) (mod {} {}))",
                c.modulus,
                c.rem.to_smtlib_int(),
                c.modulus
            )
        }
        BoolLIA::Neg(inner) => format!("(not {})", bool_lia_smt(inner, var)),
        BoolLIA::Conj(a, b) => format!("(and {} {})", bool_lia_smt(a, var), bool_lia_smt(b, var)),
        BoolLIA::Disj(a, b) => format!("(or {} {})", bool_lia_smt(a, var), bool_lia_smt(b, var)),
    }
}

fn qf_lia_smt(f: &QFIntFormula, free_names: &[&str]) -> String {
    fn expr_smt(e: &ConstIntAffineExpr, names: &[&str]) -> String {
        match e {
            ConstIntAffineExpr::Const(c) => c.to_smtlib_int(),
            ConstIntAffineExpr::Var(v) => names[*v].to_string(),
            ConstIntAffineExpr::Add(a, b) => {
                format!("(+ {} {})", expr_smt(a, names), expr_smt(b, names))
            }
            ConstIntAffineExpr::Sub(a, b) => {
                format!("(- {} {})", expr_smt(a, names), expr_smt(b, names))
            }
            ConstIntAffineExpr::Smul(c, a) => {
                format!("(* {} {})", c.to_smtlib_int(), expr_smt(a, names))
            }
        }
    }
    match f {
        QFIntFormula::Atom(ConstIntAtom::Cmp { op, lhs, rhs }) => {
            cmp_op_smt(*op, &expr_smt(lhs, free_names), &expr_smt(rhs, free_names))
        }
        QFIntFormula::Atom(ConstIntAtom::Congr { expr, modulus, rem }) => {
            format!(
                "(= (mod {} {modulus}) (mod {} {modulus}))",
                expr_smt(expr, free_names),
                rem.to_smtlib_int()
            )
        }
        QFIntFormula::Neg(inner) => format!("(not {})", qf_lia_smt(inner, free_names)),
        QFIntFormula::Conj(a, b) => format!(
            "(and {} {})",
            qf_lia_smt(a, free_names),
            qf_lia_smt(b, free_names)
        ),
        QFIntFormula::Disj(a, b) => format!(
            "(or {} {})",
            qf_lia_smt(a, free_names),
            qf_lia_smt(b, free_names)
        ),
    }
}

/// Runs a batch of SMT-LIB2 `(set-logic LIA)` `(check-sat)` queries in one `/usr/bin/z3 -in` invocation.
fn run_z3_lia_batch(assertions: &[String]) -> Vec<Option<bool>> {
    let mut script = String::from("(set-logic LIA)\n");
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
fn z3_exact_int_overflow_and_euclid_div_rem() {
    let min_val = ExactInt::from_i128(i128::MIN);
    let neg_min = min_val.neg();
    assert!(matches!(neg_min, ExactInt::Big(_)));
    assert!(neg_min.sub(&ExactInt::from_i128(i128::MAX)).eq_int(&ExactInt::one()));

    let max_val = ExactInt::from_i128(i128::MAX);
    let sum = max_val.add(&ExactInt::from_i64(42));
    let prod = ExactInt::from_i128(i128::MAX / 2 + 19).mul(&ExactInt::from_i64(7));
    assert!(matches!(sum, ExactInt::Big(_)));
    assert!(matches!(prod, ExactInt::Big(_)));

    // Euclidean positive-divisor division on negative dividends
    let d3 = ExactInt::from_i64(3);
    let neg7 = ExactInt::from_i64(-7);
    let (q, r) = neg7.div_rem_euclid_pos(&d3);
    assert_eq!(q, ExactInt::from_i64(-3));
    assert_eq!(r, ExactInt::from_i64(2));
    assert_eq!(floor_div_pos(&neg7, &d3), ExactInt::from_i64(-3));
    assert_eq!(ceil_div_pos(&neg7, &d3), ExactInt::from_i64(-2));

    let neg6 = ExactInt::from_i64(-6);
    assert_eq!(floor_div_pos(&neg6, &d3), ExactInt::from_i64(-2));
    assert_eq!(ceil_div_pos(&neg6, &d3), ExactInt::from_i64(-2));

    // Huge promoted Euclidean division check against Z3 LIA
    let (q_big, r_big) = prod.div_rem_euclid_pos(&ExactInt::from_i64(13));
    assert!(ExactInt::zero().le_int(&r_big) && r_big.lt_int(&ExactInt::from_i64(13)));
    assert!(q_big.mul(&ExactInt::from_i64(13)).add(&r_big).eq_int(&prod));

    assert_eq!(gcd_usize(12, 18), 6);
    assert_eq!(lcm_checked_usize(4, 6), Some(12));

    let z3_checks = vec![
        format!("(= {} (+ {} 1))", neg_min.to_smtlib_int(), max_val.to_smtlib_int()),
        format!("(= (div (- 7) 3) {})", floor_div_pos(&neg7, &d3).to_smtlib_int()),
        format!("(= (- (div 7 3)) {})", ceil_div_pos(&neg7, &d3).to_smtlib_int()),
        format!(
            "(and (= (+ (* 13 {}) {}) {}) (<= 0 {}) (< {} 13))",
            q_big.to_smtlib_int(),
            r_big.to_smtlib_int(),
            prod.to_smtlib_int(),
            r_big.to_smtlib_int(),
            r_big.to_smtlib_int()
        ),
    ];
    assert_eq!(run_z3_lia_batch(&z3_checks), vec![Some(true); 4]);
}

#[test]
fn z3_lia_tier1_tier2_helly_130_cases() {
    let mut queries = Vec::new();
    let mut expected = Vec::new();

    // 1. Divisibility parity: 2z = 5 is UNSAT, 2z != 5 is SAT, -3z = 6 is SAT
    let p_2z_eq_5 = BoolLIA::Cmp(LinearIntAtom1D {
        a: ExactInt::from_i64(2),
        b: ExactInt::from_i64(5),
        op: CmpOp::Eq,
    });
    assert!(matches!(
        lia_sign_split_bound(&ExactInt::from_i64(2), &ExactInt::from_i64(5), CmpOp::Eq),
        LiaSplitBound::Guard(false)
    ));
    let (sat_eq5, tier_eq5) = tiered_lia_decide_1(&p_2z_eq_5).unwrap();
    assert!(!sat_eq5);
    assert_eq!(tier_eq5, LiaRqcTierUsed::Helly { probed_excl: false });
    queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&p_2z_eq_5, "z")));
    expected.push(sat_eq5);

    let p_2z_ne_5 = BoolLIA::Cmp(LinearIntAtom1D {
        a: ExactInt::from_i64(2),
        b: ExactInt::from_i64(5),
        op: CmpOp::Ne,
    });
    let (sat_ne5, tier_ne5) = tiered_lia_decide_1(&p_2z_ne_5).unwrap();
    assert!(sat_ne5);
    assert_eq!(tier_ne5, LiaRqcTierUsed::Helly { probed_excl: false });
    queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&p_2z_ne_5, "z")));
    expected.push(sat_ne5);

    // 2. Wide-interval exclusion skip: [0, 100] \ {1, 2, 3} skips excluded in O(1)
    let excl = vec![
        ExactInt::from_i64(1),
        ExactInt::from_i64(2),
        ExactInt::from_i64(3),
    ];
    let (wide_sat, wide_probed) = lia_helly_decide_with_probe(
        true,
        &[ExactInt::from_i64(0)],
        &[ExactInt::from_i64(100)],
        &excl,
    );
    assert!(wide_sat);
    assert!(!wide_probed);

    // 3. Narrow pigeonhole boundary: [10, 12] \ {10, 11, 12} -> false (probed = true)
    let (narrow_unsat, narrow_probed1) = lia_helly_decide_with_probe(
        true,
        &[ExactInt::from_i64(10)],
        &[ExactInt::from_i64(12)],
        &[
            ExactInt::from_i64(10),
            ExactInt::from_i64(11),
            ExactInt::from_i64(12),
        ],
    );
    assert!(!narrow_unsat && narrow_probed1);

    let (narrow_sat_skip, narrow_probed_skip) = lia_helly_decide_with_probe(
        true,
        &[ExactInt::from_i64(10)],
        &[ExactInt::from_i64(12)],
        &[ExactInt::from_i64(10), ExactInt::from_i64(12)],
    );
    assert!(narrow_sat_skip && !narrow_probed_skip);

    let (narrow_sat, narrow_probed2) = lia_helly_decide_with_probe(
        true,
        &[ExactInt::from_i64(10)],
        &[ExactInt::from_i64(12)],
        &[ExactInt::from_i64(10), ExactInt::from_i64(10), ExactInt::from_i64(12)],
    );
    assert!(narrow_sat && narrow_probed2);

    // 4. Half-infinite & unbounded skip excluded
    let (half_sat, half_probed) =
        lia_helly_decide_with_probe(true, &[ExactInt::from_i64(5)], &[], &excl);
    assert!(half_sat && !half_probed);
    let (open_sat, open_probed) = lia_helly_decide_with_probe(true, &[], &[], &excl);
    assert!(open_sat && !open_probed);
    assert!(lia_helly_decide(true, &[ExactInt::from_i64(5)], &[ExactInt::from_i64(7)], &excl));

    // 5. Large inequality coefficients stay in Tier 2 Helly with zero congruences
    let big_coeff_conj = BoolLIA::Conj(
        Box::new(BoolLIA::Cmp(LinearIntAtom1D {
            a: ExactInt::from_i64(1000),
            b: ExactInt::from_i64(37),
            op: CmpOp::Le,
        })),
        Box::new(BoolLIA::Cmp(LinearIntAtom1D {
            a: ExactInt::from_i64(999),
            b: ExactInt::from_i64(-15),
            op: CmpOp::Ge,
        })),
    );
    assert_eq!(big_coeff_conj.period_of(), Some(1));
    assert!(build_lia_sample_points(&big_coeff_conj.cuts_of(), 1).len() <= 2 * big_coeff_conj.cuts_of().len() + 1);
    let (big_sat, big_tier) = tiered_lia_decide_1(&big_coeff_conj).unwrap();
    assert_eq!(big_tier, LiaRqcTierUsed::Helly { probed_excl: false });
    queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&big_coeff_conj, "z")));
    expected.push(big_sat);

    // 6. 127 deterministic randomized conjunctions verified against Z3 LIA
    let mut rng = Lcg(0x517cc1b727220a95);
    let ops = [
        CmpOp::Eq,
        CmpOp::Ne,
        CmpOp::Lt,
        CmpOp::Le,
        CmpOp::Gt,
        CmpOp::Ge,
    ];
    for _ in 0..127 {
        let count = rng.gen_range(1, 5) as usize;
        let mut conj: Option<BoolLIA> = None;
        for _ in 0..count {
            let a = rng.gen_int(-7, 7);
            let b = rng.gen_int(-15, 15);
            let op = ops[(rng.next_u32() as usize) % ops.len()];
            let atom = BoolLIA::Cmp(LinearIntAtom1D { a, b, op });
            conj = Some(match conj {
                None => atom,
                Some(prev) => BoolLIA::Conj(Box::new(prev), Box::new(atom)),
            });
        }
        let formula = conj.unwrap();
        let (res, tier) = tiered_lia_decide_1(&formula).unwrap();
        assert!(matches!(tier, LiaRqcTierUsed::Helly { .. }));
        queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&formula, "z")));
        expected.push(res);
    }

    let z3_res = run_z3_lia_batch(&queries);
    let mut matched = 0usize;
    for (i, (rust_v, z3_v)) in expected.iter().zip(z3_res.iter()).enumerate() {
        match check_outcome(*rust_v, *z3_v) {
            OracleOutcome::Matched => matched += 1,
            OracleOutcome::Inconclusive => panic!("Z3 returned unknown at Helly case {i}"),
            OracleOutcome::Mismatch => {
                panic!("Mismatch at Helly case {i}: rust={rust_v}, z3={z3_v:?}, smt={}", queries[i])
            }
        }
    }
    assert_eq!(matched, 130);
}

#[test]
fn z3_lia_tier3_libkin_cut_period_130_cases() {
    let mut queries = Vec::new();
    let mut expected = Vec::new();

    // 1. Critical max vs lcm counterexample: ∃ z > 0. z ≡ 1 (mod 2) ∧ z ≡ 2 (mod 3)
    // Witness z = 5 > max(2, 3), inside [1, 1 + lcm(2, 3) = 7].
    let max_vs_lcm = BoolLIA::Conj(
        Box::new(BoolLIA::Cmp(LinearIntAtom1D {
            a: ExactInt::one(),
            b: ExactInt::zero(),
            op: CmpOp::Gt,
        })),
        Box::new(BoolLIA::Conj(
            Box::new(BoolLIA::Congr(
                CongrIntAtom1D::new(ExactInt::one(), ExactInt::zero(), 2, ExactInt::from_i64(1))
                    .unwrap(),
            )),
            Box::new(BoolLIA::Congr(
                CongrIntAtom1D::new(ExactInt::one(), ExactInt::zero(), 3, ExactInt::from_i64(2))
                    .unwrap(),
            )),
        )),
    );
    let (mvl_sat, mvl_tier) = tiered_lia_decide_1(&max_vs_lcm).unwrap();
    assert!(mvl_sat);
    assert_eq!(
        mvl_tier,
        LiaRqcTierUsed::CutSample {
            sample_count: 13, // [1 - 6 .. 0] (6) + [1 .. 7] (7) = 13
            period: 6,
        }
    );
    queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&max_vs_lcm, "z")));
    expected.push(mvl_sat);

    // 2. Empty-cut pure CRT UNSAT: z ≡ 2 (mod 4) ∧ z ≡ 5 (mod 6)
    let crt_unsat = BoolLIA::Conj(
        Box::new(BoolLIA::Congr(
            CongrIntAtom1D::new(ExactInt::one(), ExactInt::zero(), 4, ExactInt::from_i64(2))
                .unwrap(),
        )),
        Box::new(BoolLIA::Congr(
            CongrIntAtom1D::new(ExactInt::one(), ExactInt::zero(), 6, ExactInt::from_i64(5))
                .unwrap(),
        )),
    );
    assert!(crt_unsat.cuts_of().is_empty());
    let (cu_sat, cu_tier) = tiered_lia_decide_1(&crt_unsat).unwrap();
    assert!(!cu_sat);
    assert_eq!(
        cu_tier,
        LiaRqcTierUsed::CutSample {
            sample_count: 12,
            period: 12,
        }
    );
    queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&crt_unsat, "z")));
    expected.push(cu_sat);

    // 3. Empty-cut pure CRT SAT: z ≡ 1 (mod 4) ∧ z ≡ 5 (mod 6) (witness z = 5)
    let crt_sat = BoolLIA::Conj(
        Box::new(BoolLIA::Congr(
            CongrIntAtom1D::new(ExactInt::one(), ExactInt::zero(), 4, ExactInt::from_i64(1))
                .unwrap(),
        )),
        Box::new(BoolLIA::Congr(
            CongrIntAtom1D::new(ExactInt::one(), ExactInt::zero(), 6, ExactInt::from_i64(5))
                .unwrap(),
        )),
    );
    let (cs_sat, _) = tiered_lia_decide_1(&crt_sat).unwrap();
    assert!(cs_sat);
    queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&crt_sat, "z")));
    expected.push(cs_sat);

    // 4. Reduced period optimization: (2 * z) ≡ 0 (mod 6) has reduced period 3, not 6
    let congr_2_6 = CongrIntAtom1D::new(
        ExactInt::from_i64(2),
        ExactInt::zero(),
        6,
        ExactInt::zero(),
    )
    .unwrap();
    assert_eq!(congr_2_6.reduced_period(), 3);
    let red_formula = BoolLIA::Conj(
        Box::new(BoolLIA::Cmp(LinearIntAtom1D {
            a: ExactInt::one(),
            b: ExactInt::from_i64(1),
            op: CmpOp::Gt,
        })),
        Box::new(BoolLIA::Congr(congr_2_6)),
    );
    let (red_sat, red_tier) = tiered_lia_decide_1(&red_formula).unwrap();
    assert!(red_sat);
    assert!(matches!(
        red_tier,
        LiaRqcTierUsed::CutSample { period: 3, .. }
    ));
    queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&red_formula, "z")));
    expected.push(red_sat);

    // 5. 126 random Boolean combinations of linear inequalities + congruences vs Z3 LIA
    fn gen_bool_lia(rng: &mut Lcg, depth: usize) -> BoolLIA {
        let ops = [
            CmpOp::Eq,
            CmpOp::Ne,
            CmpOp::Lt,
            CmpOp::Le,
            CmpOp::Gt,
            CmpOp::Ge,
        ];
        if depth == 0 {
            if rng.next_u32() % 3 == 0 {
                let moduli = [2usize, 3, 4, 5, 6];
                let m = moduli[(rng.next_u32() as usize) % moduli.len()];
                BoolLIA::Congr(
                    CongrIntAtom1D::new(
                        rng.gen_int(-5, 5),
                        rng.gen_int(-6, 6),
                        m,
                        rng.gen_int(-5, 5),
                    )
                    .unwrap(),
                )
            } else {
                BoolLIA::Cmp(LinearIntAtom1D {
                    a: rng.gen_int(-9, 9),
                    b: rng.gen_int(-18, 18),
                    op: ops[(rng.next_u32() as usize) % ops.len()],
                })
            }
        } else {
            match rng.next_u32() % 5 {
                0 => BoolLIA::Neg(Box::new(gen_bool_lia(rng, depth - 1))),
                1 | 2 => BoolLIA::Conj(
                    Box::new(gen_bool_lia(rng, depth - 1)),
                    Box::new(gen_bool_lia(rng, depth - 1)),
                ),
                _ => BoolLIA::Disj(
                    Box::new(gen_bool_lia(rng, depth - 1)),
                    Box::new(gen_bool_lia(rng, depth - 1)),
                ),
            }
        }
    }

    let mut rng = Lcg(0x9e3779b97f4a7c15);
    for _ in 0..126 {
        let f = gen_bool_lia(&mut rng, 3);
        let cuts = f.cuts_of();
        let period = f.period_of().unwrap();
        let samples = build_lia_sample_points(&cuts, period);
        assert!(!samples.is_empty());
        assert!(samples.len() <= cuts.len() * (period + 1) + period);
        for w in samples.windows(2) {
            assert!(w[0].lt_int(&w[1]), "samples must be strictly increasing");
        }
        let (rust_sat, _) = tiered_lia_decide_1(&f).unwrap();
        queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&f, "z")));
        expected.push(rust_sat);
    }

    let z3_res = run_z3_lia_batch(&queries);
    let mut matched = 0usize;
    for (i, (rust_v, z3_v)) in expected.iter().zip(z3_res.iter()).enumerate() {
        match check_outcome(*rust_v, *z3_v) {
            OracleOutcome::Matched => matched += 1,
            OracleOutcome::Inconclusive => panic!("Z3 returned unknown at Tier3 case {i}"),
            OracleOutcome::Mismatch => {
                panic!("Mismatch at Tier3 case {i}: rust={rust_v}, z3={z3_v:?}, smt={}", queries[i])
            }
        }
    }
    assert_eq!(matched, 130);
}

#[test]
fn z3_lia_symbolic_nested_qe_50_cases() {
    let mut queries = Vec::new();
    let mut expected = Vec::new();

    // Case 1: ∃ x ∃ y. 2*x + 3*y = 7 (SAT at x = 2, y = 1)
    let f_2x_3y = QFIntFormula::Atom(ConstIntAtom::Cmp {
        op: CmpOp::Eq,
        lhs: ConstIntAffineExpr::Add(
            Box::new(ConstIntAffineExpr::Smul(
                ExactInt::from_i64(2),
                Box::new(ConstIntAffineExpr::Var(1)),
            )),
            Box::new(ConstIntAffineExpr::Smul(
                ExactInt::from_i64(3),
                Box::new(ConstIntAffineExpr::Var(0)),
            )),
        ),
        rhs: ConstIntAffineExpr::Const(ExactInt::from_i64(7)),
    });
    let elim_2x_3y = f_2x_3y.symbolic_elim_many(2).unwrap();
    let sat1 = elim_2x_3y.eval_int(&[]).unwrap();
    assert!(sat1);
    queries.push(format!("(exists ((y Int) (x Int)) {})", qf_lia_smt(&f_2x_3y, &["y", "x"])));
    expected.push(sat1);

    // Case 2: ∃ x ∃ y. 2*x + 4*y = 7 (UNSAT: even != 7)
    let f_2x_4y = QFIntFormula::Atom(ConstIntAtom::Cmp {
        op: CmpOp::Eq,
        lhs: ConstIntAffineExpr::Add(
            Box::new(ConstIntAffineExpr::Smul(
                ExactInt::from_i64(2),
                Box::new(ConstIntAffineExpr::Var(1)),
            )),
            Box::new(ConstIntAffineExpr::Smul(
                ExactInt::from_i64(4),
                Box::new(ConstIntAffineExpr::Var(0)),
            )),
        ),
        rhs: ConstIntAffineExpr::Const(ExactInt::from_i64(7)),
    });
    let sat2 = f_2x_4y.symbolic_elim_many(2).unwrap().eval_int(&[]).unwrap();
    assert!(!sat2);
    queries.push(format!("(exists ((y Int) (x Int)) {})", qf_lia_smt(&f_2x_4y, &["y", "x"])));
    expected.push(sat2);

    // Case 3: ∃ x ∃ y. (x - y ≡ 1 mod 4) ∧ 3*x + 2*y <= 10 ∧ x >= 1 ∧ y >= 1
    let f_mixed = QFIntFormula::Conj(
        Box::new(QFIntFormula::Atom(ConstIntAtom::Congr {
            expr: ConstIntAffineExpr::Sub(
                Box::new(ConstIntAffineExpr::Var(1)),
                Box::new(ConstIntAffineExpr::Var(0)),
            ),
            modulus: 4,
            rem: ExactInt::one(),
        })),
        Box::new(QFIntFormula::Conj(
            Box::new(QFIntFormula::Atom(ConstIntAtom::Cmp {
                op: CmpOp::Le,
                lhs: ConstIntAffineExpr::Add(
                    Box::new(ConstIntAffineExpr::Smul(
                        ExactInt::from_i64(3),
                        Box::new(ConstIntAffineExpr::Var(1)),
                    )),
                    Box::new(ConstIntAffineExpr::Smul(
                        ExactInt::from_i64(2),
                        Box::new(ConstIntAffineExpr::Var(0)),
                    )),
                ),
                rhs: ConstIntAffineExpr::Const(ExactInt::from_i64(10)),
            })),
            Box::new(QFIntFormula::Conj(
                Box::new(QFIntFormula::Atom(ConstIntAtom::Cmp {
                    op: CmpOp::Ge,
                    lhs: ConstIntAffineExpr::Var(1),
                    rhs: ConstIntAffineExpr::Const(ExactInt::one()),
                })),
                Box::new(QFIntFormula::Atom(ConstIntAtom::Cmp {
                    op: CmpOp::Ge,
                    lhs: ConstIntAffineExpr::Var(0),
                    rhs: ConstIntAffineExpr::Const(ExactInt::one()),
                })),
            )),
        )),
    );
    let sat3 = f_mixed.symbolic_elim_many(2).unwrap().eval_int(&[]).unwrap();
    assert!(sat3); // x=2, y=1: 2-1=1 mod 4, 6+2<=10
    queries.push(format!("(exists ((y Int) (x Int)) {})", qf_lia_smt(&f_mixed, &["y", "x"])));
    expected.push(sat3);

    // Cases 4..50: 47 randomized 2-variable coupled LIA formulas vs Z3
    let mut rng = Lcg(0x123456789abcdef1);
    let ops = [CmpOp::Le, CmpOp::Ge, CmpOp::Lt, CmpOp::Gt, CmpOp::Eq, CmpOp::Ne];
    for _ in 0..47 {
        let mut conj: Option<QFIntFormula> = None;
        for _ in 0..2 {
            let cx = rng.gen_int(-3, 3);
            let cy = rng.gen_int(-3, 3);
            let rhs = rng.gen_int(-8, 8);
            let op = ops[(rng.next_u32() as usize) % ops.len()];
            let expr = ConstIntAffineExpr::Add(
                Box::new(ConstIntAffineExpr::Smul(cx, Box::new(ConstIntAffineExpr::Var(1)))),
                Box::new(ConstIntAffineExpr::Smul(cy, Box::new(ConstIntAffineExpr::Var(0)))),
            );
            let atom = QFIntFormula::Atom(ConstIntAtom::Cmp {
                op,
                lhs: expr,
                rhs: ConstIntAffineExpr::Const(rhs),
            });
            conj = Some(match conj {
                None => atom,
                Some(prev) => QFIntFormula::Conj(Box::new(prev), Box::new(atom)),
            });
        }
        if rng.next_u32() % 2 == 0 {
            let cx = rng.gen_int(-2, 2);
            let cy = rng.gen_int(-2, 2);
            let moduli = [2usize, 3];
            let m = moduli[(rng.next_u32() as usize) % moduli.len()];
            let rem = rng.gen_int(0, (m - 1) as i64);
            let congr = QFIntFormula::Atom(ConstIntAtom::Congr {
                expr: ConstIntAffineExpr::Add(
                    Box::new(ConstIntAffineExpr::Smul(cx, Box::new(ConstIntAffineExpr::Var(1)))),
                    Box::new(ConstIntAffineExpr::Smul(cy, Box::new(ConstIntAffineExpr::Var(0)))),
                ),
                modulus: m,
                rem,
            });
            conj = Some(QFIntFormula::Conj(Box::new(conj.unwrap()), Box::new(congr)));
        }
        let qf = conj.unwrap();
        let elim = qf.symbolic_elim_many(2).unwrap();
        let rust_sat = elim.eval_int(&[]).unwrap();
        queries.push(format!("(exists ((y Int) (x Int)) {})", qf_lia_smt(&qf, &["y", "x"])));
        expected.push(rust_sat);
    }

    let z3_res = run_z3_lia_batch(&queries);
    for (i, (rust_v, z3_v)) in expected.iter().zip(z3_res.iter()).enumerate() {
        assert_eq!(
            Some(*rust_v),
            *z3_v,
            "Mismatch at nested LIA QE case {i}: smt={}",
            queries[i]
        );
    }
}

#[test]
fn two_sided_temporal_lia_parametric_and_compile_errors() {
    // Trace with duplicate timestamps (ties at t=5) and base_idx=100
    let mut s0 = IntSnapshot::new();
    s0.insert("Q", vec![vec![ExactInt::from_i64(2)]]);
    let mut s1 = IntSnapshot::new();
    s1.insert("P", vec![vec![ExactInt::from_i64(3)]]);
    let mut s2 = IntSnapshot::new();
    s2.insert("R", vec![vec![ExactInt::from_i64(6)]]);
    let mut s3 = IntSnapshot::new();
    s3.insert("R", vec![vec![ExactInt::from_i64(7)]]);

    let trace = IntIndexedTrace::try_new(
        vec![
            ExactRat::from_i64(0),
            ExactRat::from_i64(5),
            ExactRat::from_i64(5),
            ExactRat::from_i64(9),
        ],
        vec![s0, s1, s2.clone(), s3],
        100,
    )
    .unwrap();
    assert_eq!(trace.global_idx(1), 101);

    // 1. Two-sided bounded temporal + ExAdom + Congr + Tp + negated ExZ (∀ z)
    let iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let policy = IntFormula::Conj(
        Box::new(IntFormula::Once(
            iv.clone(),
            Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                Box::new(IntFormula::Rel {
                    rel: "Q".to_string(),
                    args: vec![0],
                }),
                Box::new(IntFormula::Atom(IntArithAtom::Congr {
                    expr: IntPoly::var(0),
                    modulus: 2,
                    rem: ExactInt::zero(),
                })),
            )))),
        )),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Eventually(
                iv.clone(),
                Box::new(IntFormula::ExAdom(Box::new(IntFormula::Rel {
                    rel: "R".to_string(),
                    args: vec![0],
                }))),
            )),
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
                    Box::new(IntFormula::Tp(0)),
                    Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                        op: CmpOp::Eq,
                        lhs: IntPoly::var(0),
                        rhs: IntPoly::constant(ExactInt::from_i64(101)),
                    })),
                )))),
                // ∀ z ∈ ℤ: 2*z != 3 (encoded as ¬∃ z. 2*z = 3)
                Box::new(IntFormula::Neg(Box::new(IntFormula::ExZ(Box::new(
                    IntFormula::Atom(IntArithAtom::Cmp {
                        op: CmpOp::Eq,
                        lhs: IntPoly::constant(ExactInt::from_i64(2)).mul(IntPoly::var(0)),
                        rhs: IntPoly::constant(ExactInt::from_i64(3)),
                    }),
                ))))),
            )),
        )),
    );
    let plan = compile_lia(&policy).expect("compile two-sided LIA policy");
    assert!(eval_lia_plan(&plan, &trace, 1, &[]));
    assert!(!eval_lia_plan(&plan, &trace, 2, &[])); // global_idx is 102, not 101

    // 2. Parametric fallback under ExAdom: ∃_adom x. R(x) ∧ (∃ z ∈ ℤ. x * z = 12 ∧ z ≡ 2 mod 4)
    let param_policy = IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Rel {
            rel: "R".to_string(),
            args: vec![0],
        }),
        Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::var(1).mul(IntPoly::var(0)),
                rhs: IntPoly::constant(ExactInt::from_i64(12)),
            })),
            Box::new(IntFormula::Atom(IntArithAtom::Congr {
                expr: IntPoly::var(0),
                modulus: 4,
                rem: ExactInt::from_i64(2),
            })),
        )))),
    )));
    let param_plan = compile_lia(&param_policy).expect("compile parametric LIA plan");
    // Trace 1: x=6 gives 6*z=12 -> z=2 ≡ 2 mod 4 (SAT)
    let trace_sat = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![s2], 0).unwrap();
    assert!(eval_lia_plan(&param_plan, &trace_sat, 0, &[]));
    // Reuse SAME compiled plan on unseen trace where only R(4) holds: 4*z=12 -> z=3 ≢ 2 mod 4 (UNSAT)
    let mut s_unsat = IntSnapshot::new();
    s_unsat.insert("R", vec![vec![ExactInt::from_i64(4)]]);
    let trace_unsat = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![s_unsat], 0).unwrap();
    assert!(!eval_lia_plan(&param_plan, &trace_unsat, 0, &[]));

    // 3. Nested past/future Next + Prev + Since + Until check + LRA untouched check
    let seq_policy = IntFormula::Since(
        iv.clone(),
        Box::new(IntFormula::ExAdom(Box::new(IntFormula::Rel {
            rel: "P".to_string(),
            args: vec![0],
        }))),
        Box::new(IntFormula::ExAdom(Box::new(IntFormula::Rel {
            rel: "Q".to_string(),
            args: vec![0],
        }))),
    );
    let seq_plan = compile_lia(&seq_policy).unwrap();
    assert!(eval_lia_plan(&seq_plan, &trace, 1, &[]));
    assert!(!eval_lia_plan(&seq_plan, &trace, 2, &[])); // snap 2 lacks P

    // Ensure existing LRA CoreFormula plan remains intact alongside IntFormula
    let lra_plan = crv_core::compiler::compile_lra(&CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::constant(ExactRat::from_i64(1)),
        Poly::constant(ExactRat::from_i64(1)),
    )))
    .unwrap();
    let lra_trace =
        crv_core::trace::IndexedTrace::from_parts(vec![ExactRat::zero()], vec![Default::default()], 0)
            .unwrap();
    assert!(eval_plan(&lra_plan, &lra_trace, 0, &[]));

    // 4. Error paths
    let bad_iv = Interval {
        left: ExactRat::from_i64(5),
        right: RightBound::Finite(ExactRat::from_i64(2)),
        left_open: false,
        right_open: false,
    };
    assert_eq!(
        compile_lia(&IntFormula::Once(
            bad_iv,
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::constant(ExactInt::zero()),
                IntPoly::constant(ExactInt::zero())
            )))
        )),
        Err(LiaCompileError::MalformedInterval)
    );

    let unbounded = IntFormula::Eventually(
        Interval::unbounded(ExactRat::zero(), false),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::constant(ExactInt::zero()),
            IntPoly::constant(ExactInt::zero()),
        ))),
    );
    assert_eq!(compile_lia(&unbounded), Err(LiaCompileError::UnboundedHorizon));

    let unguarded = IntFormula::ExAdom(Box::new(IntFormula::Atom(IntArithAtom::cmp(
        CmpOp::Eq,
        IntPoly::var(0),
        IntPoly::constant(ExactInt::zero()),
    ))));
    assert_eq!(compile_lia(&unguarded), Err(LiaCompileError::UnguardedAdom));

    let non_affine = IntFormula::Atom(IntArithAtom::cmp(
        CmpOp::Gt,
        IntPoly::var(0).mul(IntPoly::var(0)),
        IntPoly::constant(ExactInt::one()),
    ));
    assert_eq!(compile_lia(&non_affine), Err(LiaCompileError::NonAffineProduct));

    let invalid_mod = IntFormula::Atom(IntArithAtom::congr(
        IntPoly::var(0),
        0,
        ExactInt::zero(),
    ));
    assert_eq!(compile_lia(&invalid_mod), Err(LiaCompileError::InvalidModulus));
}

#[test]
fn lia_large_moduli_crt_compile_period_caps_and_checked_rename() {
    let unit_trace = IntIndexedTrace::try_new(
        vec![ExactRat::zero()],
        vec![IntSnapshot::new()],
        0,
    )
    .unwrap();

    // 1. Round-4 Finding #1 exact cases: M = usize::MAX
    let big_m = usize::MAX;
    let f_exists_crt = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::congr(
            IntPoly::var(0),
            big_m,
            ExactInt::zero(),
        ))),
        Box::new(IntFormula::Atom(IntArithAtom::congr(
            IntPoly::var(0),
            2,
            ExactInt::zero(),
        ))),
    )));
    let p_exists = compile_lia(&f_exists_crt).expect("conjunctive CRT with usize::MAX must compile");
    assert!(eval_lia_plan(&p_exists, &unit_trace, 0, &[]));
    assert_eq!(try_eval_lia_plan(&p_exists, &unit_trace, 0, &[]), Ok(true));
    assert_eq!(
        try_eval_lia_plan(&p_exists, &unit_trace, 1, &[]),
        Err(LiaEvalError::MalformedTrace)
    );
    assert!(p_exists.past().is_zero() && p_exists.future().is_zero());

    let f_not_exists = IntFormula::Neg(Box::new(IntFormula::ExZ(Box::new(IntFormula::Atom(
        IntArithAtom::congr(IntPoly::var(0), big_m, ExactInt::zero()),
    )))));
    let p_not_exists = compile_lia(&f_not_exists).expect("negated ExZ with usize::MAX must compile");
    assert!(!eval_lia_plan(&p_not_exists, &unit_trace, 0, &[]));
    assert_eq!(try_eval_lia_plan(&p_not_exists, &unit_trace, 0, &[]), Ok(false));

    // Additional BigInt Extended-GCD + CRT with interval bounds & exclusion:
    // ∃z. z >= 1 ∧ z <= M ∧ z != M ∧ z ≡ 0 (mod M) -> false (multiples are 0, M, 2M...)
    let f_interval_empty = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::one()),
        ))),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Le,
                IntPoly::var(0),
                IntPoly::constant(ExactInt::from_usize(big_m)),
            ))),
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Ne,
                    IntPoly::var(0),
                    IntPoly::constant(ExactInt::from_usize(big_m)),
                ))),
                Box::new(IntFormula::Atom(IntArithAtom::congr(
                    IntPoly::var(0),
                    big_m,
                    ExactInt::zero(),
                ))),
            )),
        )),
    )));
    let p_interval_empty = compile_lia(&f_interval_empty).unwrap();
    assert!(!eval_lia_plan(&p_interval_empty, &unit_trace, 0, &[]));

    // ∃z. (3*z + 1 ≡ 4 mod M) ∧ (z ≡ 0 mod 2) ∧ z >= 10 -> z = 1 (odd!) vs M
    let f_ax_b_crt = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::congr(
            IntPoly::constant(ExactInt::from_i64(3))
                .mul(IntPoly::var(0))
                .add(IntPoly::constant(ExactInt::one())),
            big_m,
            ExactInt::from_i64(4),
        ))),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::congr(
                IntPoly::var(0),
                2,
                ExactInt::zero(),
            ))),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::var(0),
                IntPoly::constant(ExactInt::from_i64(10)),
            ))),
        )),
    )));
    let p_ax_b_crt = compile_lia(&f_ax_b_crt).unwrap();
    let v_ax_b = eval_lia_plan(&p_ax_b_crt, &unit_trace, 0, &[]);

    // Z3 parity check for all 4 huge-modulus formulas
    let smt_queries = vec![
        format!(
            "(exists ((z Int)) (and (= (mod z {big_m}) 0) (= (mod z 2) 0)))"
        ),
        format!(
            "(not (exists ((z Int)) (= (mod z {big_m}) 0)))"
        ),
        format!(
            "(exists ((z Int)) (and (>= z 1) (<= z {big_m}) (not (= z {big_m})) (= (mod z {big_m}) 0)))"
        ),
        format!(
            "(exists ((z Int)) (and (= (mod (+ (* 3 z) 1) {big_m}) (mod 4 {big_m})) (= (mod z 2) 0) (>= z 10)))"
        ),
    ];
    let z3_out = run_z3_lia_batch(&smt_queries);
    assert_eq!(z3_out, vec![Some(true), Some(false), Some(false), Some(v_ax_b)]);

    // Direct symbolic_elim_1 on closed huge-modulus congruence returns verum without enumeration
    let closed_qf = QFIntFormula::Atom(ConstIntAtom::Congr {
        expr: ConstIntAffineExpr::Var(0),
        modulus: big_m,
        rem: ExactInt::zero(),
    });
    assert_eq!(closed_qf.symbolic_elim_1().unwrap().as_const_bool(), Some(true));

    // 2. Non-conjunctive general formulas > MAX_LIA_ENUM_PERIOD rejected at compile time
    let nonconj_over_cap = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(
        IntFormula::Atom(IntArithAtom::congr(
            IntPoly::var(0),
            MAX_LIA_ENUM_PERIOD + 1,
            ExactInt::zero(),
        )),
    ))));
    assert_eq!(
        compile_lia(&nonconj_over_cap),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    let nonconj_usize_max = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(
        IntFormula::Atom(IntArithAtom::congr(
            IntPoly::var(0),
            usize::MAX,
            ExactInt::zero(),
        )),
    ))));
    assert_eq!(
        compile_lia(&nonconj_usize_max),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    let disj_lcm_over_cap = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::zero()),
        ))),
        Box::new(IntFormula::Disj(
            Box::new(IntFormula::Atom(IntArithAtom::congr(
                IntPoly::var(0),
                200,
                ExactInt::zero(),
            ))),
            Box::new(IntFormula::Atom(IntArithAtom::congr(
                IntPoly::var(0),
                201,
                ExactInt::one(),
            ))),
        )),
    )));
    assert_eq!(
        compile_lia(&disj_lcm_over_cap),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    assert_eq!(
        try_build_lia_sample_points(&[], usize::MAX),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );
    let direct_nonconj = BoolLIA::Neg(Box::new(BoolLIA::Congr(
        CongrIntAtom1D::new(ExactInt::one(), ExactInt::zero(), MAX_LIA_ENUM_PERIOD + 1, ExactInt::zero())
            .unwrap(),
    )));
    assert_eq!(
        tiered_lia_decide_1(&direct_nonconj),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // 3. Round-4 Finding #5: IntFormula::try_rename rejects usize::MAX + 1 overflow cleanly
    let int_exz_tp1 = IntFormula::ExZ(Box::new(IntFormula::Tp(1)));
    assert_eq!(
        int_exz_tp1.try_rename(&|_| usize::MAX),
        Err(VarRenameError::VarIndexOverflow)
    );
    let int_exadom_tp1 = IntFormula::ExAdom(Box::new(IntFormula::Tp(1)));
    assert_eq!(
        int_exadom_tp1.try_rename(&|_| usize::MAX),
        Err(VarRenameError::VarIndexOverflow)
    );
    assert_eq!(
        int_exz_tp1.try_rename(&|v| v + 2),
        Ok(IntFormula::ExZ(Box::new(IntFormula::Tp(3))))
    );

    // 4. Round-5 Finding #1: 1-point equality elimination, compile-time pure Project elim,
    //    and bottom-up abstract Cooper bounds (no compiled plan can ever fail with ModulusPeriodOverflow).
    // (a) ∃x ∃z. 16385z = x  (Var(0)=z, Var(1)=x) -> compile_lia Ok + plan.is_wf() + Ok(true) == Z3 sat
    let eq_16385 = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Atom(
        IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::constant(ExactInt::from_i64(16385)).mul(IntPoly::var(0)),
            IntPoly::var(1),
        ),
    )))));
    let eq_16385_plan = compile_lia(&eq_16385).expect("closed 16385z = x compiles via 1-pt eq + BigInt CRT");
    assert!(eq_16385_plan.is_wf());
    assert_eq!(eval_lia_plan(&eq_16385_plan, &unit_trace, 0, &[]), true);
    assert_eq!(try_eval_lia_plan(&eq_16385_plan, &unit_trace, 0, &[]), Ok(true));

    // Complementary pair encoding of 16385z = x: (16385z - x <= 0) ∧ (-16385z + x <= 0)
    let diff_16385 = IntPoly::constant(ExactInt::from_i64(16385))
        .mul(IntPoly::var(0))
        .sub(IntPoly::var(1));
    let pair_eq_16385 = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Le,
            diff_16385.clone(),
            IntPoly::constant(ExactInt::zero()),
        ))),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            diff_16385,
            IntPoly::constant(ExactInt::zero()),
        ))),
    )))));
    let pair_eq_plan = compile_lia(&pair_eq_16385).expect("complementary inequality pair compiles");
    assert!(pair_eq_plan.is_wf());
    assert_eq!(try_eval_lia_plan(&pair_eq_plan, &unit_trace, 0, &[]), Ok(true));

    // Z3 parity check for ∃x ∃z. 16385z = x
    let z3_eq_16385 = run_z3_lia_batch(&[
        "(exists ((x Int) (z Int)) (= (* 16385 z) x))".to_string(),
    ]);
    assert_eq!(z3_eq_16385, vec![Some(true)]);

    // (b) Negated equality prevents 1-pt equality substitution and produces non-conjunctive modulus > 16384:
    //     must be rejected cleanly at compile time!
    let neg_eq_16385 = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Neg(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::constant(ExactInt::from_i64(16385)).mul(IntPoly::var(0)),
            IntPoly::var(1),
        ))),
    )))));
    assert_eq!(
        compile_lia(&neg_eq_16385),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    let big_pow2 = ExactInt::from_i128((usize::MAX as i128) + 1);
    let neg_eq_u64p1 = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Neg(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::constant(big_pow2).mul(IntPoly::var(0)),
            IntPoly::var(1),
        ))),
    )))));
    assert_eq!(
        compile_lia(&neg_eq_u64p1),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // (c) Nested Once/Adom + coprime Cmp scaling exceeding MAX_LIA_ENUM_PERIOD must fail at compile time
    let once_rz = IntFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(1)),
        Box::new(IntFormula::Rel {
            rel: "R".to_string(),
            args: vec![0],
        }),
    );
    let nested_once_coprime = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(once_rz.clone()),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::constant(ExactInt::from_i64(128)).mul(IntPoly::var(0)),
                IntPoly::var(1),
            ))),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Le,
                IntPoly::constant(ExactInt::from_i64(129)).mul(IntPoly::var(0)),
                IntPoly::var(1),
            ))),
        )),
    )))));
    assert_eq!(
        compile_lia(&nested_once_coprime),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    let adom_y_eq_z = IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Rel {
            rel: "R".to_string(),
            args: vec![0],
        }),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::var(1),
        ))),
    )));
    let nested_adom_coprime = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(adom_y_eq_z),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::constant(ExactInt::from_i64(128)).mul(IntPoly::var(0)),
                IntPoly::var(1),
            ))),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Le,
                IntPoly::constant(ExactInt::from_i64(129)).mul(IntPoly::var(0)),
                IntPoly::var(1),
            ))),
        )),
    )))));
    assert_eq!(
        compile_lia(&nested_adom_coprime),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // 3-quantifier escalating Cooper LCM: ∃x ∃y ∃z. Once(R(z)) ∧ 5z >= y ∧ 6z <= y ∧ 11z >= x ∧ 29y <= x
    // z coeff lcm = 330 -> y gets scaled coeffs 66, 55 and 29 -> lcm = 9570 -> 2*9570 + 1 = 19141 > 16384
    let three_q_escalating = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(
        IntFormula::ExZ(Box::new(IntFormula::Conj(
            Box::new(once_rz.clone()),
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Conj(
                    Box::new(IntFormula::Atom(IntArithAtom::cmp(
                        CmpOp::Ge,
                        IntPoly::constant(ExactInt::from_i64(5)).mul(IntPoly::var(0)),
                        IntPoly::var(1),
                    ))),
                    Box::new(IntFormula::Atom(IntArithAtom::cmp(
                        CmpOp::Le,
                        IntPoly::constant(ExactInt::from_i64(6)).mul(IntPoly::var(0)),
                        IntPoly::var(1),
                    ))),
                )),
                Box::new(IntFormula::Conj(
                    Box::new(IntFormula::Atom(IntArithAtom::cmp(
                        CmpOp::Ge,
                        IntPoly::constant(ExactInt::from_i64(11)).mul(IntPoly::var(0)),
                        IntPoly::var(2),
                    ))),
                    Box::new(IntFormula::Atom(IntArithAtom::cmp(
                        CmpOp::Le,
                        IntPoly::constant(ExactInt::from_i64(29)).mul(IntPoly::var(1)),
                        IntPoly::var(2),
                    ))),
                )),
            )),
        ))),
    ))));
    assert_eq!(
        compile_lia(&three_q_escalating),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // Small valid nested Once + Cmp parity: ∃x ∃z. Once_[0,1](R(z)) ∧ 2z = x
    let small_once_eq = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(once_rz),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::constant(ExactInt::from_i64(2)).mul(IntPoly::var(0)),
            IntPoly::var(1),
        ))),
    )))));
    let small_once_plan = compile_lia(&small_once_eq).expect("small Once(R(z)) ∧ 2z = x compiles");
    assert!(small_once_plan.is_wf());
    let mut r_snap = IntSnapshot::new();
    r_snap.insert("R", vec![vec![ExactInt::from_i64(7)]]);
    let r_trace = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![r_snap], 0).unwrap();
    assert_eq!(try_eval_lia_plan(&small_once_plan, &r_trace, 0, &[]), Ok(true));
    assert_eq!(try_eval_lia_plan(&small_once_plan, &unit_trace, 0, &[]), Ok(false));

    // 5. Round-6 Finding #1: canonical cancellation (x - x, z - z), Adom substitution order
    //    before inner Project, Parametric non-conj period check, and deduplicated cuts.
    let zero_iv = Interval::closed(ExactRat::zero(), ExactRat::from_i64(1));
    let mut r0_snap = IntSnapshot::new();
    r0_snap.insert("R", vec![vec![ExactInt::zero()]]);
    let r0_trace = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![r0_snap], 0).unwrap();

    // (a) ∃x ∃z. ¬Once_[0,1](16385z = x - x) -> x - x canonicalizes to 0, closes outer vars, Ok(true)
    let f_cancel_x = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Neg(
        Box::new(IntFormula::Once(
            zero_iv.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::constant(ExactInt::from_i64(16385)).mul(IntPoly::var(0)),
                IntPoly::var(1).sub(IntPoly::var(1)),
            ))),
        )),
    )))));
    let plan_cancel_x = compile_lia(&f_cancel_x).expect("x - x cancels cleanly");
    assert!(plan_cancel_x.is_wf());
    assert_eq!(eval_lia_plan(&plan_cancel_x, &r0_trace, 0, &[]), true);
    assert_eq!(try_eval_lia_plan(&plan_cancel_x, &r0_trace, 0, &[]), Ok(true));

    // Same atom rewritten as (16385z + x = x) also cancels x across lhs - rhs
    let f_cancel_x_lhs_rhs = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Neg(
        Box::new(IntFormula::Once(
            zero_iv.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::constant(ExactInt::from_i64(16385))
                    .mul(IntPoly::var(0))
                    .add(IntPoly::var(1)),
                IntPoly::var(1),
            ))),
        )),
    )))));
    let plan_cancel_lr = compile_lia(&f_cancel_x_lhs_rhs).expect("16385z + x = x cancels x cleanly");
    assert!(plan_cancel_lr.is_wf());
    assert_eq!(try_eval_lia_plan(&plan_cancel_lr, &r0_trace, 0, &[]), Ok(true));

    // z - z + 20000z = x inside Neg(Once) leaves 20000z = x and must be rejected at compile time
    let f_z_minus_z_plus_20k = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Neg(
        Box::new(IntFormula::Once(
            zero_iv.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::var(0)
                    .sub(IntPoly::var(0))
                    .add(IntPoly::constant(ExactInt::from_i64(20000)).mul(IntPoly::var(0))),
                IntPoly::var(1),
            ))),
        )),
    )))));
    assert_eq!(
        compile_lia(&f_z_minus_z_plus_20k),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // 20000z - 20000z = x eliminates z cleanly and solves ∃x. ¬Once_[0,1](0 = x) -> true
    let f_20k_cancel_z = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Neg(
        Box::new(IntFormula::Once(
            zero_iv.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::constant(ExactInt::from_i64(20000))
                    .mul(IntPoly::var(0))
                    .sub(IntPoly::constant(ExactInt::from_i64(20000)).mul(IntPoly::var(0))),
                IntPoly::var(1),
            ))),
        )),
    )))));
    let plan_20k_cancel = compile_lia(&f_20k_cancel_z).expect("20000z - 20000z cancels cleanly");
    assert!(plan_20k_cancel.is_wf());
    assert_eq!(try_eval_lia_plan(&plan_20k_cancel, &r0_trace, 0, &[]), Ok(true));

    // (b) ∃x ∃y∈adom. R(y) ∧ Tp(x) ∧ ∃z. ¬Once_[0,1](16385z = y)
    // Var(0)=z, Var(1)=y, Var(2)=x inside inner ExZ
    let inner_z_y = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
        zero_iv.clone(),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::constant(ExactInt::from_i64(16385)).mul(IntPoly::var(0)),
            IntPoly::var(1),
        ))),
    )))));
    let f_adom_before_proj = IntFormula::ExZ(Box::new(IntFormula::ExAdom(Box::new(
        IntFormula::Conj(
            Box::new(IntFormula::Rel {
                rel: "R".to_string(),
                args: vec![0],
            }),
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Tp(1)),
                Box::new(inner_z_y),
            )),
        ),
    ))));
    let plan_adom_proj =
        compile_lia(&f_adom_before_proj).expect("Adom outer binder compiles cleanly");
    assert!(plan_adom_proj.is_wf());
    assert_eq!(eval_lia_plan(&plan_adom_proj, &r0_trace, 0, &[]), true);
    assert_eq!(try_eval_lia_plan(&plan_adom_proj, &r0_trace, 0, &[]), Ok(true));
    assert_eq!(try_eval_lia_plan(&plan_adom_proj, &unit_trace, 0, &[]), Ok(false));

    // Nested Adom + inner Project using BOTH outer Project Var(x) and concrete Adom Var(y):
    // ∃x ∃y∈adom. R(y) ∧ (∃z. z = x + y ∧ z = 10)  evaluated on x=free? Closed: check against R(2) & x=8 -> true
    let f_adom_x_y_z = IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Rel {
            rel: "R".to_string(),
            args: vec![0],
        }),
        Box::new(IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::var(2).add(IntPoly::var(1)),
        ))))),
    )));
    let f_outer_x_adom = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::from_i64(8)),
        ))),
        Box::new(f_adom_x_y_z),
    )));
    let plan_outer_x_adom = compile_lia(&f_outer_x_adom).unwrap();
    assert!(plan_outer_x_adom.is_wf());
    let mut r2_snap = IntSnapshot::new();
    r2_snap.insert("R", vec![vec![ExactInt::from_i64(2)]]);
    let r2_trace = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![r2_snap], 0).unwrap();
    assert_eq!(try_eval_lia_plan(&plan_outer_x_adom, &r2_trace, 0, &[]), Ok(true));
    assert_eq!(try_eval_lia_plan(&plan_outer_x_adom, &unit_trace, 0, &[]), Ok(false));

    // Z3 parity check for both Round-6 #1 closed singleton formulas
    let z3_round6 = run_z3_lia_batch(&[
        "(exists ((x Int) (z Int)) (not (= (* 16385 z) (- x x))))".to_string(),
        "(exists ((x Int)) (and (= x 0) (exists ((z Int)) (not (= (* 16385 z) 0)))))".to_string(),
    ]);
    assert_eq!(z3_round6, vec![Some(true), Some(true)]);

    // (c) Parametric non-conjunctive > MAX_LIA_ENUM_PERIOD, canonical i128 coeff overflow, and cut dedup
    let bad_param_matrix = ParametricLiaMatrix::Neg(Box::new(ParametricLiaMatrix::Atom(
        ParametricLiaAtom::Congr {
            slope: Some(IntPoly::var(0)),
            intercept: IntPoly::constant(ExactInt::zero()),
            modulus: MAX_LIA_ENUM_PERIOD + 1,
            rem: ExactInt::zero(),
        },
    )));
    assert!(!bad_param_matrix.is_wf());
    assert!(!LiaExecutableQuery::Parametric(bad_param_matrix).is_wf());

    let param_neg_compile = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(
        IntFormula::Atom(IntArithAtom::congr(
            IntPoly::var(1).mul(IntPoly::var(0)),
            MAX_LIA_ENUM_PERIOD + 1,
            ExactInt::zero(),
        )),
    ))));
    assert_eq!(
        compile_lia(&param_neg_compile),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    let overflow_expr = ConstIntAffineExpr::Add(
        Box::new(ConstIntAffineExpr::Smul(
            ExactInt::from_i128(i128::MAX),
            Box::new(ConstIntAffineExpr::Var(0)),
        )),
        Box::new(ConstIntAffineExpr::Smul(
            ExactInt::one(),
            Box::new(ConstIntAffineExpr::Var(0)),
        )),
    );
    assert_eq!(
        overflow_expr.canonicalize(),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );
    let x_minus_x_expr = ConstIntAffineExpr::Sub(
        Box::new(ConstIntAffineExpr::Var(1)),
        Box::new(ConstIntAffineExpr::Var(1)),
    );
    assert!(!x_minus_x_expr.has_outer_vars());
    assert!(!x_minus_x_expr.has_var0());
    assert_eq!(
        x_minus_x_expr.canonicalize(),
        Ok(ConstIntAffineExpr::Const(ExactInt::zero()))
    );
    let z_minus_z_expr = ConstIntAffineExpr::Sub(
        Box::new(ConstIntAffineExpr::Var(0)),
        Box::new(ConstIntAffineExpr::Var(0)),
    );
    assert!(!z_minus_z_expr.has_var0());
    assert!(!z_minus_z_expr.has_outer_vars());

    let dup_bool_lia = BoolLIA::Conj(
        Box::new(BoolLIA::Cmp(LinearIntAtom1D {
            a: ExactInt::one(),
            b: ExactInt::from_i64(-5),
            op: CmpOp::Ge,
        })),
        Box::new(BoolLIA::Cmp(LinearIntAtom1D {
            a: ExactInt::one(),
            b: ExactInt::from_i64(-5),
            op: CmpOp::Ge,
        })),
    );
    assert_eq!(dup_bool_lia.cuts_of(), vec![ExactInt::from_i64(-5)]);

    // 6. Round-7 #1 & #2: outer Adom before inner Project + unconditional overflow check
    // (a) ∃y∈adom. R(y) ∧ ∃x ∃z. ¬Once_[0,1](16385z = y + (x - x))
    // Var(0)=z, Var(1)=x, Var(2)=y inside inner ExZ(z)
    let inner_16385z_eq_y_plus_xx = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(
        IntFormula::Once(
            zero_iv.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::constant(ExactInt::from_i64(16385)).mul(IntPoly::var(0)),
                IntPoly::var(2).add(IntPoly::var(1).sub(IntPoly::var(1))),
            ))),
        ),
    ))));
    let f_outer_adom_before_nested_proj = IntFormula::ExAdom(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Rel {
            rel: "R".to_string(),
            args: vec![0],
        }),
        Box::new(IntFormula::ExZ(Box::new(inner_16385z_eq_y_plus_xx))),
    )));
    let plan_outer_adom = compile_lia(&f_outer_adom_before_nested_proj)
        .expect("outer Adom -> Project(x) -> Project(z) compiles");
    assert!(plan_outer_adom.is_wf());
    assert_eq!(eval_lia_plan(&plan_outer_adom, &r0_trace, 0, &[]), true);
    assert_eq!(try_eval_lia_plan(&plan_outer_adom, &r0_trace, 0, &[]), Ok(true));
    assert_eq!(try_eval_lia_plan(&plan_outer_adom, &unit_trace, 0, &[]), Ok(false));

    // Also non-zero R(7) with ∃y∈adom. R(y) ∧ ∃x ∃z. ¬Once_[0,1](16385z = y)
    let mut r7_snap = IntSnapshot::new();
    r7_snap.insert("R", vec![vec![ExactInt::from_i64(7)]]);
    let r7_trace = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![r7_snap], 0).unwrap();
    assert_eq!(try_eval_lia_plan(&plan_outer_adom, &r7_trace, 0, &[]), Ok(true));

    // Open formula evaluated with concrete outer env: ∃z. 16385z = x (using env = [42] / [16385])
    let open_16385_eq_x = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::cmp(
        CmpOp::Eq,
        IntPoly::constant(ExactInt::from_i64(16385)).mul(IntPoly::var(0)),
        IntPoly::var(1),
    ))));
    let open_16385_plan = compile_lia(&open_16385_eq_x).unwrap();
    assert!(open_16385_plan.is_wf());
    assert_eq!(
        try_eval_lia_plan(&open_16385_plan, &unit_trace, 0, &[ExactInt::from_i64(42)]),
        Ok(false)
    );
    assert_eq!(
        try_eval_lia_plan(&open_16385_plan, &unit_trace, 0, &[ExactInt::from_i64(16385)]),
        Ok(true)
    );

    let z3_round7 = run_z3_lia_batch(&[
        "(exists ((y Int)) (and (= y 0) (exists ((x Int) (z Int)) (not (= (* 16385 z) (+ y (- x x)))))))".to_string(),
    ]);
    assert_eq!(z3_round7, vec![Some(true)]);

    // (b) Finding #2: non-branching outer Project must NOT ignore `new_out.overflow`!
    // ∃x ∃z. z = x ∧ Prev_[0,1](z + (2^127 - 1)*x >= 0)
    let m_huge = ExactInt::from_i128(i128::MAX);
    let prev_huge = IntFormula::Prev(
        zero_iv.clone(),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::var(0).add(IntPoly::constant(m_huge.clone()).mul(IntPoly::var(1))),
            IntPoly::constant(ExactInt::zero()),
        ))),
    );
    let overflow_nonbranch = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::var(1),
        ))),
        Box::new(prev_huge.clone()),
    )))));
    assert_eq!(
        compile_lia(&overflow_nonbranch),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // Same using complementary inequality pair (z - x <= 0 ∧ z - x >= 0)
    let overflow_nonbranch_pair =
        IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Le,
                    IntPoly::var(0).sub(IntPoly::var(1)),
                    IntPoly::constant(ExactInt::zero()),
                ))),
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Ge,
                    IntPoly::var(0).sub(IntPoly::var(1)),
                    IntPoly::constant(ExactInt::zero()),
                ))),
            )),
            Box::new(prev_huge),
        )))));
    assert_eq!(
        compile_lia(&overflow_nonbranch_pair),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // Direct AST construction of that overflowed plan fails `is_wf()` and `lia_query_is_wf`
    let raw_overflow_plan = crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
        crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
            crv_core::lia_compiler::LiaQueryPlan::Conj(
                Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(
                    ConstIntAtom::Cmp {
                        op: CmpOp::Eq,
                        lhs: ConstIntAffineExpr::Sub(
                            Box::new(ConstIntAffineExpr::Var(0)),
                            Box::new(ConstIntAffineExpr::Var(1)),
                        ),
                        rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                    },
                )),
                Box::new(crv_core::lia_compiler::LiaQueryPlan::Prev(
                    zero_iv,
                    Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(
                        ConstIntAtom::Cmp {
                            op: CmpOp::Ge,
                            lhs: ConstIntAffineExpr::Add(
                                Box::new(ConstIntAffineExpr::Var(0)),
                                Box::new(ConstIntAffineExpr::Smul(
                                    m_huge,
                                    Box::new(ConstIntAffineExpr::Var(1)),
                                )),
                            ),
                            rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                        },
                    )),
                )),
            ),
        )),
    ));
    assert!(!raw_overflow_plan.is_wf());
    assert!(!crv_core::lia_compiler::lia_query_is_wf(
        &LiaExecutableQuery::Affine(raw_overflow_plan)
    ));

    // 7. Round-8 #1, #2, #6 & Disj+GCD regressions
    // (a) Round-8 #1: ∃t ∃x ∃z. z=x ∧ Prev_[0,1](⋀_{c∈{22,28,29}} c*z + x + t >= 0)
    //     Var(0)=z, Var(1)=x, Var(2)=t inside ExZ(z). Substituting z=x produces {23, 29, 30}
    //     whose LCM is 20010 > 16384 -> MUST be rejected at compile time!
    let round8_conj = [22i64, 28, 29]
        .into_iter()
        .map(|c| {
            IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::constant(ExactInt::from_i64(c))
                    .mul(IntPoly::var(0))
                    .add(IntPoly::var(1))
                    .add(IntPoly::var(2)),
                IntPoly::constant(ExactInt::zero()),
            ))
        })
        .reduce(|a, b| IntFormula::Conj(Box::new(a), Box::new(b)))
        .unwrap();
    let round8_f1 = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::ExZ(
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::var(0),
                IntPoly::var(1),
            ))),
            Box::new(IntFormula::Prev(
                Interval::closed(ExactRat::zero(), ExactRat::from_i64(1)),
                Box::new(round8_conj),
            )),
        )),
    )))));
    assert_eq!(
        compile_lia(&round8_f1),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // (b) Round-8 #2: 65+ distinct outer coeffs must NOT widen to Top and suppress overflow!
    //     ∃x ∃z. z=x ∧ (⋀_{k=2..=64} k*x >= 0) ∧ Prev_[0,1](z + (2^127 - 1)*x >= 0)
    let prev_r8_huge = IntFormula::Prev(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(1)),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::var(0).add(IntPoly::constant(ExactInt::from_i128(i128::MAX)).mul(IntPoly::var(1))),
            IntPoly::constant(ExactInt::zero()),
        ))),
    );
    let mut wide_chain = IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::var(1),
        ))),
        Box::new(prev_r8_huge),
    );
    for k in 2i64..=64 {
        wide_chain = IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::constant(ExactInt::from_i64(k)).mul(IntPoly::var(1)),
                IntPoly::constant(ExactInt::zero()),
            ))),
            Box::new(wide_chain),
        );
    }
    let round8_f2 = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(wide_chain))));
    assert_eq!(
        compile_lia(&round8_f2),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    fn balanced_int_conj(mut items: Vec<IntFormula>) -> IntFormula {
        assert!(!items.is_empty());
        while items.len() > 1 {
            let mut next = Vec::with_capacity(items.len().div_ceil(2));
            let mut it = items.into_iter();
            while let Some(a) = it.next() {
                if let Some(b) = it.next() {
                    next.push(IntFormula::Conj(Box::new(a), Box::new(b)));
                } else {
                    next.push(a);
                }
            }
            items = next;
        }
        items.pop().unwrap()
    }
    fn balanced_plan_conj(mut items: Vec<crv_core::lia_compiler::LiaQueryPlan>) -> crv_core::lia_compiler::LiaQueryPlan {
        assert!(!items.is_empty());
        while items.len() > 1 {
            let mut next = Vec::with_capacity(items.len().div_ceil(2));
            let mut it = items.into_iter();
            while let Some(a) = it.next() {
                if let Some(b) = it.next() {
                    next.push(crv_core::lia_compiler::LiaQueryPlan::Conj(Box::new(a), Box::new(b)));
                } else {
                    next.push(a);
                }
            }
            items = next;
        }
        items.pop().unwrap()
    }

    // Over 512 distinct homogeneous shapes (coupled with Once(z+x>=0) so pure elim cannot fold away)
    // returns Err(ModulusPeriodOverflow) cleanly
    let over_512_items: Vec<IntFormula> = (1i64..=514)
        .map(|k| {
            IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::constant(ExactInt::from_i64(k))
                    .mul(IntPoly::var(1))
                    .add(IntPoly::var(0)),
                IntPoly::constant(ExactInt::zero()),
            ))
        })
        .collect();
    let coupled_once = IntFormula::Once(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(1)),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::var(0).add(IntPoly::var(1)),
            IntPoly::constant(ExactInt::zero()),
        ))),
    );
    let over_512 = IntFormula::Conj(
        Box::new(coupled_once),
        Box::new(balanced_int_conj(over_512_items)),
    );
    assert_eq!(
        compile_lia(&IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(over_512))))),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // (c) Round-8 #6: LiaQueryPlan::is_wf == lia_query_is_wf(&Affine(plan)) identically
    let build_linear_congr_chain_plan = |max_m: usize| {
        let mut p = crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Congr {
            expr: ConstIntAffineExpr::Var(0),
            modulus: 2,
            rem: ExactInt::zero(),
        });
        for m in 3..=max_m {
            p = crv_core::lia_compiler::LiaQueryPlan::Conj(
                Box::new(p),
                Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Congr {
                    expr: ConstIntAffineExpr::Var(0),
                    modulus: m,
                    rem: ExactInt::zero(),
                })),
            );
        }
        p
    };
    let build_balanced_congr_chain_plan = |max_m: usize| {
        let items: Vec<crv_core::lia_compiler::LiaQueryPlan> = (2..=max_m)
            .map(|m| {
                crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Congr {
                    expr: ConstIntAffineExpr::Var(0),
                    modulus: m,
                    rem: ExactInt::zero(),
                })
            })
            .collect();
        balanced_plan_conj(items)
    };
    let raw_congr_66 = build_linear_congr_chain_plan(66);
    assert_eq!(
        raw_congr_66.is_wf(),
        crv_core::lia_compiler::lia_query_is_wf(&LiaExecutableQuery::Affine(raw_congr_66.clone()))
    );
    assert!(raw_congr_66.is_wf());

    let raw_congr_520 = build_balanced_congr_chain_plan(520);
    assert_eq!(
        raw_congr_520.is_wf(),
        crv_core::lia_compiler::lia_query_is_wf(&LiaExecutableQuery::Affine(raw_congr_520.clone()))
    );
    assert!(!raw_congr_520.is_wf());

    // (d) Disj + GCD-reduced 1-point equality:
    //     ExZ(ExZ(Disj(Conj(Once([0,1], 0=0), Conj(2*x0 + y1 = 0, 2*x0 + (i128::MAX/2 + 1)*z2 <= 0)), x0 <= 0)))
    let half_max_p1 = ExactInt::from_i128(i128::MAX / 2 + 1);
    let iv_01 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(1));
    let disj_gcd_body = IntFormula::Disj(
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Once(
                iv_01.clone(),
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Eq,
                    IntPoly::constant(ExactInt::zero()),
                    IntPoly::constant(ExactInt::zero()),
                ))),
            )),
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Eq,
                    IntPoly::constant(ExactInt::from_i64(2))
                        .mul(IntPoly::var(0))
                        .add(IntPoly::var(1)),
                    IntPoly::constant(ExactInt::zero()),
                ))),
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Le,
                    IntPoly::constant(ExactInt::from_i64(2))
                        .mul(IntPoly::var(0))
                        .add(IntPoly::constant(half_max_p1.clone()).mul(IntPoly::var(2))),
                    IntPoly::constant(ExactInt::zero()),
                ))),
            )),
        )),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Le,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::zero()),
        ))),
    );
    let disj_gcd_open = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(disj_gcd_body.clone()))));
    let disj_gcd_plan =
        compile_lia(&disj_gcd_open).expect("GCD 1-pt reduction avoids i128::MAX*2 overflow");
    assert!(disj_gcd_plan.is_wf());
    assert_eq!(
        try_eval_lia_plan(&disj_gcd_plan, &unit_trace, 0, &[ExactInt::from_i64(2)]),
        Ok(true)
    );

    // Also evaluate the pure LHS 1-pt branch (`Disj` without `x0 <= 0` or false RHS) to directly
    // exercise `subst_scaled_var0` GCD reduction at runtime with z2 = 2, x0 = -M, y1 = 2*M!
    let disj_gcd_force_lhs = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Disj(
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Once(
                iv_01.clone(),
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Eq,
                    IntPoly::constant(ExactInt::zero()),
                    IntPoly::constant(ExactInt::zero()),
                ))),
            )),
            Box::new(IntFormula::Conj(
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Eq,
                    IntPoly::constant(ExactInt::from_i64(2))
                        .mul(IntPoly::var(0))
                        .add(IntPoly::var(1)),
                    IntPoly::constant(ExactInt::zero()),
                ))),
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Le,
                    IntPoly::constant(ExactInt::from_i64(2))
                        .mul(IntPoly::var(0))
                        .add(IntPoly::constant(half_max_p1).mul(IntPoly::var(2))),
                    IntPoly::constant(ExactInt::zero()),
                ))),
            )),
        )),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Le,
                IntPoly::var(0),
                IntPoly::constant(ExactInt::from_i64(-1)),
            ))),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::var(0),
                IntPoly::constant(ExactInt::one()),
            ))),
        )),
    )))));
    let force_lhs_plan = compile_lia(&disj_gcd_force_lhs).unwrap();
    assert!(force_lhs_plan.is_wf());
    assert_eq!(
        try_eval_lia_plan(&force_lhs_plan, &unit_trace, 0, &[ExactInt::from_i64(2)]),
        Ok(true)
    );

    // Unreduced Disj dynamic cut combination exceeding 16384 rejected at compile time
    let unreduced_disj_over = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Disj(
            Box::new(IntFormula::Once(
                iv_01,
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Ge,
                    IntPoly::var(0),
                    IntPoly::var(1),
                ))),
            )),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::constant(ExactInt::from_i64(128)).mul(IntPoly::var(0)),
                IntPoly::var(1),
            ))),
        )),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Le,
            IntPoly::constant(ExactInt::from_i64(129)).mul(IntPoly::var(0)),
            IntPoly::var(1),
        ))),
    )))));
    assert_eq!(
        compile_lia(&unreduced_disj_over),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // 8. Round-9 M1, M2 & m3 regressions
    let iv_00 = Interval::closed(ExactRat::zero(), ExactRat::zero());
    let iv_01_r9 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(1));
    let m_huge = ExactInt::from_i128(i128::MAX);
    let trace_01 = IntIndexedTrace::try_new(
        vec![ExactRat::zero(), ExactRat::from_i64(1)],
        vec![IntSnapshot::default(), IntSnapshot::default()],
        0,
    )
    .unwrap();

    // (a) Round-9 M1 original: ∃x ∃z ∃w. 2w=0 ∧ Prev_[0,1](w=0) ∧ Prev_[0,1](z=x) ∧ 2z=0 ∧ 2z+(2^127-1)x>=0
    //     Var(0)=w, Var(1)=z, Var(2)=x inside innermost ExZ(w).
    let m1_orig_body = balanced_int_conj(vec![
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::constant(ExactInt::from_i64(2)).mul(IntPoly::var(0)),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Prev(
            iv_01_r9.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::var(0),
                IntPoly::constant(ExactInt::zero()),
            ))),
        ),
        IntFormula::Prev(
            iv_01_r9.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::var(1),
                IntPoly::var(2),
            ))),
        ),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::constant(ExactInt::from_i64(2)).mul(IntPoly::var(1)),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::constant(ExactInt::from_i64(2))
                .mul(IntPoly::var(1))
                .add(IntPoly::constant(m_huge.clone()).mul(IntPoly::var(2))),
            IntPoly::constant(ExactInt::zero()),
        )),
    ]);
    let m1_orig_f = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::ExZ(
        Box::new(m1_orig_body),
    )))));
    assert_eq!(compile_lia(&m1_orig_f), Err(LiaCompileError::ModulusPeriodOverflow));

    // Also construct the matching raw LiaQueryPlan to verify `is_wf() == false` and `lia_query_is_wf == false`!
    let m1_orig_plan = crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
        crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
            crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(balanced_plan_conj(vec![
                crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: ConstIntAffineExpr::Smul(
                        ExactInt::from_i64(2),
                        Box::new(ConstIntAffineExpr::Var(0)),
                    ),
                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                }),
                crv_core::lia_compiler::LiaQueryPlan::Prev(
                    iv_01_r9.clone(),
                    Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                        op: CmpOp::Eq,
                        lhs: ConstIntAffineExpr::Var(0),
                        rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                    })),
                ),
                crv_core::lia_compiler::LiaQueryPlan::Prev(
                    iv_01_r9.clone(),
                    Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                        op: CmpOp::Eq,
                        lhs: ConstIntAffineExpr::Var(1),
                        rhs: ConstIntAffineExpr::Var(2),
                    })),
                ),
                crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: ConstIntAffineExpr::Smul(
                        ExactInt::from_i64(2),
                        Box::new(ConstIntAffineExpr::Var(1)),
                    ),
                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                }),
                crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                    op: CmpOp::Ge,
                    lhs: ConstIntAffineExpr::Add(
                        Box::new(ConstIntAffineExpr::Smul(
                            ExactInt::from_i64(2),
                            Box::new(ConstIntAffineExpr::Var(1)),
                        )),
                        Box::new(ConstIntAffineExpr::Smul(
                            m_huge.clone(),
                            Box::new(ConstIntAffineExpr::Var(2)),
                        )),
                    ),
                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                }),
            ]))),
        )),
    ));
    assert!(!m1_orig_plan.is_wf());
    assert!(!crv_core::lia_compiler::lia_query_is_wf(
        &LiaExecutableQuery::Affine(m1_orig_plan)
    ));

    // (b) Round-9 M1 congruence: ∃u ∃w ∃z. Prev_[0,0](2w=2u) ∧ 3w=3u ∧ (3w%9000==0) ∧ Prev_[0,0](z=u) ∧ z=0
    //     Var(0)=z, Var(1)=w, Var(2)=u inside ExZ(z).
    let m1_congr_body = balanced_int_conj(vec![
        IntFormula::Prev(
            iv_00.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::constant(ExactInt::from_i64(2)).mul(IntPoly::var(1)),
                IntPoly::constant(ExactInt::from_i64(2)).mul(IntPoly::var(2)),
            ))),
        ),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::constant(ExactInt::from_i64(3)).mul(IntPoly::var(1)),
            IntPoly::constant(ExactInt::from_i64(3)).mul(IntPoly::var(2)),
        )),
        IntFormula::Atom(IntArithAtom::congr(
            IntPoly::constant(ExactInt::from_i64(3)).mul(IntPoly::var(1)),
            9000,
            ExactInt::zero(),
        )),
        IntFormula::Prev(
            iv_00,
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::var(0),
                IntPoly::var(2),
            ))),
        ),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::zero()),
        )),
    ]);
    let m1_congr_f = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::ExZ(
        Box::new(m1_congr_body),
    )))));
    assert_eq!(compile_lia(&m1_congr_f), Err(LiaCompileError::ModulusPeriodOverflow));

    // (c) Round-9 M1 free_guard reordering variants:
    //     1) ∃x ∃z ∃w. (w+z+2x=0) ∧ (z+16385x=0) ∧ (w=0) ∧ (z-x>=0) ∧ Prev_[0,1](5x>=0)
    //        Wait: all coefficients here fit in i128 without overflow and no large modulus is created,
    //        so it cleanly compiles and evaluates to Ok(true) (witness x=z=w=0, matching Z3 sat).
    let free_guard_16385_body = balanced_int_conj(vec![
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0)
                .add(IntPoly::var(1))
                .add(IntPoly::constant(ExactInt::from_i64(2)).mul(IntPoly::var(2))),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(1).add(IntPoly::constant(ExactInt::from_i64(16385)).mul(IntPoly::var(2))),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::var(1).sub(IntPoly::var(2)),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Prev(
            iv_01_r9.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::constant(ExactInt::from_i64(5)).mul(IntPoly::var(2)),
                IntPoly::constant(ExactInt::zero()),
            ))),
        ),
    ]);
    let free_guard_16385_f = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(
        IntFormula::ExZ(Box::new(free_guard_16385_body)),
    ))));
    let fg_16385_plan = compile_lia(&free_guard_16385_f).unwrap();
    assert!(fg_16385_plan.is_wf());
    assert_eq!(try_eval_lia_plan(&fg_16385_plan, &trace_01, 1, &[]), Ok(true));

    //     2) True free_guard reordering overflow variant:
    //        ∃x ∃z ∃w. (w+z+2x=0) ∧ (w=0) ∧ (z+(2^127-1)x=0) ∧ (z-x>=0) ∧ Prev_[0,1](5x>=0)
    //        Runtime hoists `z+(2^127-1)x=0` ahead of `z+2x=0` via `free_guard`, overflowing `i128`
    //        in `z-x>=0`; abstract analysis tries all `|c_z|<=1` pivots regardless of order -> Err!
    let free_guard_overflow_body = balanced_int_conj(vec![
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0)
                .add(IntPoly::var(1))
                .add(IntPoly::constant(ExactInt::from_i64(2)).mul(IntPoly::var(2))),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(1).add(IntPoly::constant(m_huge).mul(IntPoly::var(2))),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::var(1).sub(IntPoly::var(2)),
            IntPoly::constant(ExactInt::zero()),
        )),
        IntFormula::Prev(
            iv_01_r9.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Ge,
                IntPoly::constant(ExactInt::from_i64(5)).mul(IntPoly::var(2)),
                IntPoly::constant(ExactInt::zero()),
            ))),
        ),
    ]);
    let free_guard_overflow_f = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(
        IntFormula::ExZ(Box::new(free_guard_overflow_body)),
    ))));
    assert_eq!(
        compile_lia(&free_guard_overflow_f),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // (d) Round-9 M2: ∃x ∃z. z=0 ∧ (z≡0 mod 131 ∨ z≡0 mod 137) ∧ ¬Prev_[0,1](z+x>0)
    let m2_body = IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::zero()),
        ))),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Disj(
                Box::new(IntFormula::Atom(IntArithAtom::congr(
                    IntPoly::var(0),
                    131,
                    ExactInt::zero(),
                ))),
                Box::new(IntFormula::Atom(IntArithAtom::congr(
                    IntPoly::var(0),
                    137,
                    ExactInt::zero(),
                ))),
            )),
            Box::new(IntFormula::Neg(Box::new(IntFormula::Prev(
                iv_01_r9.clone(),
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Gt,
                    IntPoly::var(0).add(IntPoly::var(1)),
                    IntPoly::constant(ExactInt::zero()),
                ))),
            )))),
        )),
    );
    let m2_f = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(m2_body))));
    assert_eq!(compile_lia(&m2_f), Err(LiaCompileError::ModulusPeriodOverflow));

    let m2_plan = crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
        crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
            crv_core::lia_compiler::LiaQueryPlan::Conj(
                Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: ConstIntAffineExpr::Var(0),
                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                })),
                Box::new(crv_core::lia_compiler::LiaQueryPlan::Conj(
                    Box::new(crv_core::lia_compiler::LiaQueryPlan::Disj(
                        Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(
                            ConstIntAtom::Congr {
                                expr: ConstIntAffineExpr::Var(0),
                                modulus: 131,
                                rem: ExactInt::zero(),
                            },
                        )),
                        Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(
                            ConstIntAtom::Congr {
                                expr: ConstIntAffineExpr::Var(0),
                                modulus: 137,
                                rem: ExactInt::zero(),
                            },
                        )),
                    )),
                    Box::new(crv_core::lia_compiler::LiaQueryPlan::Neg(Box::new(
                        crv_core::lia_compiler::LiaQueryPlan::Prev(
                            iv_01_r9.clone(),
                            Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(
                                ConstIntAtom::Cmp {
                                    op: CmpOp::Gt,
                                    lhs: ConstIntAffineExpr::Add(
                                        Box::new(ConstIntAffineExpr::Var(0)),
                                        Box::new(ConstIntAffineExpr::Var(1)),
                                    ),
                                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                                },
                            )),
                        ),
                    ))),
                )),
            ),
        )),
    ));
    assert!(!m2_plan.is_wf());
    assert!(!crv_core::lia_compiler::lia_query_is_wf(
        &LiaExecutableQuery::Affine(m2_plan)
    ));

    // (e) Round-9 m3: linear-time substitution on deep left-nested Disj(z >= 0) of sizes 256 & 2048
    for n in [256usize, 2048] {
        let mut qf_disj_tree = QFIntFormula::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Ge,
            lhs: ConstIntAffineExpr::Var(0),
            rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
        });
        for _ in 1..n {
            qf_disj_tree = QFIntFormula::Disj(
                Box::new(qf_disj_tree),
                Box::new(QFIntFormula::Atom(ConstIntAtom::Cmp {
                    op: CmpOp::Ge,
                    lhs: ConstIntAffineExpr::Var(0),
                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                })),
            );
        }
        let qf_full = QFIntFormula::Conj(
            Box::new(QFIntFormula::Atom(ConstIntAtom::Cmp {
                op: CmpOp::Eq,
                lhs: ConstIntAffineExpr::Var(0),
                rhs: ConstIntAffineExpr::Var(1),
            })),
            Box::new(qf_disj_tree),
        );
        let elim = qf_full.symbolic_elim_1().unwrap();
        assert_eq!(elim.eval_int(&[ExactInt::from_i64(0)]), Some(true));
        assert_eq!(elim.eval_int(&[ExactInt::from_i64(-1)]), Some(false));

        let mut int_disj = IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Ge,
            IntPoly::var(0),
            IntPoly::constant(ExactInt::zero()),
        ));
        for _ in 1..n {
            int_disj = IntFormula::Disj(
                Box::new(int_disj),
                Box::new(IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Ge,
                    IntPoly::var(0),
                    IntPoly::constant(ExactInt::zero()),
                ))),
            );
        }
        let int_full = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Eq,
                IntPoly::var(0),
                IntPoly::var(1),
            ))),
            Box::new(IntFormula::Conj(
                Box::new(int_disj),
                Box::new(IntFormula::Prev(
                    iv_01_r9.clone(),
                    Box::new(IntFormula::Atom(IntArithAtom::cmp(
                        CmpOp::Ge,
                        IntPoly::var(1),
                        IntPoly::constant(ExactInt::zero()),
                    ))),
                )),
            )),
        )))));
        let plan_m3 = compile_lia(&int_full).unwrap();
        assert_eq!(try_eval_lia_plan(&plan_m3, &trace_01, 1, &[]), Ok(true));
    }

    // 9. Nested Cooper-to-1pt scaling completeness regressions (Round-10 pre-audit):
    //    Inner Case 2 (lcm=12) scales 5x-w up to 15x-3w; outer Case 1 (m_best=6) MUST detect
    //    that `min_c0 = 15 / 3 = 5 <= 6`, catching `5 * 5460 = 27300 > 16384`.
    let eq_2y_sub_x = IntFormula::Atom(IntArithAtom::cmp(
        CmpOp::Eq,
        IntPoly::constant(ExactInt::from_i64(2))
            .mul(IntPoly::var(0))
            .sub(IntPoly::var(1)),
        IntPoly::constant(ExactInt::zero()),
    ));
    let eq_4y_3x_w = IntFormula::Atom(IntArithAtom::cmp(
        CmpOp::Eq,
        IntPoly::constant(ExactInt::from_i64(4))
            .mul(IntPoly::var(0))
            .add(IntPoly::constant(ExactInt::from_i64(3)).mul(IntPoly::var(1)))
            .sub(IntPoly::var(2)),
        IntPoly::constant(ExactInt::zero()),
    ));
    let ge_3y_w = IntFormula::Atom(IntArithAtom::cmp(
        CmpOp::Ge,
        IntPoly::constant(ExactInt::from_i64(3))
            .mul(IntPoly::var(0))
            .add(IntPoly::var(2)),
        IntPoly::constant(ExactInt::zero()),
    ));
    let outer_6x_w = IntFormula::Atom(IntArithAtom::cmp(
        CmpOp::Eq,
        IntPoly::constant(ExactInt::from_i64(6))
            .mul(IntPoly::var(0))
            .sub(IntPoly::var(1)),
        IntPoly::constant(ExactInt::zero()),
    ));
    let outer_3x_5460 = IntFormula::Atom(IntArithAtom::congr(
        IntPoly::constant(ExactInt::from_i64(3)).mul(IntPoly::var(0)),
        5460,
        ExactInt::zero(),
    ));

    // (a) 3-layer Prev counterexample
    let y_prev_body = IntFormula::Conj(
        Box::new(IntFormula::Prev(
            iv_01_r9.clone(),
            Box::new(IntFormula::Conj(Box::new(eq_2y_sub_x.clone()), Box::new(eq_4y_3x_w.clone()))),
        )),
        Box::new(ge_3y_w.clone()),
    );
    let f_cooper_scale_prev = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(outer_6x_w.clone()),
        Box::new(IntFormula::Conj(
            Box::new(outer_3x_5460.clone()),
            Box::new(IntFormula::ExZ(Box::new(y_prev_body))),
        )),
    )))));
    assert_eq!(
        compile_lia(&f_cooper_scale_prev),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // Matching raw LiaQueryPlan also reports `is_wf() == false` and `lia_query_is_wf == false`.
    let raw_cooper_scale_prev = crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
        crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
            crv_core::lia_compiler::LiaQueryPlan::Conj(
                Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: ConstIntAffineExpr::Sub(
                        Box::new(ConstIntAffineExpr::Smul(
                            ExactInt::from_i64(6),
                            Box::new(ConstIntAffineExpr::Var(0)),
                        )),
                        Box::new(ConstIntAffineExpr::Var(1)),
                    ),
                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                })),
                Box::new(crv_core::lia_compiler::LiaQueryPlan::Conj(
                    Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(
                        ConstIntAtom::Congr {
                            expr: ConstIntAffineExpr::Smul(
                                ExactInt::from_i64(3),
                                Box::new(ConstIntAffineExpr::Var(0)),
                            ),
                            modulus: 5460,
                            rem: ExactInt::zero(),
                        },
                    )),
                    Box::new(crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
                        crv_core::lia_compiler::LiaQueryPlan::Conj(
                            Box::new(crv_core::lia_compiler::LiaQueryPlan::Prev(
                                iv_01_r9,
                                Box::new(crv_core::lia_compiler::LiaQueryPlan::Conj(
                                    Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(
                                        ConstIntAtom::Cmp {
                                            op: CmpOp::Eq,
                                            lhs: ConstIntAffineExpr::Sub(
                                                Box::new(ConstIntAffineExpr::Smul(
                                                    ExactInt::from_i64(2),
                                                    Box::new(ConstIntAffineExpr::Var(0)),
                                                )),
                                                Box::new(ConstIntAffineExpr::Var(1)),
                                            ),
                                            rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                                        },
                                    )),
                                    Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(
                                        ConstIntAtom::Cmp {
                                            op: CmpOp::Eq,
                                            lhs: ConstIntAffineExpr::Sub(
                                                Box::new(ConstIntAffineExpr::Add(
                                                    Box::new(ConstIntAffineExpr::Smul(
                                                        ExactInt::from_i64(4),
                                                        Box::new(ConstIntAffineExpr::Var(0)),
                                                    )),
                                                    Box::new(ConstIntAffineExpr::Smul(
                                                        ExactInt::from_i64(3),
                                                        Box::new(ConstIntAffineExpr::Var(1)),
                                                    )),
                                                )),
                                                Box::new(ConstIntAffineExpr::Var(2)),
                                            ),
                                            rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                                        },
                                    )),
                                )),
                            )),
                            Box::new(crv_core::lia_compiler::LiaQueryPlan::Atom(
                                ConstIntAtom::Cmp {
                                    op: CmpOp::Ge,
                                    lhs: ConstIntAffineExpr::Add(
                                        Box::new(ConstIntAffineExpr::Smul(
                                            ExactInt::from_i64(3),
                                            Box::new(ConstIntAffineExpr::Var(0)),
                                        )),
                                        Box::new(ConstIntAffineExpr::Var(2)),
                                    ),
                                    rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                                },
                            )),
                        ),
                    ))),
                )),
            ),
        )),
    ));
    assert!(!raw_cooper_scale_prev.is_wf());
    assert!(!crv_core::lia_compiler::lia_query_is_wf(
        &LiaExecutableQuery::Affine(raw_cooper_scale_prev)
    ));

    // (b) 3-layer Disj + Rel variant
    let y_disj_rel_body = IntFormula::Disj(
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Rel {
                rel: "R".to_string(),
                args: vec![0],
            }),
            Box::new(IntFormula::Conj(Box::new(eq_2y_sub_x), Box::new(eq_4y_3x_w))),
        )),
        Box::new(ge_3y_w),
    );
    let f_cooper_scale_disj_rel = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(
        IntFormula::Conj(
            Box::new(outer_6x_w),
            Box::new(IntFormula::Conj(
                Box::new(outer_3x_5460),
                Box::new(IntFormula::ExZ(Box::new(y_disj_rel_body))),
            )),
        ),
    ))));
    assert_eq!(
        compile_lia(&f_cooper_scale_disj_rel),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );

    // 10. Round-10 Major #1: K(z) = K(z) with K(z) = i128::MAX*z + z and 2*(i128::MAX*z)
    //     cancels in BigInt before checking |c| <= i128::MAX both in `is_wf` and `eval_local`/`instantiate`.
    let k_z_expr = ConstIntAffineExpr::Add(
        Box::new(ConstIntAffineExpr::Smul(
            ExactInt::from_i128(i128::MAX),
            Box::new(ConstIntAffineExpr::Var(0)),
        )),
        Box::new(ConstIntAffineExpr::Var(0)),
    );
    let double_max_expr = ConstIntAffineExpr::Smul(
        ExactInt::from_i64(2),
        Box::new(ConstIntAffineExpr::Smul(
            ExactInt::from_i128(i128::MAX),
            Box::new(ConstIntAffineExpr::Var(0)),
        )),
    );
    for expr in [k_z_expr, double_max_expr] {
        let raw_plan = crv_core::lia_compiler::LiaQueryPlan::Project(Box::new(
            crv_core::lia_compiler::LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                op: CmpOp::Eq,
                lhs: expr.clone(),
                rhs: expr,
            }),
        ));
        assert!(raw_plan.is_wf());
        assert!(crv_core::lia_compiler::lia_query_is_wf(
            &LiaExecutableQuery::Affine(raw_plan.clone())
        ));
        assert_eq!(raw_plan.eval_local(&trace_01, 0, &[]).map(|(b, _)| b), Ok(true));
    }

    // Also via `compile_lia` when guarded by `Prev`:
    let k_z_poly = IntPoly::constant(ExactInt::from_i128(i128::MAX))
        .mul(IntPoly::var(0))
        .add(IntPoly::var(0));
    let k_z_formula = IntFormula::ExZ(Box::new(IntFormula::Prev(
        Interval::closed(ExactRat::zero(), ExactRat::from_i64(1)),
        Box::new(IntFormula::Atom(IntArithAtom::cmp(
            CmpOp::Eq,
            k_z_poly.clone(),
            k_z_poly,
        ))),
    )));
    let k_z_plan = compile_lia(&k_z_formula).unwrap();
    assert_eq!(try_eval_lia_plan(&k_z_plan, &trace_01, 1, &[]), Ok(true));
    assert!(eval_lia_plan(&k_z_plan, &trace_01, 1, &[]));

    // 11. Round-10 Minor #5: 2048-deep `Add(1, ... + x)` inside 2048 left-nested `∨ false`
    //     completes strictly linearly without quadratic `try_eval_const` walks.
    let mut deep_add_expr = ConstIntAffineExpr::Var(1);
    for _ in 0..2048 {
        deep_add_expr = ConstIntAffineExpr::Add(
            Box::new(ConstIntAffineExpr::Const(ExactInt::one())),
            Box::new(deep_add_expr),
        );
    }
    let deep_atom_ge0 = QFIntFormula::Atom(ConstIntAtom::Cmp {
        op: CmpOp::Ge,
        lhs: deep_add_expr,
        rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
    });
    let qf_false_atom = QFIntFormula::Atom(ConstIntAtom::Cmp {
        op: CmpOp::Lt,
        lhs: ConstIntAffineExpr::Var(0),
        rhs: ConstIntAffineExpr::Var(0),
    });
    let mut deep_disj = deep_atom_ge0;
    for _ in 0..2048 {
        deep_disj = QFIntFormula::Disj(Box::new(deep_disj), Box::new(qf_false_atom.clone()));
    }
    let deep_conj = QFIntFormula::Conj(
        Box::new(QFIntFormula::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Eq,
            lhs: ConstIntAffineExpr::Var(0),
            rhs: ConstIntAffineExpr::Var(1),
        })),
        Box::new(deep_disj),
    );
    let deep_elim = deep_conj.symbolic_elim_1().unwrap();
    assert_eq!(deep_elim.eval_int(&[ExactInt::from_i64(-2048)]), Some(true));
    assert_eq!(deep_elim.eval_int(&[ExactInt::from_i64(-2049)]), Some(false));

    // 12. instantiate_int_rel pre-folds constant equality atoms and `qf_neg_folded`.
    let mut rel_snap = IntSnapshot::new();
    rel_snap.insert("R", vec![vec![ExactInt::from_i64(3)]]);
    let rel_trace = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![rel_snap], 0).unwrap();
    let const_3_expr = ConstIntAffineExpr::Add(
        Box::new(ConstIntAffineExpr::Const(ExactInt::one())),
        Box::new(ConstIntAffineExpr::Const(ExactInt::from_i64(2))),
    );
    let inst_pos_true = crv_core::instantiate_int_rel(&rel_trace, 0, true, "R", &[const_3_expr.clone()]);
    assert_eq!(inst_pos_true.as_const_bool_shallow(), Some(true));
    let inst_neg_empty = crv_core::instantiate_int_rel(&rel_trace, 0, false, "Missing", &[const_3_expr]);
    assert_eq!(inst_neg_empty.as_const_bool_shallow(), Some(true));
}

#[test]
fn lia_deep_ast_32768_on_2mib_stack() {
    use crv_core::lia_compiler::{LiaQueryPlan, lia_query_is_wf};

    let handle = std::thread::Builder::new()
        .name("lia_deep_32768".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const DEPTH: usize = 32_768;
            let trace = IntIndexedTrace::try_new(
                vec![ExactRat::zero()],
                vec![IntSnapshot::default()],
                0,
            )
            .unwrap();

            // 1. Direct LiaQueryPlan
            let mut lqp = LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                op: CmpOp::Eq,
                lhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
            });
            for _ in 0..DEPTH {
                lqp = LiaQueryPlan::Neg(Box::new(lqp));
            }
            let lqp_cloned = lqp.clone();
            assert!(lqp_cloned.is_wf());
            assert_eq!(lqp_cloned.eval_local(&trace, 0, &[]).map(|x| x.0), Ok(true));
            drop(lqp_cloned);
            drop(lqp);

            // 2. Direct LiaExecutableQuery
            let mut leq = LiaExecutableQuery::Affine(LiaQueryPlan::Atom(ConstIntAtom::Cmp {
                op: CmpOp::Eq,
                lhs: ConstIntAffineExpr::Const(ExactInt::zero()),
                rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
            }));
            for _ in 0..DEPTH {
                leq = LiaExecutableQuery::Neg(Box::new(leq));
            }
            let leq_cloned = leq.clone();
            assert!(lia_query_is_wf(&leq_cloned));
            drop(leq_cloned);
            drop(leq);

            // 3. Full IntFormula -> compile_lia -> try_eval_lia_plan -> drop
            let mut inf = IntFormula::Atom(IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::Const(ExactInt::zero()),
                rhs: IntPoly::Const(ExactInt::zero()),
            });
            for _ in 0..DEPTH {
                inf = IntFormula::Neg(Box::new(inf));
            }
            let inf_cloned = inf.clone();
            let plan = compile_lia(&inf_cloned).expect("compile_lia 32768");
            let plan_cloned = plan.clone();
            assert!(plan_cloned.is_wf());
            assert_eq!(try_eval_lia_plan(&plan_cloned, &trace, 0, &[]), Ok(true));
            assert_eq!(
                crv_core::classify_lia_online(&inf_cloned),
                crv_core::OnlineLiaClass::PropSinceZeroIn
            );
            drop(plan_cloned);
            drop(plan);
            drop(inf_cloned);
            drop(inf);

            // 4. Parametric non-affine fallback inside deep Neg^32768: ∃z. z * y = 0 (at y=1 -> true)
            let mut inf_param = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::Mul(Box::new(IntPoly::Var(0)), Box::new(IntPoly::Var(1))),
                rhs: IntPoly::Const(ExactInt::zero()),
            })));
            for _ in 0..DEPTH {
                inf_param = IntFormula::Neg(Box::new(inf_param));
            }
            let param_plan = compile_lia(&inf_param).expect("compile_lia parametric 32768");
            assert_eq!(
                try_eval_lia_plan(&param_plan, &trace, 0, &[ExactInt::one()]),
                Ok(true)
            );
            drop(param_plan);

            // 5. Deep IntPoly::Add^32768 inside IntFormula -> compile_lia -> try_eval_lia_plan -> drop
            let mut deep_int_poly = IntPoly::Const(ExactInt::zero());
            for _ in 0..DEPTH {
                deep_int_poly = IntPoly::Add(
                    Box::new(IntPoly::Const(ExactInt::zero())),
                    Box::new(deep_int_poly),
                );
            }
            let deep_poly_inf = IntFormula::Atom(IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: deep_int_poly,
                rhs: IntPoly::Const(ExactInt::zero()),
            });
            let deep_poly_plan = compile_lia(&deep_poly_inf).expect("compile_lia Add^32768");
            assert!(deep_poly_plan.is_wf());
            assert_eq!(try_eval_lia_plan(&deep_poly_plan, &trace, 0, &[]), Ok(true));
            drop(deep_poly_plan);
            drop(deep_poly_inf);

            // 6. Deep nested symbolic_elim_1_norm: F_0 = (x = 0), F_{k+1} = ((y = 0 ∧ F_k) ∨ x = 1)
            // inside ∃y.∃x.(true Since_[0,0] F_k) for k = 2048 and k = 8192.
            for &depth_k in &[2048usize, 8192usize] {
                let mut f_k = IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Eq,
                    IntPoly::var(0),
                    IntPoly::constant(ExactInt::zero()),
                ));
                let y_eq_0 = IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Eq,
                    IntPoly::var(1),
                    IntPoly::constant(ExactInt::zero()),
                ));
                let x_eq_1 = IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Eq,
                    IntPoly::var(0),
                    IntPoly::constant(ExactInt::one()),
                ));
                for _ in 0..depth_k {
                    f_k = IntFormula::Disj(
                        Box::new(IntFormula::Conj(Box::new(y_eq_0.clone()), Box::new(f_k))),
                        Box::new(x_eq_1.clone()),
                    );
                }
                let true_lit = IntFormula::Atom(IntArithAtom::cmp(
                    CmpOp::Eq,
                    IntPoly::constant(ExactInt::zero()),
                    IntPoly::constant(ExactInt::zero()),
                ));
                let since_f = IntFormula::Since(
                    Interval::closed(ExactRat::zero(), ExactRat::zero()),
                    Box::new(true_lit),
                    Box::new(f_k),
                );
                let ex_nested = IntFormula::ExZ(Box::new(IntFormula::ExZ(Box::new(since_f))));
                let nested_plan = compile_lia(&ex_nested).expect("compile_lia nested F_k");
                assert!(nested_plan.is_wf());
                assert_eq!(
                    try_eval_lia_plan(&nested_plan, &trace, 0, &[]),
                    Ok(true),
                    "expected true for k = {depth_k}"
                );
                drop(nested_plan);
                drop(ex_nested);
            }

            // 7. Deep online classifier classification on Neg^32768
            assert_eq!(
                crv_core::classify_lia_online(&inf_param),
                crv_core::OnlineLiaClass::GeneralFallback
            );
            drop(inf_param);

            // 8. Round-13 Minor #1: iterative `core::fmt::Debug` for all LIA recursive ASTs on 2 MiB stack
            // + shallow derived-format equivalence checks (specifically Neg^32768(Prev_[0,0](0 = 0))).
            let zero_rat = ExactRat::zero();
            let zero_int = ExactInt::zero();
            let zero_iv = Interval::closed(zero_rat.clone(), zero_rat);
            let zero_atom_int = IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::Const(zero_int.clone()),
                rhs: IntPoly::Const(zero_int.clone()),
            };
            let shallow_inf = IntFormula::Neg(Box::new(IntFormula::Prev(
                zero_iv.clone(),
                Box::new(IntFormula::Atom(zero_atom_int.clone())),
            )));
            assert_eq!(
                format!("{shallow_inf:?}"),
                format!("Neg(Prev({zero_iv:?}, Atom({zero_atom_int:?})))")
            );
            let mut deep_inf_prev = IntFormula::Prev(
                zero_iv.clone(),
                Box::new(IntFormula::Atom(zero_atom_int)),
            );
            for _ in 0..DEPTH {
                deep_inf_prev = IntFormula::Neg(Box::new(deep_inf_prev));
            }
            let s_deep_inf = format!("{deep_inf_prev:?}");
            assert!(s_deep_inf.starts_with("Neg(Neg("));
            drop(deep_inf_prev);

            let shallow_ip = IntPoly::Sub(Box::new(IntPoly::Var(0)), Box::new(IntPoly::Const(zero_int.clone())));
            assert_eq!(
                format!("{shallow_ip:?}"),
                format!("Sub(Var(0), Const({zero_int:?}))")
            );
            let mut deep_ip = IntPoly::Var(0);
            for _ in 0..DEPTH {
                deep_ip = IntPoly::Add(Box::new(IntPoly::Const(zero_int.clone())), Box::new(deep_ip));
            }
            let s_deep_ip = format!("{deep_ip:?}");
            assert!(s_deep_ip.starts_with("Add(Const("));
            drop(deep_ip);

            let zero_cia = ConstIntAtom::Cmp {
                op: CmpOp::Eq,
                lhs: ConstIntAffineExpr::Const(zero_int.clone()),
                rhs: ConstIntAffineExpr::Const(zero_int),
            };
            let mut deep_qfi = QFIntFormula::Atom(zero_cia.clone());
            let shallow_qfi = QFIntFormula::Conj(
                Box::new(deep_qfi.clone()),
                Box::new(QFIntFormula::Neg(Box::new(deep_qfi.clone()))),
            );
            assert_eq!(
                format!("{shallow_qfi:?}"),
                format!("Conj({deep_qfi:?}, Neg({deep_qfi:?}))")
            );
            for _ in 0..DEPTH {
                deep_qfi = QFIntFormula::Neg(Box::new(deep_qfi));
            }
            let s_deep_qfi = format!("{deep_qfi:?}");
            assert!(s_deep_qfi.starts_with("Neg(Neg("));
            drop(deep_qfi);

            let shallow_lqp = LiaQueryPlan::Prev(zero_iv.clone(), Box::new(LiaQueryPlan::Atom(zero_cia.clone())));
            assert_eq!(
                format!("{shallow_lqp:?}"),
                format!("Prev({zero_iv:?}, Atom({zero_cia:?}))")
            );
            let mut deep_lqp = LiaQueryPlan::Atom(zero_cia);
            for _ in 0..DEPTH {
                deep_lqp = LiaQueryPlan::Neg(Box::new(deep_lqp));
            }
            let s_deep_lqp = format!("{deep_lqp:?}");
            assert!(s_deep_lqp.starts_with("Neg(Neg("));
            drop(deep_lqp);

            let mut deep_bl = BoolLIA::Guard(true);
            let shallow_bl = BoolLIA::Disj(
                Box::new(BoolLIA::Guard(false)),
                Box::new(BoolLIA::Neg(Box::new(deep_bl.clone()))),
            );
            assert_eq!(
                format!("{shallow_bl:?}"),
                "Disj(Guard(false), Neg(Guard(true)))"
            );
            for _ in 0..DEPTH {
                deep_bl = BoolLIA::Neg(Box::new(deep_bl));
            }
            let s_deep_bl = format!("{deep_bl:?}");
            assert!(s_deep_bl.starts_with("Neg(Neg("));
            drop(deep_bl);
        })
        .expect("spawn lia_deep_32768 thread");
    handle.join().expect("lia_deep_32768 thread panicked");
}

#[test]
fn lia_eval_local_rejects_malformed_plan_and_oob_anchor() {
    use crv_core::lia_compiler::{ConstIntAffineExpr, ConstIntAtom, LiaQueryPlan};

    let valid_trace = IntIndexedTrace::try_new(
        vec![ExactRat::zero()],
        vec![IntSnapshot::default()],
        0,
    )
    .unwrap();
    let valid_plan = LiaQueryPlan::Tp(0);
    assert_eq!(
        valid_plan.eval_local(&valid_trace, 0, &[]),
        Err(LiaCompileError::MalformedInterval)
    );
    assert_eq!(
        valid_plan
            .eval_local(&valid_trace, 0, &[ExactInt::zero()])
            .map(|x| x.0),
        Ok(true)
    );
    assert_eq!(
        valid_plan.eval_local(&valid_trace, 1, &[ExactInt::zero()]),
        Err(LiaCompileError::MalformedInterval)
    );
    assert_eq!(
        valid_plan.eval_local(&valid_trace, usize::MAX, &[ExactInt::zero()]),
        Err(LiaCompileError::MalformedInterval)
    );

    let bad_iv = Interval {
        left: ExactRat::Small { num: 1, den: 0 },
        left_open: false,
        right: RightBound::Finite(ExactRat::zero()),
        right_open: false,
    };
    let zero_iv = Interval::closed(ExactRat::zero(), ExactRat::zero());
    let bad_congr = ConstIntAtom::Congr {
        expr: ConstIntAffineExpr::Var(0),
        rem: ExactInt::zero(),
        modulus: 0,
    };
    let ok_atom = LiaQueryPlan::Atom(ConstIntAtom::Cmp {
        op: CmpOp::Eq,
        lhs: ConstIntAffineExpr::Const(ExactInt::zero()),
        rhs: ConstIntAffineExpr::Const(ExactInt::zero()),
    });

    let dead_bad_iv = LiaQueryPlan::Prev(bad_iv, Box::new(ok_atom));
    let direct_bad_mod = LiaQueryPlan::Atom(bad_congr.clone());
    let dead_bad_mod = LiaQueryPlan::Prev(zero_iv.clone(), Box::new(direct_bad_mod.clone()));
    let dead_overflow_project = LiaQueryPlan::Prev(
        zero_iv,
        Box::new(LiaQueryPlan::Project(Box::new(LiaQueryPlan::Project(
            Box::new(LiaQueryPlan::Neg(Box::new(LiaQueryPlan::Atom(
                ConstIntAtom::Cmp {
                    op: CmpOp::Eq,
                    lhs: ConstIntAffineExpr::Smul(
                        ExactInt::from_i64(16385),
                        Box::new(ConstIntAffineExpr::Var(0)),
                    ),
                    rhs: ConstIntAffineExpr::Var(1),
                },
            )))),
        )))),
    );

    assert!(!dead_bad_iv.is_wf());
    assert!(!direct_bad_mod.is_wf());
    assert!(!dead_bad_mod.is_wf());
    assert!(!dead_overflow_project.is_wf());

    assert_eq!(
        dead_bad_iv.eval_local(&valid_trace, 0, &[]),
        Err(LiaCompileError::MalformedInterval)
    );
    assert_eq!(
        direct_bad_mod.eval_local(&valid_trace, 0, &[]),
        Err(LiaCompileError::InvalidModulus)
    );
    assert_eq!(
        dead_bad_mod.eval_local(&valid_trace, 0, &[]),
        Err(LiaCompileError::InvalidModulus)
    );
    assert_eq!(
        dead_overflow_project.eval_local(&valid_trace, 0, &[]),
        Err(LiaCompileError::ModulusPeriodOverflow)
    );
}

#[test]
fn lia_strict_env_bounds_reject_short_env_without_zero_ext() {
    use crv_core::lia_compiler::LiaQueryPlan;
    use crv_core::LiaHellyMonitorSpec;

    let z = ExactInt::zero();
    let o = ExactInt::one();
    let snap = IntSnapshot::default();
    let trace = IntIndexedTrace::try_new(vec![ExactRat::zero()], vec![snap.clone()], 0).unwrap();

    // 1. IntPoly & IntArithAtom (including 0 * Var(1))
    let ip_v1 = IntPoly::Var(1);
    let ip_zero_v1 = IntPoly::Mul(Box::new(IntPoly::Const(z.clone())), Box::new(IntPoly::Var(1)));
    assert_eq!(ip_v1.eval_int(&[]), None);
    assert_eq!(ip_v1.eval_int(std::slice::from_ref(&z)), None);
    assert_eq!(ip_v1.eval_int(&[z.clone(), o.clone()]), Some(o.clone()));
    assert_eq!(ip_zero_v1.eval_int(&[]), None);
    assert_eq!(ip_zero_v1.eval_int(&[z.clone(), o.clone()]), Some(z.clone()));

    let ia_zero_v1 = IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: ip_zero_v1.clone(),
        rhs: IntPoly::Const(z.clone()),
    };
    assert_eq!(ia_zero_v1.eval_int(&[]), None);
    assert_eq!(ia_zero_v1.eval_int(&[z.clone(), z.clone()]), Some(true));

    // 2. ConstIntAffineExpr, ConstIntAtom, QFIntFormula (eval_int & linearize)
    let ciae_v1 = ConstIntAffineExpr::Var(1);
    let ciae_zero_v1 = ConstIntAffineExpr::Smul(z.clone(), Box::new(ConstIntAffineExpr::Var(1)));
    assert_eq!(ciae_v1.eval_int(&[]), None);
    assert_eq!(ciae_zero_v1.eval_int(&[]), None);
    assert_eq!(ciae_zero_v1.eval_int(&[z.clone(), o.clone()]), Some(z.clone()));

    let cia_v1 = ConstIntAtom::Cmp {
        op: CmpOp::Eq,
        lhs: ciae_v1,
        rhs: ConstIntAffineExpr::Const(z.clone()),
    };
    assert_eq!(cia_v1.eval_int(&[]), None);
    assert_eq!(cia_v1.linearize(&[]), None);
    assert!(cia_v1.linearize(std::slice::from_ref(&z)).is_some());

    let qfi_disj_dead = QFIntFormula::Disj(
        Box::new(QFIntFormula::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Eq,
            lhs: ConstIntAffineExpr::Const(z.clone()),
            rhs: ConstIntAffineExpr::Const(z.clone()),
        })),
        Box::new(QFIntFormula::Atom(cia_v1)),
    );
    assert_eq!(qfi_disj_dead.eval_int(&[]), None);
    assert_eq!(qfi_disj_dead.linearize(&[]), None);
    assert!(qfi_disj_dead.linearize(std::slice::from_ref(&z)).is_some());
    assert_eq!(qfi_disj_dead.eval_int(&[z.clone(), z.clone()]), Some(true));

    // 3. ParametricLiaAtom & ParametricLiaMatrix
    let pla = ParametricLiaAtom::Cmp {
        slope: Some(IntPoly::Const(o.clone())),
        bound: IntPoly::Var(0),
        op: CmpOp::Eq,
    };
    let plm = ParametricLiaMatrix::Conj(
        Box::new(ParametricLiaMatrix::Atom(ParametricLiaAtom::Cmp {
            slope: None,
            bound: IntPoly::Const(z.clone()),
            op: CmpOp::Ne,
        })),
        Box::new(ParametricLiaMatrix::Atom(pla.clone())),
    );
    assert_eq!(pla.instantiate(&[]), None);
    assert_eq!(plm.instantiate(&[]), None);
    assert!(plm.instantiate(std::slice::from_ref(&z)).is_some());

    // 4. compile_lia: Disj tautology, Prev at i=0, ExZ eliminating z with outer var, Tp(1)
    let inf_true = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::Const(z.clone()),
        rhs: IntPoly::Const(z.clone()),
    });
    let inf_v1 = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::Var(1),
        rhs: IntPoly::Const(z.clone()),
    });
    let inf_disj_taut = IntFormula::Disj(Box::new(inf_true), Box::new(inf_v1.clone()));
    let plan_taut = compile_lia(&inf_disj_taut).unwrap();
    assert_eq!(try_eval_lia_plan(&plan_taut, &trace, 0, &[]), Err(LiaEvalError::MalformedEnv));
    assert_eq!(try_eval_lia_plan(&plan_taut, &trace, 0, &[z.clone(), o.clone()]), Ok(true));

    let zero_iv = Interval::closed(ExactRat::zero(), ExactRat::zero());
    let inf_prev_dead = IntFormula::Prev(zero_iv.clone(), Box::new(inf_v1));
    let plan_prev = compile_lia(&inf_prev_dead).unwrap();
    assert_eq!(try_eval_lia_plan(&plan_prev, &trace, 0, &[]), Err(LiaEvalError::MalformedEnv));
    assert!(LiaQueryPlan::Prev(
        zero_iv.clone(),
        Box::new(LiaQueryPlan::Atom(ConstIntAtom::Cmp {
            op: CmpOp::Eq,
            lhs: ConstIntAffineExpr::Var(1),
            rhs: ConstIntAffineExpr::Const(z.clone()),
        })),
    )
    .eval_local(&trace, 0, &[])
    .is_err());

    let inf_ex_taut = IntFormula::ExZ(Box::new(IntFormula::Disj(
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::Var(0),
            rhs: IntPoly::Var(0),
        })),
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::Var(1),
            rhs: IntPoly::Const(z.clone()),
        })),
    )));
    let plan_ex_taut = compile_lia(&inf_ex_taut).unwrap();
    assert_eq!(try_eval_lia_plan(&plan_ex_taut, &trace, 0, &[]), Err(LiaEvalError::MalformedEnv));
    assert_eq!(try_eval_lia_plan(&plan_ex_taut, &trace, 0, std::slice::from_ref(&o)), Ok(true));

    let inf_tp1 = IntFormula::Tp(1);
    let plan_tp1 = compile_lia(&inf_tp1).unwrap();
    assert_eq!(try_eval_lia_plan(&plan_tp1, &trace, 0, &[]), Err(LiaEvalError::MalformedEnv));
    assert_eq!(try_eval_lia_plan(&plan_tp1, &trace, 0, &[z.clone(), z.clone()]), Ok(true));

    // 5. LiaHellyMonitorSpec rejects short env even on 0 * Var(1) == 0
    let lia_helly_inf = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
            zero_iv,
            Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                op: CmpOp::Eq,
                lhs: IntPoly::Var(0),
                rhs: IntPoly::Const(z.clone()),
            })),
        )))),
        Box::new(IntFormula::Atom(ia_zero_v1)),
    )));
    let lia_helly = LiaHellyMonitorSpec::extract(&lia_helly_inf).expect("extract lia helly");
    assert_eq!(lia_helly.eval_event(&snap, &[]), None);
    assert!(lia_helly.eval_event(&snap, &[z.clone()]).is_some());

    // 6. Round-14 Minor m5 & m6 regressions (LIA):
    // ExZ(0*Var(1)=0), ExZ(Var(1)-Var(1)=0), (0*Var(0)=0)\/(0=0), (0*Var(0)<0)/\(0<0) keep min_env_len == 1.
    let zero_i = ExactInt::zero();
    let one_i = ExactInt::one();
    let ex_zero_mul = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::Mul(Box::new(IntPoly::Const(zero_i.clone())), Box::new(IntPoly::Var(1))),
        rhs: IntPoly::Const(zero_i.clone()),
    })));
    let ex_cancel = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::Sub(Box::new(IntPoly::Var(1)), Box::new(IntPoly::Var(1))),
        rhs: IntPoly::Const(zero_i.clone()),
    })));
    let plan_ex_zero_mul = compile_lia(&ex_zero_mul).unwrap();
    let plan_ex_cancel = compile_lia(&ex_cancel).unwrap();
    assert_eq!(plan_ex_zero_mul.body().min_env_len(), 1);
    assert_eq!(plan_ex_cancel.body().min_env_len(), 1);
    assert_eq!(try_eval_lia_plan(&plan_ex_zero_mul, &trace, 0, &[]), Err(LiaEvalError::MalformedEnv));
    assert_eq!(try_eval_lia_plan(&plan_ex_cancel, &trace, 0, &[]), Err(LiaEvalError::MalformedEnv));
    assert_eq!(try_eval_lia_plan(&plan_ex_zero_mul, &trace, 0, std::slice::from_ref(&one_i)), Ok(true));
    assert_eq!(try_eval_lia_plan(&plan_ex_cancel, &trace, 0, std::slice::from_ref(&one_i)), Ok(true));

    let inf_disj_m5 = IntFormula::Disj(
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::Mul(Box::new(IntPoly::Const(zero_i.clone())), Box::new(IntPoly::Var(0))),
            rhs: IntPoly::Const(zero_i.clone()),
        })),
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Eq,
            lhs: IntPoly::Const(zero_i.clone()),
            rhs: IntPoly::Const(zero_i.clone()),
        })),
    );
    let inf_conj_m5 = IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Lt,
            lhs: IntPoly::Mul(Box::new(IntPoly::Const(zero_i.clone())), Box::new(IntPoly::Var(0))),
            rhs: IntPoly::Const(zero_i.clone()),
        })),
        Box::new(IntFormula::Atom(IntArithAtom::Cmp {
            op: CmpOp::Lt,
            lhs: IntPoly::Const(zero_i.clone()),
            rhs: IntPoly::Const(zero_i.clone()),
        })),
    );
    let plan_disj_m5 = compile_lia(&inf_disj_m5).unwrap();
    let plan_conj_m5 = compile_lia(&inf_conj_m5).unwrap();
    assert_eq!(plan_disj_m5.body().min_env_len(), 1);
    assert_eq!(plan_conj_m5.body().min_env_len(), 1);
    assert_eq!(try_eval_lia_plan(&plan_disj_m5, &trace, 0, &[]), Err(LiaEvalError::MalformedEnv));
    assert_eq!(try_eval_lia_plan(&plan_conj_m5, &trace, 0, &[]), Err(LiaEvalError::MalformedEnv));

    // m6: u128 depth arithmetic at Var(usize::MAX), base_depth = usize::MAX matches Tp(usize::MAX).
    let inf_var_max = IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::Var(usize::MAX),
        rhs: IntPoly::Const(zero_i.clone()),
    });
    assert_eq!(inf_var_max.min_env_len_at(usize::MAX), 1);
    assert_eq!(IntFormula::Tp(usize::MAX).min_env_len_at(usize::MAX), 1);
    let ex_zero_var_max = IntFormula::ExZ(Box::new(IntFormula::Atom(IntArithAtom::Cmp {
        op: CmpOp::Eq,
        lhs: IntPoly::Mul(Box::new(IntPoly::Const(zero_i.clone())), Box::new(IntPoly::Var(usize::MAX))),
        rhs: IntPoly::Const(zero_i),
    })));
    let plan_ex_zero_max = compile_lia(&ex_zero_var_max).unwrap();
    assert_eq!(plan_ex_zero_max.body().min_env_len(), ex_zero_var_max.min_env_len());
    assert_eq!(plan_ex_zero_max.body().min_env_len(), usize::MAX);
}

#[test]
fn lia_batch_trace_eval_equiv_rejections_and_8000_steps() {
    use crv_core::try_eval_lia_plan_trace;

    // 1. Binary-search IntIndexedTrace::slice_trace boundary checks including duplicate timestamps.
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
        let mut s = IntSnapshot::new();
        if k % 2 == 0 {
            s.insert("P", vec![vec![ExactInt::from_i64(k as i64)]]);
        }
        if k >= 2 {
            s.insert("Q", vec![vec![ExactInt::from_i64((k * 2) as i64)]]);
        }
        snaps_dup.push(s);
    }
    let trace_dup = IntIndexedTrace::try_new(ts_dup, snaps_dup, 10).unwrap();
    let (w0, l0) = trace_dup.slice_trace(2, &ExactRat::zero(), &ExactRat::zero());
    assert_eq!(w0.ts().len(), 3);
    assert_eq!(w0.base_idx(), 11);
    assert_eq!(l0, 1);

    // 2. Full-trace equivalence against per-anchor try_eval_lia_plan on two-sided + ExZ + Congr + Tp policy.
    let policy_dup = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Atom(IntArithAtom::Congr {
            expr: IntPoly::Var(0),
            modulus: 2,
            rem: ExactInt::zero(),
        })),
        Box::new(IntFormula::Conj(
            Box::new(IntFormula::Since(
                Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(5)),
                Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                    op: CmpOp::Ge,
                    lhs: IntPoly::Var(0),
                    rhs: IntPoly::Const(ExactInt::zero()),
                })),
                Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                    Box::new(IntFormula::Rel {
                        rel: "P".to_string(),
                        args: vec![0],
                    }),
                    Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                        op: CmpOp::Le,
                        lhs: IntPoly::Var(0),
                        rhs: IntPoly::Var(1),
                    })),
                )))),
            )),
            Box::new(IntFormula::Until(
                Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(4)),
                Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                    op: CmpOp::Le,
                    lhs: IntPoly::Var(0),
                    rhs: IntPoly::Var(1),
                })),
                Box::new(IntFormula::ExAdom(Box::new(IntFormula::Conj(
                    Box::new(IntFormula::Rel {
                        rel: "Q".to_string(),
                        args: vec![0],
                    }),
                    Box::new(IntFormula::Atom(IntArithAtom::Cmp {
                        op: CmpOp::Ge,
                        lhs: IntPoly::Var(0),
                        rhs: IntPoly::Var(2),
                    })),
                )))),
            )),
        )),
    )));
    let plan_dup = compile_lia(&policy_dup).unwrap();
    let env_dup = vec![ExactInt::from_i64(4)];
    let batch_dup = try_eval_lia_plan_trace(&plan_dup, &trace_dup, &env_dup).unwrap();
    assert_eq!(batch_dup.len(), trace_dup.ts().len());
    for anchor in 0..trace_dup.ts().len() {
        assert_eq!(
            Ok(batch_dup[anchor]),
            try_eval_lia_plan(&plan_dup, &trace_dup, anchor, &env_dup),
            "mismatch at LIA anchor {anchor}"
        );
    }
    assert_eq!(
        try_eval_lia_plan_trace(&plan_dup, &trace_dup, &[]),
        Err(LiaEvalError::MalformedEnv)
    );

    // 3. 8,000-step trace batch evaluation (two-sided bounded LIA temporal policy).
    const N: usize = 8_000;
    let mut ts_big = Vec::with_capacity(N);
    let mut snaps_big = Vec::with_capacity(N);
    for k in 0..N {
        ts_big.push(ExactRat::from_i64(k as i64));
        let mut s = IntSnapshot::new();
        if k % 3 == 0 {
            s.insert("P", vec![vec![ExactInt::from_i64(1)]]);
        }
        if k % 5 == 0 {
            s.insert("Q", vec![vec![ExactInt::from_i64(4)]]);
        }
        snaps_big.push(s);
    }
    let trace_big = IntIndexedTrace::try_new(ts_big, snaps_big, 0).unwrap();
    let policy_big = IntFormula::Conj(
        Box::new(IntFormula::Once(
            Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(4)),
            Box::new(IntFormula::Rel {
                rel: "P".to_string(),
                args: vec![0],
            }),
        )),
        Box::new(IntFormula::Eventually(
            Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(4)),
            Box::new(IntFormula::ExZ(Box::new(IntFormula::Conj(
                Box::new(IntFormula::Atom(IntArithAtom::Congr {
                    expr: IntPoly::Var(0),
                    modulus: 2,
                    rem: ExactInt::zero(),
                })),
                Box::new(IntFormula::Rel {
                    rel: "Q".to_string(),
                    args: vec![0],
                }),
            )))),
        )),
    );
    let plan_big = compile_lia(&policy_big).unwrap();
    let env_big = vec![ExactInt::from_i64(1)];
    let batch_big = try_eval_lia_plan_trace(&plan_big, &trace_big, &env_big).unwrap();
    assert_eq!(batch_big.len(), N);
    for &probe in &[0usize, 1, 2, 100, 3999, 7998, 7999] {
        assert_eq!(
            Ok(batch_big[probe]),
            try_eval_lia_plan(&plan_big, &trace_big, probe, &env_big),
            "8000-step LIA probe mismatch at {probe}"
        );
    }
}
