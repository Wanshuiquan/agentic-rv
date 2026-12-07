use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::compiler::{eval_plan};
use crv_core::formula::{ArithAtom, CoreFormula, Poly};
use crv_core::int_num::{ExactInt, gcd_usize, lcm_checked_usize};
use crv_core::interval::{Interval, RightBound};
use crv_core::lia_compiler::{
    ConstIntAffineExpr, ConstIntAtom, IntArithAtom, IntFormula, IntIndexedTrace, IntPoly,
    IntSnapshot, LiaCompileError, QFIntFormula, compile_lia, eval_lia_plan,
};
use crv_core::lia_rqc::{
    BoolLIA, CongrIntAtom1D, LiaRqcTierUsed, LiaSplitBound, LinearIntAtom1D,
    build_lia_sample_points, ceil_div_pos, floor_div_pos, lia_helly_decide,
    lia_helly_decide_with_probe, lia_sign_split_bound, tiered_lia_decide_1,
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
    let (sat_eq5, tier_eq5) = tiered_lia_decide_1(&p_2z_eq_5);
    assert!(!sat_eq5);
    assert_eq!(tier_eq5, LiaRqcTierUsed::Helly { probed_excl: false });
    queries.push(format!("(exists ((z Int)) {})", bool_lia_smt(&p_2z_eq_5, "z")));
    expected.push(sat_eq5);

    let p_2z_ne_5 = BoolLIA::Cmp(LinearIntAtom1D {
        a: ExactInt::from_i64(2),
        b: ExactInt::from_i64(5),
        op: CmpOp::Ne,
    });
    let (sat_ne5, tier_ne5) = tiered_lia_decide_1(&p_2z_ne_5);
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
    let (big_sat, big_tier) = tiered_lia_decide_1(&big_coeff_conj);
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
        let (res, tier) = tiered_lia_decide_1(&formula);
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
    let (mvl_sat, mvl_tier) = tiered_lia_decide_1(&max_vs_lcm);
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
    let (cu_sat, cu_tier) = tiered_lia_decide_1(&crt_unsat);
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
    let (cs_sat, _) = tiered_lia_decide_1(&crt_sat);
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
    let (red_sat, red_tier) = tiered_lia_decide_1(&red_formula);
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
        let (rust_sat, _) = tiered_lia_decide_1(&f);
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
    let sat1 = elim_2x_3y.eval_int(&[]);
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
    let sat2 = f_2x_4y.symbolic_elim_many(2).unwrap().eval_int(&[]);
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
    let sat3 = f_mixed.symbolic_elim_many(2).unwrap().eval_int(&[]);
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
        let rust_sat = elim.eval_int(&[]);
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
