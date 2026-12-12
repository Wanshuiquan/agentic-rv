#![forbid(unsafe_code)]

use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::compiler::CompileError;
use crv_core::nra_compiler::NraEvalError;
use crv_core::nra_interval_filter::{
    DEFAULT_NRA_FILTER_GRID_CELLS, NraFilterVerdict, filter_bool_nra_software, tail_sign_at_inf,
};
use crv_core::nra_rqc::{BoolNRA, UniPolyRat, nra_decide_1};
use crv_core::num::ExactRat;
use crv_core::rqc::CmpOp;
use crv_cuda::backend::{CpuSimBackend, ExecutionTarget};
use crv_cuda::marshal::MarshalError;
use crv_cuda::nra_filter::{
    GpuNraFilterBackend, NraFilterStats, decide_nra_batch_with_filter, marshal_nra_filter_batch,
};
use crv_cuda::types::{CudaFallbackReason, CudaInputError};
use num_bigint::BigInt;
use num_rational::BigRational;

struct Lcg(u64);

impl Lcg {
    fn next_u32(&mut self) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 32) as u32
    }

    fn gen_range(&mut self, lo: i64, hi: i64) -> i64 {
        let span = (hi - lo + 1) as u64;
        lo + ((self.next_u32() as u64) % span) as i64
    }

    fn gen_rat(&mut self, max_abs_num: i64) -> ExactRat {
        let num = self.gen_range(-max_abs_num, max_abs_num) as i128;
        let dens = [1i128, 2, 3, 4, 5];
        let den = dens[(self.next_u32() as usize) % dens.len()];
        ExactRat::new(num, den)
    }

    fn gen_cmp(&mut self) -> CmpOp {
        match self.next_u32() % 6 {
            0 => CmpOp::Eq,
            1 => CmpOp::Ne,
            2 => CmpOp::Lt,
            3 => CmpOp::Le,
            4 => CmpOp::Gt,
            _ => CmpOp::Ge,
        }
    }

    fn gen_poly(&mut self, max_deg: usize, max_abs_coeff: i64) -> UniPolyRat {
        let deg = (self.next_u32() as usize) % (max_deg + 1);
        let coeffs: Vec<ExactRat> = (0..=deg).map(|_| self.gen_rat(max_abs_coeff)).collect();
        UniPolyRat::from_coeffs(coeffs)
    }

    fn gen_bool_nra(&mut self, depth: usize) -> BoolNRA {
        if depth == 0 {
            if self.next_u32() % 10 == 0 {
                return BoolNRA::Guard(self.next_u32() % 2 == 0);
            }
            return BoolNRA::Atom {
                poly: self.gen_poly(4, 6),
                op: self.gen_cmp(),
            };
        }
        match self.next_u32() % 6 {
            0 | 1 => BoolNRA::Atom {
                poly: self.gen_poly(4, 6),
                op: self.gen_cmp(),
            },
            2 => BoolNRA::Neg(Box::new(self.gen_bool_nra(depth - 1))),
            3 | 4 => BoolNRA::Conj(
                Box::new(self.gen_bool_nra(depth - 1)),
                Box::new(self.gen_bool_nra(depth - 1)),
            ),
            _ => BoolNRA::Disj(
                Box::new(self.gen_bool_nra(depth - 1)),
                Box::new(self.gen_bool_nra(depth - 1)),
            ),
        }
    }
}

fn rat_i(n: i64) -> ExactRat {
    ExactRat::from_i64(n)
}

fn poly_from_ints(coeffs: &[i64]) -> UniPolyRat {
    UniPolyRat::from_coeffs(coeffs.iter().copied().map(rat_i).collect())
}

fn atom_ints(coeffs: &[i64], op: CmpOp) -> BoolNRA {
    BoolNRA::Atom {
        poly: poly_from_ints(coeffs),
        op,
    }
}

fn poly_mul(a: &UniPolyRat, b: &UniPolyRat) -> UniPolyRat {
    let at = a.trim();
    let bt = b.trim();
    if at.coeffs.is_empty() || bt.coeffs.is_empty() {
        return UniPolyRat::zero();
    }
    let mut out = vec![ExactRat::zero(); at.coeffs.len() + bt.coeffs.len() - 1];
    for (i, ca) in at.coeffs.iter().enumerate() {
        for (j, cb) in bt.coeffs.iter().enumerate() {
            out[i + j] = out[i + j].add(&ca.mul(cb));
        }
    }
    UniPolyRat::from_coeffs(out)
}

fn uniform_rat_grid(bound: &ExactRat, cells: usize) -> Vec<(ExactRat, ExactRat)> {
    assert!(cells >= 1);
    let lo = bound.neg();
    let span = bound.sub(&lo);
    let m = ExactRat::from_i64(cells as i64);
    let step = span.div_checked(&m).expect("cells >= 1");
    (0..cells)
        .map(|k| {
            let a = if k == 0 {
                lo.clone_rat()
            } else {
                lo.add(&step.mul(&ExactRat::from_i64(k as i64)))
            };
            let b = if k + 1 == cells {
                bound.clone_rat()
            } else {
                lo.add(&step.mul(&ExactRat::from_i64((k + 1) as i64)))
            };
            (a, b)
        })
        .collect()
}

fn global_cauchy_bound(phi: &BoolNRA) -> ExactRat {
    let mut bound = ExactRat::one();
    let mut stack = vec![phi];
    while let Some(node) = stack.pop() {
        match node {
            BoolNRA::Guard(_) => {}
            BoolNRA::Atom { poly, .. } => {
                let c = poly.cauchy_bound();
                if bound.lt_rat(&c) {
                    bound = c;
                }
            }
            BoolNRA::Neg(inner) => stack.push(inner),
            BoolNRA::Conj(a, b) | BoolNRA::Disj(a, b) => {
                stack.push(a);
                stack.push(b);
            }
        }
    }
    bound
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

fn uni_poly_smt(p: &UniPolyRat, var: &str) -> String {
    let t = p.trim();
    if t.coeffs.is_empty() {
        return "0.0".to_string();
    }
    let mut terms = Vec::new();
    for (deg, c) in t.coeffs.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        let cs = c.to_smtlib_real();
        if deg == 0 {
            terms.push(cs);
        } else {
            let mut pow = var.to_string();
            for _ in 1..deg {
                pow = format!("(* {pow} {var})");
            }
            terms.push(format!("(* {cs} {pow})"));
        }
    }
    if terms.len() == 1 {
        terms.pop().unwrap()
    } else {
        format!("(+ {})", terms.join(" "))
    }
}

fn bool_nra_smt(phi: &BoolNRA, var: &str) -> String {
    enum Step<'a> {
        Visit(&'a BoolNRA),
        WrapNot,
        WrapBin(&'static str),
    }
    let mut work = vec![Step::Visit(phi)];
    let mut out = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Visit(BoolNRA::Guard(b)) => {
                out.push(if *b { "true" } else { "false" }.to_string());
            }
            Step::Visit(BoolNRA::Atom { poly, op }) => {
                out.push(cmp_op_smt(*op, &uni_poly_smt(poly, var), "0.0"));
            }
            Step::Visit(BoolNRA::Neg(inner)) => {
                work.push(Step::WrapNot);
                work.push(Step::Visit(inner));
            }
            Step::Visit(BoolNRA::Conj(a, b)) => {
                work.push(Step::WrapBin("and"));
                work.push(Step::Visit(b));
                work.push(Step::Visit(a));
            }
            Step::Visit(BoolNRA::Disj(a, b)) => {
                work.push(Step::WrapBin("or"));
                work.push(Step::Visit(b));
                work.push(Step::Visit(a));
            }
            Step::WrapNot => {
                let s = out.pop().expect("operand");
                out.push(format!("(not {s})"));
            }
            Step::WrapBin(op) => {
                let r = out.pop().expect("rhs");
                let l = out.pop().expect("lhs");
                out.push(format!("({op} {l} {r})"));
            }
        }
    }
    out.pop().expect("formula")
}

fn run_z3_qf_nra_batch(phis: &[&BoolNRA]) -> Vec<Option<bool>> {
    let mut script = String::from("(set-logic QF_NRA)\n");
    for phi in phis {
        script.push_str("(push 1)\n(declare-const z Real)\n(assert ");
        script.push_str(&bool_nra_smt(phi, "z"));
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
    let answers: Vec<Option<bool>> = String::from_utf8_lossy(&output.stdout)
        .lines()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty())
        .map(|line| match line {
            "sat" => Some(true),
            "unsat" => Some(false),
            _ => None,
        })
        .collect();
    assert_eq!(
        answers.len(),
        phis.len(),
        "unexpected z3 output line count: got {}, expected {}",
        answers.len(),
        phis.len()
    );
    answers
}

fn assert_z3_parity(phis: &[&BoolNRA], expected: &[bool], context: &str) {
    assert_eq!(phis.len(), expected.len());
    let z3 = run_z3_qf_nra_batch(phis);
    for (idx, (&exp, z)) in expected.iter().zip(z3.iter()).enumerate() {
        if let Some(z_bool) = z {
            assert_eq!(
                exp, *z_bool,
                "Z3 QF_NRA mismatch in {context} at case {idx}: rust={exp}, z3={z_bool}, smt={}",
                bool_nra_smt(phis[idx], "z")
            );
        }
    }
}

#[test]
fn nonconvex_multi_interval_and_positive_definite_windows_match_decide_and_z3() {
    // Non-convex 1D NRA windows with disconnected satisfiable regions:
    // 1) (x^2 - 1)(x^2 - 4) = x^4 - 5 x^2 + 4 < 0  on (-2, -1) U (1, 2)
    let nonconvex_lt = atom_ints(&[4, 0, -5, 0, 1], CmpOp::Lt);
    // 2) (x - 1)(x - 2)(x - 3)(x - 4) < 0  on (1, 2) U (3, 4)
    let p12 = poly_from_ints(&[-1, 1]);
    let p23 = poly_from_ints(&[-2, 1]);
    let p34 = poly_from_ints(&[-3, 1]);
    let p45 = poly_from_ints(&[-4, 1]);
    let osc_poly = poly_mul(&poly_mul(&p12, &p23), &poly_mul(&p34, &p45));
    let osc_lt = BoolNRA::Atom {
        poly: osc_poly.clone(),
        op: CmpOp::Lt,
    };
    // 3) Oscillating degree-6: prod_{k=1..3} (x^2 - k^2) < 0 on (-3,-2) U (-1,1) U (2,3)
    let deg6 = poly_mul(
        &poly_mul(&poly_from_ints(&[-1, 0, 1]), &poly_from_ints(&[-4, 0, 1])),
        &poly_from_ints(&[-9, 0, 1]),
    );
    let nonconvex_deg6_pos = BoolNRA::Conj(
        Box::new(BoolNRA::Atom {
            poly: deg6,
            op: CmpOp::Lt,
        }),
        Box::new(atom_ints(&[0, 1], CmpOp::Gt)),
    );

    // Positive-definite unsatisfiable windows (closed cleanly on tails + box grid => DefiniteFalse):
    // 4) x^2 + 1 < 0
    let pd1 = atom_ints(&[1, 0, 1], CmpOp::Lt);
    // 5) (x^2 + 1)(x^2 + 2) <= 0
    let pd2 = BoolNRA::Atom {
        poly: poly_mul(&poly_from_ints(&[1, 0, 1]), &poly_from_ints(&[2, 0, 1])),
        op: CmpOp::Le,
    };
    // 6) x^4 + x^2 + 1/4 <= 0
    let pd3 = BoolNRA::Atom {
        poly: UniPolyRat::from_coeffs(vec![
            ExactRat::new(1, 4),
            rat_i(0),
            rat_i(1),
            rat_i(0),
            rat_i(1),
        ]),
        op: CmpOp::Le,
    };
    // 7) Negated positive-definite conjunction with asymptotic false tails
    let pd4 = BoolNRA::Conj(
        Box::new(atom_ints(&[4, 0, 1], CmpOp::Lt)),
        Box::new(atom_ints(&[-1, 0, 1], CmpOp::Gt)),
    );

    let phis = [
        nonconvex_lt,
        osc_lt,
        nonconvex_deg6_pos,
        pd1,
        pd2,
        pd3,
        pd4,
    ];
    let sim = CpuSimBackend::default();
    let batch = marshal_nra_filter_batch(&phis, DEFAULT_NRA_FILTER_GRID_CELLS as u32).unwrap();
    let sim_verdicts = sim.launch_nra_filter_batch(&batch).unwrap();
    assert_eq!(
        sim_verdicts[0],
        NraFilterVerdict::DefiniteTrue,
        "(x^2 - 1)(x^2 - 4) < 0 must certify DefiniteTrue"
    );
    assert_eq!(
        sim_verdicts[1],
        NraFilterVerdict::DefiniteTrue,
        "oscillating degree-4 window must certify DefiniteTrue"
    );
    assert_eq!(
        sim_verdicts[2],
        NraFilterVerdict::DefiniteTrue,
        "degree-6 nonconvex intersection must certify DefiniteTrue"
    );
    for idx in 3..phis.len() {
        assert_eq!(
            sim_verdicts[idx],
            NraFilterVerdict::DefiniteFalse,
            "positive-definite case {idx} must close with DefiniteFalse on sim"
        );
        let grid = uniform_rat_grid(&global_cauchy_bound(&phis[idx]), 64);
        assert_eq!(
            filter_bool_nra_software(&phis[idx], &grid),
            Ok(NraFilterVerdict::DefiniteFalse),
            "positive-definite case {idx} must close with DefiniteFalse in software filter"
        );
    }

    let (sim_out, stats) = decide_nra_batch_with_filter(
        &sim,
        &phis,
        DEFAULT_NRA_FILTER_GRID_CELLS as u32,
        1,
    )
    .unwrap();
    let exact_out: Vec<bool> = phis.iter().map(|p| nra_decide_1(p).unwrap()).collect();
    assert_eq!(sim_out, exact_out);
    assert_eq!(exact_out, [true, true, true, false, false, false, false]);
    assert_eq!(
        stats,
        NraFilterStats {
            target: ExecutionTarget::CpuSim,
            total_formulas: 7,
            definite_true_count: 3,
            definite_false_count: 4,
            unknown_fallback_count: 0,
            grid_cells: DEFAULT_NRA_FILTER_GRID_CELLS as u32,
            phase_timings: None,
        }
    );

    let refs: Vec<&BoolNRA> = phis.iter().collect();
    assert_z3_parity(&refs, &exact_out, "nonconvex_and_positive_definite");
}

#[test]
fn even_tangency_and_clustered_double_roots_conservatively_fallback_to_exact() {
    // (x^2 - 2)^2 = x^4 - 4 x^2 + 4: double roots at +-sqrt(2), value >= 0 everywhere.
    let sq_minus_2 = poly_from_ints(&[-2, 0, 1]);
    let tangency_poly = poly_mul(&sq_minus_2, &sq_minus_2);
    let tangency_le = BoolNRA::Atom {
        poly: tangency_poly.clone(),
        op: CmpOp::Le,
    };
    let tangency_lt = BoolNRA::Atom {
        poly: tangency_poly,
        op: CmpOp::Lt,
    };

    // Clustered double roots: (x - 1)^2 * (x - 100001/100000)^2 <= 0 and < 0
    let r1 = poly_from_ints(&[-1, 1]);
    let r2 = UniPolyRat::from_coeffs(vec![ExactRat::new(-100_001, 100_000), rat_i(1)]);
    let cluster_poly = poly_mul(&poly_mul(&r1, &r1), &poly_mul(&r2, &r2));
    let cluster_le = BoolNRA::Atom {
        poly: cluster_poly.clone(),
        op: CmpOp::Le,
    };
    let cluster_lt = BoolNRA::Atom {
        poly: cluster_poly,
        op: CmpOp::Lt,
    };

    let phis = [tangency_le, tangency_lt, cluster_le, cluster_lt];
    let expected = [true, false, true, false];

    for (idx, (phi, &exp)) in phis.iter().zip(expected.iter()).enumerate() {
        assert_eq!(tail_sign_at_inf(phi, true), Ok(false));
        assert_eq!(tail_sign_at_inf(phi, false), Ok(false));
        let grid = uniform_rat_grid(&global_cauchy_bound(phi), 32);
        assert_eq!(
            filter_bool_nra_software(phi, &grid),
            Ok(NraFilterVerdict::Unknown),
            "tangency/cluster case {idx} must stay Unknown in software interval filter"
        );
        assert_eq!(nra_decide_1(phi), Ok(exp));
    }

    let sim = CpuSimBackend::default();
    let batch = marshal_nra_filter_batch(&phis, 32).unwrap();
    let verdicts = sim.launch_nra_filter_batch(&batch).unwrap();
    assert_eq!(
        verdicts,
        vec![NraFilterVerdict::Unknown; phis.len()],
        "sim outward filter must conservatively yield Unknown on tangency/cluster cases"
    );

    let (resolved, stats) = decide_nra_batch_with_filter(&sim, &phis, 32, 1).unwrap();
    assert_eq!(resolved, expected);
    assert_eq!(
        stats,
        NraFilterStats {
            target: ExecutionTarget::CpuSim,
            total_formulas: 4,
            definite_true_count: 0,
            definite_false_count: 0,
            unknown_fallback_count: 4,
            grid_cells: 32,
            phase_timings: None,
        }
    );

    let refs: Vec<&BoolNRA> = phis.iter().collect();
    assert_z3_parity(&refs, &expected, "tangency_and_clustered_roots");
}

#[test]
fn big_rational_and_exponent_overflow_safely_fallback_without_corruption() {
    let huge = BigInt::from(1u8) << 1100usize;
    let huge_rat = ExactRat::from_big_rational(BigRational::new(huge.clone(), BigInt::from(3u8)));
    let huge_den_rat = ExactRat::from_big_rational(BigRational::new(
        BigInt::from(7u8),
        (BigInt::from(1u8) << 1100usize) + BigInt::from(1u8),
    ));
    let subnormal_mid = ExactRat::from_big_rational(BigRational::new(
        BigInt::from(1u8),
        BigInt::from(1u8) << 1075usize,
    ));

    // 1) Coeffs > 2^1023 trigger marshal-level ScaledValueOverflow fallback cleanly.
    let overflow_pos = BoolNRA::Atom {
        poly: UniPolyRat::from_coeffs(vec![huge_rat.clone(), ExactRat::zero(), ExactRat::one()]),
        op: CmpOp::Lt,
    };
    let overflow_sat = BoolNRA::Atom {
        poly: UniPolyRat::from_coeffs(vec![
            huge_rat.neg(),
            ExactRat::zero(),
            ExactRat::one(),
        ]),
        op: CmpOp::Lt,
    };
    assert_eq!(
        marshal_nra_filter_batch(std::slice::from_ref(&overflow_pos), 8),
        Err(MarshalError::Fallback(
            CudaFallbackReason::ScaledValueOverflow
        ))
    );

    let sim = CpuSimBackend::default();
    let (out_ov, st_ov) = decide_nra_batch_with_filter(
        &sim,
        &[overflow_pos.clone(), overflow_sat.clone()],
        8,
        1,
    )
    .unwrap();
    assert_eq!(out_ov, [false, true]);
    assert_eq!(
        st_ov.target,
        ExecutionTarget::CpuFallback(CudaFallbackReason::ScaledValueOverflow)
    );
    assert_eq!(st_ov.unknown_fallback_count, 2);
    assert_eq!(st_ov.phase_timings, None);

    // 2) Coefficients within f64 range (2^1000 + 2^600 * x^2 <= 0) marshal cleanly with
    //    cauchy_bound = 2 + 2^400, yet Horner x^2 * 2^600 ~ 2^1400 overflows f64 inside kernel -> ExtInterval::Unknown.
    let c2 = ExactRat::from_big_rational(BigRational::new(
        BigInt::from(1u8) << 600usize,
        BigInt::from(1u8),
    ));
    let c0 = ExactRat::from_big_rational(BigRational::new(
        BigInt::from(1u8) << 1000usize,
        BigInt::from(1u8),
    ));
    let horner_ov = BoolNRA::Atom {
        poly: UniPolyRat::from_coeffs(vec![c0, ExactRat::zero(), c2]),
        op: CmpOp::Le,
    };
    let tiny_den_unsat = BoolNRA::Atom {
        poly: UniPolyRat::from_coeffs(vec![huge_den_rat, ExactRat::zero(), ExactRat::one()]),
        op: CmpOp::Lt,
    };
    let subnormal_unsat = BoolNRA::Atom {
        poly: UniPolyRat::from_coeffs(vec![subnormal_mid, ExactRat::zero(), ExactRat::one()]),
        op: CmpOp::Lt,
    };
    let mixed_in_range = [horner_ov, tiny_den_unsat, subnormal_unsat];
    let batch_in_range = marshal_nra_filter_batch(&mixed_in_range, 16).unwrap();
    let verdicts = sim.launch_nra_filter_batch(&batch_in_range).unwrap();
    assert_eq!(
        verdicts[0],
        NraFilterVerdict::Unknown,
        "in-kernel Horner overflow must yield Unknown"
    );
    // All three are positive-definite and unsatisfiable; subnormal/huge_den underflowed lower bound >= 0
    // or overflowed Horner arithmetic -> conservatively Unknown rather than unsound DefiniteTrue.
    assert_ne!(verdicts[1], NraFilterVerdict::DefiniteTrue);
    assert_ne!(verdicts[2], NraFilterVerdict::DefiniteTrue);
    let (res, stats) = decide_nra_batch_with_filter(&sim, &mixed_in_range, 16, 1).unwrap();
    assert_eq!(res, [false, false, false]);
    assert_eq!(
        stats.definite_true_count + stats.definite_false_count + stats.unknown_fallback_count,
        3
    );

    // 3) Malformed rational must error upfront rather than fall back silently.
    let malformed = BoolNRA::Atom {
        poly: UniPolyRat::constant(ExactRat::Small { num: 1, den: 0 }),
        op: CmpOp::Gt,
    };
    assert_eq!(
        tail_sign_at_inf(&malformed, true),
        Err(NraEvalError::Compile(CompileError::MalformedInterval))
    );
    assert!(matches!(
        decide_nra_batch_with_filter(&sim, &[malformed], 4, 1),
        Err(CudaInputError::MalformedRational(_))
    ));
}

#[test]
fn deep_32768_negation_chain_runs_safely_on_2mib_stack() {
    let verdict = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // Even number of Neg wrappers preserves inner formula semantics:
            // (x^2 - 1)(x^2 - 4) < 0  => satisfiable on (-2,-1) U (1,2)
            let mut phi = atom_ints(&[4, 0, -5, 0, 1], CmpOp::Lt);
            for _ in 0..32_768 {
                phi = BoolNRA::Neg(Box::new(phi));
            }
            assert_eq!(tail_sign_at_inf(&phi, true), Ok(false));
            assert_eq!(tail_sign_at_inf(&phi, false), Ok(false));
            let witness_grid = [
                (ExactRat::new(3, 2), ExactRat::new(3, 2)),
            ];
            assert_eq!(
                filter_bool_nra_software(&phi, &witness_grid),
                Ok(NraFilterVerdict::DefiniteTrue)
            );
            let sim = CpuSimBackend::default();
            let batch = marshal_nra_filter_batch(std::slice::from_ref(&phi), 16).unwrap();
            assert_eq!(batch.node_count(), 32_769);
            assert_eq!(
                sim.launch_nra_filter_batch(&batch),
                Ok(vec![NraFilterVerdict::DefiniteTrue])
            );
            let (out, stats) = decide_nra_batch_with_filter(&sim, &[phi], 16, 1).unwrap();
            assert_eq!(out, [true]);
            assert_eq!(stats.definite_true_count, 1);
            out[0]
        })
        .expect("spawn 2 MiB stack thread")
        .join()
        .expect("2 MiB stack thread must not overflow");
    assert!(verdict);
}

#[test]
fn batch_1200_randomized_nonconvex_1d_nra_parity_and_z3_spotcheck() {
    let mut rng = Lcg(0x0314_1592_6535_8979);
    let mut phis = Vec::with_capacity(1_200);

    // Seed structured non-convex, positive-definite, and tangency cases plus random trees.
    for i in 0..1_200usize {
        let phi = match i % 10 {
            0 => atom_ints(&[4, 0, -5, 0, 1], CmpOp::Lt),
            1 => atom_ints(&[1, 0, 1], CmpOp::Lt),
            2 => BoolNRA::Atom {
                poly: poly_mul(&poly_from_ints(&[-2, 0, 1]), &poly_from_ints(&[-2, 0, 1])),
                op: if i % 20 == 2 { CmpOp::Le } else { CmpOp::Lt },
            },
            _ => rng.gen_bool_nra(3),
        };
        phis.push(phi);
    }

    let sim = CpuSimBackend::default();
    let batch = marshal_nra_filter_batch(&phis, 32).unwrap();
    let raw_verdicts = sim.launch_nra_filter_batch(&batch).unwrap();
    assert_eq!(raw_verdicts.len(), 1_200);

    let (resolved, stats) = decide_nra_batch_with_filter(&sim, &phis, 32, 1).unwrap();
    assert_eq!(stats.target, ExecutionTarget::CpuSim);
    assert_eq!(stats.total_formulas, 1_200);
    assert_eq!(stats.phase_timings, None);
    assert_eq!(
        stats.definite_true_count + stats.definite_false_count + stats.unknown_fallback_count,
        stats.total_formulas
    );
    assert!(stats.definite_true_count > 0);
    assert!(stats.definite_false_count > 0);
    assert!(stats.unknown_fallback_count > 0);

    let exact: Vec<bool> = phis.iter().map(|p| nra_decide_1(p).unwrap()).collect();
    assert_eq!(resolved, exact, "1200-formula CpuSim parity vs nra_decide_1");

    // Verify software filter soundness matches exact across a representative 200-formula slice,
    // and cross-check 160 diverse windows directly against /usr/bin/z3 QF_NRA.
    for (idx, (phi, &exp)) in phis[..200].iter().zip(exact[..200].iter()).enumerate() {
        let grid = uniform_rat_grid(&global_cauchy_bound(phi), 16);
        let sw = filter_bool_nra_software(phi, &grid).unwrap();
        match sw {
            NraFilterVerdict::DefiniteTrue => assert!(exp, "sw definiteTrue sound at {idx}"),
            NraFilterVerdict::DefiniteFalse => assert!(!exp, "sw definiteFalse sound at {idx}"),
            NraFilterVerdict::Unknown => {}
        }
    }
    let z3_subset: Vec<&BoolNRA> = phis.iter().take(160).collect();
    assert_z3_parity(&z3_subset, &exact[..160], "random_160_subset");
}

#[test]
fn near_tangent_outward_rounding_across_grid_resolutions() {
    use crv_core::nra_interval_filter::resolve_nra_batch_with_fallback;
    use crv_cuda::backend::AdaptiveDispatcher;

    let eps = ExactRat::new(1, 1_000_000_000_000_000_000);
    let shifted_square = |shift: &ExactRat, op| BoolNRA::Atom {
        poly: UniPolyRat::from_coeffs(vec![rat_i(1).add(shift), rat_i(-2), rat_i(1)]),
        op,
    };
    // [(x^2 - 1)(x^2 - 4)]^2 has four local minima at x = ±1 and ±2.
    let quartic = poly_from_ints(&[4, 0, -5, 0, 1]);
    let wells = poly_mul(&quartic, &quartic);
    let mut shifted_wells = wells.coeffs.clone();
    shifted_wells[0] = shifted_wells[0].sub(&rat_i(1));
    let formulas = [
        shifted_square(&eps.neg(), CmpOp::Le),
        shifted_square(&ExactRat::zero(), CmpOp::Lt),
        shifted_square(&eps.neg(), CmpOp::Lt),
        shifted_square(&eps, CmpOp::Le),
        BoolNRA::Atom {
            poly: wells,
            op: CmpOp::Lt,
        },
        BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(shifted_wells),
            op: CmpOp::Lt,
        },
        atom_ints(&[1, 0, 1], CmpOp::Lt),
        atom_ints(&[0, 1], CmpOp::Gt),
    ];
    let exact: Vec<_> = formulas
        .iter()
        .map(|phi| nra_decide_1(phi).unwrap())
        .collect();
    assert_eq!(exact, [true, false, true, false, false, true, false, true]);
    let spotcheck: Vec<_> = formulas[..4].iter().collect();
    assert_eq!(
        run_z3_qf_nra_batch(&spotcheck),
        exact[..4].iter().copied().map(Some).collect::<Vec<_>>()
    );

    let sim = CpuSimBackend::default();
    let dispatcher = AdaptiveDispatcher::new(CpuSimBackend::default(), 1);
    for cells in [1, 8, 64, 256] {
        let software: Vec<_> = formulas
            .iter()
            .map(|phi| {
                let grid = uniform_rat_grid(&global_cauchy_bound(phi), cells as usize);
                filter_bool_nra_software(phi, &grid).unwrap()
            })
            .collect();
        let batch = marshal_nra_filter_batch(&formulas, cells).unwrap();
        let simulated = sim.launch_nra_filter_batch(&batch).unwrap();
        for (backend, raw) in [("software", &software), ("cpu-sim", &simulated)] {
            assert!(
                raw.contains(&NraFilterVerdict::Unknown),
                "{backend}, grid {cells}"
            );
            for (case, (&verdict, &expected)) in raw.iter().zip(&exact).enumerate() {
                match verdict {
                    NraFilterVerdict::DefiniteTrue => {
                        assert!(expected, "{backend}, grid {cells}, case {case}")
                    }
                    NraFilterVerdict::DefiniteFalse => {
                        assert!(!expected, "{backend}, grid {cells}, case {case}")
                    }
                    NraFilterVerdict::Unknown => {}
                }
            }
            let resolved = resolve_nra_batch_with_fallback(&formulas, raw).unwrap();
            assert_eq!(resolved, exact, "{backend} fallback, grid {cells}");
        }
        let (resolved, stats) = dispatcher.eval_nra_filter_batch(&formulas, cells).unwrap();
        assert_eq!(stats.target, ExecutionTarget::CpuSim);
        assert_eq!(
            stats.unknown_fallback_count,
            simulated
                .iter()
                .filter(|&&v| v == NraFilterVerdict::Unknown)
                .count()
        );
        assert_eq!(resolved, exact, "dispatcher, grid {cells}");
    }
}

#[test]
fn unbounded_real_tail_witnesses_and_universal_duals() {
    use crv_core::nra_interval_filter::resolve_nra_batch_with_fallback;

    // x^3 - 3x - 3 has a local trough, but its positive tail eventually wins.
    let odd = atom_ints(&[-3, -3, 0, 1], CmpOp::Gt);
    let positive_even = atom_ints(&[-100, 0, 0, 0, 1], CmpOp::Lt);
    let negative_even = atom_ints(&[9, 0, 0, 0, -1], CmpOp::Ge);
    let nested = BoolNRA::Disj(
        Box::new(odd.clone()),
        Box::new(BoolNRA::Conj(
            Box::new(BoolNRA::Neg(Box::new(odd.clone()))),
            Box::new(BoolNRA::Neg(Box::new(BoolNRA::Guard(false)))),
        )),
    );

    let mut queries = Vec::new();
    let mut expected = Vec::new();
    for (phi, tails, all) in [
        (odd, [false, true], false),
        (positive_even, [false, false], false),
        (negative_even, [false, false], false),
        (nested, [true, true], true),
    ] {
        let negated = BoolNRA::Neg(Box::new(phi.clone()));
        for (positive, tail) in [false, true].into_iter().zip(tails) {
            assert_eq!(tail_sign_at_inf(&phi, positive), Ok(tail));
            assert_eq!(tail_sign_at_inf(&negated, positive), Ok(!tail));
        }
        assert_eq!(nra_decide_1(&phi), Ok(true));
        assert_eq!(!nra_decide_1(&negated).unwrap(), all);
        queries.extend([phi, negated]);
        expected.extend([true, !all]);
    }

    // At this resolution the exact grid has a cell entirely inside the x^4 - 100 well.
    const GRID_CELLS: u32 = 128;
    let software: Vec<_> = queries
        .iter()
        .map(|phi| {
            let grid = uniform_rat_grid(&global_cauchy_bound(phi), GRID_CELLS as usize);
            filter_bool_nra_software(phi, &grid).unwrap()
        })
        .collect();
    let sim = CpuSimBackend::default();
    let batch = marshal_nra_filter_batch(&queries, GRID_CELLS).unwrap();
    let simulated = sim.launch_nra_filter_batch(&batch).unwrap();
    for raw in [software, simulated] {
        // The odd cases certify on opposite tails. The even cases certify inside and outside.
        assert_eq!(raw[..7], [NraFilterVerdict::DefiniteTrue; 7]);
        let resolved = resolve_nra_batch_with_fallback(&queries, &raw).unwrap();
        assert_eq!(resolved, expected);
        let quantifiers: Vec<_> = resolved
            .chunks_exact(2)
            .map(|pair| (pair[0], !pair[1]))
            .collect();
        assert_eq!(
            quantifiers,
            [(true, false), (true, false), (true, false), (true, true)]
        );
    }
    let refs: Vec<_> = queries.iter().collect();
    assert_eq!(
        run_z3_qf_nra_batch(&refs),
        expected.into_iter().map(Some).collect::<Vec<_>>()
    );
}

#[test]
fn degenerate_polynomials_overflow_and_dispatch_threshold_edges() {
    use crv_core::nra_interval_filter::resolve_nra_batch_with_fallback;
    use crv_cuda::backend::AdaptiveDispatcher;

    let formulas = [
        atom_ints(&[], CmpOp::Eq),
        atom_ints(&[], CmpOp::Lt),
        atom_ints(&[], CmpOp::Ne),
        atom_ints(&[], CmpOp::Ge),
        atom_ints(&[-5], CmpOp::Lt),
        atom_ints(&[7], CmpOp::Le),
    ];
    let expected = [true, false, false, true, true, false];
    let grid = uniform_rat_grid(&ExactRat::one(), 1);
    let sim = CpuSimBackend::default();
    let batch = marshal_nra_filter_batch(&formulas, 1).unwrap();
    let simulated = sim.launch_nra_filter_batch(&batch).unwrap();
    for ((phi, raw), verdict) in formulas.iter().zip(simulated).zip(expected) {
        let certified = if verdict {
            NraFilterVerdict::DefiniteTrue
        } else {
            NraFilterVerdict::DefiniteFalse
        };
        assert_eq!(filter_bool_nra_software(phi, &grid), Ok(certified));
        assert_eq!(raw, certified);
        assert_eq!(nra_decide_1(phi), Ok(verdict));
    }

    let dispatcher = AdaptiveDispatcher::new(CpuSimBackend::default(), formulas.len());
    let grid_error = CudaInputError::InvalidCsrLayout("NRA grid must have at least one cell");
    assert_eq!(
        marshal_nra_filter_batch(&formulas, 0),
        Err(MarshalError::Input(grid_error.clone()))
    );
    assert_eq!(dispatcher.eval_nra_filter_batch(&[], 0), Err(grid_error));
    let empty_batch = marshal_nra_filter_batch(&[], 1).unwrap();
    assert!(
        sim.launch_nra_filter_batch(&empty_batch)
            .unwrap()
            .is_empty()
    );
    assert!(
        resolve_nra_batch_with_fallback(&[], &[])
            .unwrap()
            .is_empty()
    );
    let (empty, profile) = dispatcher.eval_nra_filter_batch_profiled(&[], 1).unwrap();
    assert!(empty.is_empty());
    assert_eq!(
        profile.stats,
        NraFilterStats {
            target: ExecutionTarget::CpuSim,
            total_formulas: 0,
            definite_true_count: 0,
            definite_false_count: 0,
            unknown_fallback_count: 0,
            grid_cells: 1,
            phase_timings: None,
        }
    );
    assert_eq!(profile.ffi_ns, 0);

    let below = formulas.len() - 1;
    let (verdicts, stats) = dispatcher
        .eval_nra_filter_batch(&formulas[..below], 1)
        .unwrap();
    assert_eq!(verdicts, expected[..below]);
    assert_eq!(
        stats.target,
        ExecutionTarget::CpuFallback(CudaFallbackReason::BelowGpuThreshold)
    );
    assert_eq!(stats.unknown_fallback_count, below);
    let (verdicts, stats) = dispatcher.eval_nra_filter_batch(&formulas, 1).unwrap();
    assert_eq!(verdicts, expected);
    assert_eq!(stats.target, ExecutionTarget::CpuSim);
    assert_eq!(
        (
            stats.definite_true_count,
            stats.definite_false_count,
            stats.unknown_fallback_count
        ),
        (3, 3, 0)
    );

    // The coefficients fit binary64, but the Cauchy bound is greater than 2^1024.
    let tiny = ExactRat::from_big_rational(BigRational::new(
        BigInt::from(1u8),
        BigInt::from(1u8) << 1074usize,
    ));
    let overflow = [1, -1].map(|constant| BoolNRA::Atom {
        poly: UniPolyRat::from_coeffs(vec![rat_i(constant), ExactRat::zero(), tiny.clone()]),
        op: CmpOp::Lt,
    });
    let reason = CudaFallbackReason::ScaledValueOverflow;
    assert_eq!(
        marshal_nra_filter_batch(&overflow, 8),
        Err(MarshalError::Fallback(reason))
    );
    let exact =
        resolve_nra_batch_with_fallback(&overflow, &[NraFilterVerdict::Unknown; 2]).unwrap();
    assert_eq!(exact, [false, true]);
    let dispatcher = AdaptiveDispatcher::new(CpuSimBackend::default(), overflow.len());
    let (out, profile) = dispatcher
        .eval_nra_filter_batch_profiled(&overflow, 8)
        .unwrap();
    assert_eq!(out, exact);
    assert_eq!(profile.stats.target, ExecutionTarget::CpuFallback(reason));
    assert_eq!(profile.stats.unknown_fallback_count, overflow.len());
    assert_eq!(profile.ffi_ns, 0);
}

#[test]
fn profiled_deep_boolean_batch_preserves_counts_timings_and_exact_verdicts() {
    use crv_cuda::backend::AdaptiveDispatcher;

    let square = poly_from_ints(&[-2, 0, 1]);
    let tangent = poly_mul(&square, &square);
    let formulas = [
        atom_ints(&[0, 1], CmpOp::Gt),
        BoolNRA::Atom {
            poly: tangent.clone(),
            op: CmpOp::Le,
        },
        atom_ints(&[1, 0, 1], CmpOp::Lt),
        BoolNRA::Atom {
            poly: tangent,
            op: CmpOp::Lt,
        },
    ]
    .map(|mut phi| {
        // ¬((¬phi ∨ false) ∧ (7 > 0)) preserves the verdict while exercising every connective.
        for _ in 0..256 {
            let disj = BoolNRA::Disj(
                Box::new(BoolNRA::Neg(Box::new(phi))),
                Box::new(BoolNRA::Guard(false)),
            );
            let conj = BoolNRA::Conj(Box::new(disj), Box::new(atom_ints(&[7], CmpOp::Gt)));
            phi = BoolNRA::Neg(Box::new(conj));
        }
        phi
    });
    let exact: Vec<_> = formulas
        .iter()
        .map(|phi| nra_decide_1(phi).unwrap())
        .collect();
    assert_eq!(exact, [true, true, false, false]);

    let dispatcher = AdaptiveDispatcher::new(CpuSimBackend::default(), formulas.len());
    let (out, profile) = dispatcher
        .eval_nra_filter_batch_profiled(&formulas, 32)
        .unwrap();
    assert_eq!(out, exact);
    assert_eq!(
        profile.total_ns,
        profile.marshal_ns + profile.ffi_ns + profile.fallback_ns
    );
    let stats = profile.stats;
    assert_eq!(stats.target, ExecutionTarget::CpuSim);
    assert_eq!(stats.phase_timings, None);
    assert_eq!(stats.grid_cells, 32);
    assert_eq!(stats.total_formulas, formulas.len());
    assert_eq!(
        stats.definite_true_count + stats.definite_false_count + stats.unknown_fallback_count,
        stats.total_formulas
    );
    assert_eq!(
        (
            stats.definite_true_count,
            stats.definite_false_count,
            stats.unknown_fallback_count
        ),
        (1, 1, 2)
    );
}
