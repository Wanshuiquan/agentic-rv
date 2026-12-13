use std::collections::HashSet;
use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::int_num::BigIntVal;
use crv_core::num::BigRat;
use crv_core::{
    AlgebraicRoot, ArithAtom, BoolNRA, CanonicalSignKey, CmpOp, CompileError, CoreFormula,
    ExAdomIntervalClause, ExactInt, ExactRat, HorizonPair, IndexedTrace, IntArithAtom, IntFormula,
    IntIndexedTrace, IntPoly, IntSnapshot, Interval, IsolatedRoot, IsolatedRootError,
    LiaCompileError, LiaHellyEventEval, LiaHellyMonitorSpec, LraEventWitnessTemplate,
    LraHellyEventEval, LraHellyMonitorSpec, NraEvalError, OnlineLiaClass, OnlineLraClass, ParamPoly,
    Poly, PureNRA, QFPolyFormula, RightBound, RqcCollapseError, RuntimeConvexWitness, RuntimeRatBound,
    RuntimeRatInterval, Sign3, Snapshot, TemplateSlotError, TemplateVar, TupleAtomConstraint,
    UniPolyRat, VarRenameError, canonical_sign_key, classify_lia_online, classify_lra_online,
    compile_lia, compile_lra, compile_nra, composed_avg_poly, default_jth_root, elim_pure_nra,
    eval_collapsed_core, eval_core_no_ex_r, eval_core_no_ex_r_window_local, eval_nra_plan,
    eval_plan, extract_shared_since_template, has_no_bound_real_tp, hormander_table_1d, is_no_ex_r,
    isolate_ordered_real_roots, nra_decide_1, poly_all_consts_wf, rqc_collapse_core,
    rqc_collapse_core_with, trace_times_in_data_domain, try_canonical_sign_key,
    try_default_jth_root, try_elim_pure_nra, try_eval_nra_plan, try_eval_plan,
    try_hormander_table_1d, try_isolate_ordered_real_roots,
};
use crv_core::compiler::ConstAffineExpr;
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

    fn gen_rat(&mut self, max_num: i64) -> ExactRat {
        let num = self.gen_range(-max_num, max_num) as i128;
        let dens = [1i128, 2, 3, 4];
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
    match phi {
        BoolNRA::Guard(b) => if *b { "true" } else { "false" }.to_string(),
        BoolNRA::Atom { poly, op } => cmp_op_smt(*op, &uni_poly_smt(poly, var), "0.0"),
        BoolNRA::Neg(inner) => format!("(not {})", bool_nra_smt(inner, var)),
        BoolNRA::Conj(a, b) => format!("(and {} {})", bool_nra_smt(a, var), bool_nra_smt(b, var)),
        BoolNRA::Disj(a, b) => format!("(or {} {})", bool_nra_smt(a, var), bool_nra_smt(b, var)),
    }
}

fn poly_smt(p: &Poly, names: &[&str]) -> String {
    match p {
        Poly::Const(q) => q.to_smtlib_real(),
        Poly::Var(v) => names[*v].to_string(),
        Poly::Add(a, b) => format!("(+ {} {})", poly_smt(a, names), poly_smt(b, names)),
        Poly::Sub(a, b) => format!("(- {} {})", poly_smt(a, names), poly_smt(b, names)),
        Poly::Mul(a, b) => format!("(* {} {})", poly_smt(a, names), poly_smt(b, names)),
    }
}

fn qf_poly_smt(f: &QFPolyFormula, names: &[&str]) -> String {
    match f {
        QFPolyFormula::Atom(a) => {
            cmp_op_smt(a.op, &poly_smt(&a.lhs, names), &poly_smt(&a.rhs, names))
        }
        QFPolyFormula::Neg(p) => format!("(not {})", qf_poly_smt(p, names)),
        QFPolyFormula::Conj(a, b) => {
            format!("(and {} {})", qf_poly_smt(a, names), qf_poly_smt(b, names))
        }
        QFPolyFormula::Disj(a, b) => {
            format!("(or {} {})", qf_poly_smt(a, names), qf_poly_smt(b, names))
        }
    }
}

fn run_z3_lines(script: &str) -> Vec<String> {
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
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .map(|l| l.trim().to_string())
        .filter(|l| !l.is_empty())
        .collect()
}

fn run_z3_qf_nra_batch(assertions: &[String]) -> Vec<Option<bool>> {
    let mut script = String::from("(set-logic QF_NRA)\n");
    for a in assertions {
        script.push_str("(push 1)\n(declare-const z Real)\n(assert ");
        script.push_str(a);
        script.push_str(")\n(check-sat)\n(pop 1)\n");
    }
    run_z3_lines(&script)
        .into_iter()
        .map(|line| match line.as_str() {
            "sat" => Some(true),
            "unsat" => Some(false),
            _ => None,
        })
        .collect()
}

fn assert_z3_nra_equiv_batch(queries: &[(Vec<String>, String, String)]) {
    // Run standalone `(set-logic NRA)` scripts per query so Z3 uses non-incremental NRA solving
    // instead of incremental `(push 1)/(pop 1)` fallback.
    for (idx, (free_decls, lhs_smt, rhs_smt)) in queries.iter().enumerate() {
        let mut script = String::from("(set-logic NRA)\n");
        for decl in free_decls {
            script.push_str(&format!("(declare-const {decl} Real)\n"));
        }
        script.push_str(&format!("(assert (xor {lhs_smt} {rhs_smt}))\n(check-sat)\n"));
        let results = run_z3_lines(&script);
        assert_eq!(
            results,
            vec!["unsat".to_string()],
            "query {idx} failed equivalence check (got {results:?}): lhs={lhs_smt}, rhs={rhs_smt}",
        );
    }
}

fn make_collinearity_formula() -> CoreFormula {
    // ∃u ∃v. ∀x,y ∈ adom. (E(x,y) -> y = u*x + v)
    // Under ExR(u), ExR(v), ExAdom(x), ExAdom(y):
    // Var(0)=y, Var(1)=x, Var(2)=v, Var(3)=u
    let eq_line = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::var(0),
        Poly::var(3).mul(Poly::var(1)).add(Poly::var(2)),
    ));
    let body = CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "E".to_string(),
            args: vec![1, 0],
        }),
        Box::new(CoreFormula::Neg(Box::new(eq_line))),
    );
    let forall_xy = CoreFormula::Neg(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(
        Box::new(body),
    )))));
    CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(forall_xy))))
}

fn make_circle_formula() -> CoreFormula {
    // ∃r. r > 0 ∧ ∀x,y ∈ adom. (P(x,y) -> x^2 + y^2 = r^2)
    // Under ExR(r), ExAdom(x), ExAdom(y):
    // Var(0)=y, Var(1)=x, Var(2)=r
    let x2_plus_y2 = Poly::var(1).mul(Poly::var(1)).add(Poly::var(0).mul(Poly::var(0)));
    let r2 = Poly::var(2).mul(Poly::var(2));
    let on_circle = CoreFormula::Atom(ArithAtom::new(CmpOp::Eq, x2_plus_y2, r2));
    let forall_xy = CoreFormula::Neg(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "P".to_string(),
                args: vec![1, 0],
            }),
            Box::new(CoreFormula::Neg(Box::new(on_circle))),
        )),
    )))));
    CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Gt,
            Poly::var(0),
            Poly::constant(ExactRat::zero()),
        ))),
        Box::new(forall_xy),
    )))
}

#[test]
fn fmt_eq_13_5_collinearity_rqc_and_z3() {
    let formula = make_collinearity_formula();
    let direct_plan = compile_nra(&formula).expect("compile collinearity directly");
    let collapsed = rqc_collapse_core(&formula).expect("no bound Tp in collinearity");
    assert!(
        is_no_ex_r(collapsed.try_formula().unwrap()),
        "rqc_collapse_core must eliminate all ExR"
    );

    let cases: Vec<(Vec<(i64, i64)>, Vec<(i64, i64)>, bool)> = vec![
        // Collinear non-origin: y = 2x + 1
        (vec![(0, 1), (1, 3), (2, 5)], vec![], true),
        // Collinear through origin: y = 2x
        (vec![(1, 2), (2, 4)], vec![], true),
        // Non-collinear triangle
        (vec![(0, 0), (1, 0), (0, 1)], vec![], false),
        // Vertical line: infinite slope -> no (u, v) with y = u*x + v
        (vec![(2, 1), (2, 5)], vec![], false),
        // Empty E (`fmt.pdf` eq. (13.9)) with non-empty adom -> vacuous true
        (vec![], vec![(7, 9)], true),
        // Empty E and empty adom -> vacuous true
        (vec![], vec![], true),
    ];

    let mut smt_checks = Vec::new();
    for (pts, other, expected) in &cases {
        let mut snap = Snapshot::new();
        snap.insert(
            "E",
            pts.iter()
                .map(|&(x, y)| vec![ExactRat::from_i64(x), ExactRat::from_i64(y)])
                .collect(),
        );
        if !other.is_empty() {
            snap.insert(
                "Other",
                other
                    .iter()
                    .map(|&(x, y)| vec![ExactRat::from_i64(x), ExactRat::from_i64(y)])
                    .collect(),
            );
        }
        let trace = IndexedTrace::from_parts(vec![ExactRat::zero()], vec![snap], 0).unwrap();

        assert_eq!(eval_nra_plan(&direct_plan, &trace, 0, &[]), Ok(*expected));
        assert_eq!(eval_collapsed_core(&collapsed, &trace, 0, &[]).unwrap(), *expected);

        let conjs: Vec<String> = pts
            .iter()
            .map(|&(x, y)| format!("(= {y}.0 (+ (* u {x}.0) v))"))
            .collect();
        let rhs = if conjs.is_empty() {
            "true".to_string()
        } else {
            format!("(exists ((u Real) (v Real)) (and {}))", conjs.join(" "))
        };
        smt_checks.push((
            Vec::new(),
            if *expected { "true" } else { "false" }.to_string(),
            rhs,
        ));
    }
    assert_z3_nra_equiv_batch(&smt_checks);
}

#[test]
fn fmt_irrational_witness_universal_circle_rqc_and_z3() {
    let formula = make_circle_formula();
    let direct_plan = compile_nra(&formula).expect("compile circle directly");
    let collapsed = rqc_collapse_core(&formula).expect("no bound Tp in circle");
    assert!(is_no_ex_r(collapsed.try_formula().unwrap()));

    let cases: Vec<(Vec<(i64, i64)>, bool)> = vec![
        // r = sqrt(2) (irrational!) satisfies 1^2 + 1^2 = r^2 and (-1)^2 + 1^2 = r^2
        (vec![(1, 1), (-1, 1)], true),
        // Different radii sqrt(2) vs sqrt(5) -> false
        (vec![(1, 1), (1, 2)], false),
        // Empty P -> vacuously true
        (vec![], true),
    ];

    let mut smt_checks = Vec::new();
    for (pts, expected) in &cases {
        let mut snap = Snapshot::new();
        snap.insert(
            "P",
            pts.iter()
                .map(|&(x, y)| vec![ExactRat::from_i64(x), ExactRat::from_i64(y)])
                .collect(),
        );
        let trace = IndexedTrace::from_parts(vec![ExactRat::zero()], vec![snap], 0).unwrap();

        assert_eq!(eval_nra_plan(&direct_plan, &trace, 0, &[]), Ok(*expected));
        assert_eq!(eval_collapsed_core(&collapsed, &trace, 0, &[]).unwrap(), *expected);

        let mut conjs = vec!["(> r 0.0)".to_string()];
        for &(x, y) in pts {
            conjs.push(format!("(= (+ (* {x}.0 {x}.0) (* {y}.0 {y}.0)) (* r r))"));
        }
        smt_checks.push((
            Vec::new(),
            if *expected { "true" } else { "false" }.to_string(),
            format!("(exists ((r Real)) (and {}))", conjs.join(" ")),
        ));
    }
    assert_z3_nra_equiv_batch(&smt_checks);
}

#[test]
fn z3_nra_1d_roots_sturm_and_60_random_bool_nra() {
    let z2_minus_2 = UniPolyRat::from_coeffs(vec![
        ExactRat::from_i64(-2),
        ExactRat::zero(),
        ExactRat::one(),
    ]);
    let z2_minus_3 = UniPolyRat::from_coeffs(vec![
        ExactRat::from_i64(-3),
        ExactRat::zero(),
        ExactRat::one(),
    ]);
    let z3_minus_2z = UniPolyRat::from_coeffs(vec![
        ExactRat::zero(),
        ExactRat::from_i64(-2),
        ExactRat::zero(),
        ExactRat::one(),
    ]);
    let quintic = UniPolyRat::from_coeffs(vec![
        ExactRat::one(),
        ExactRat::from_i64(-5),
        ExactRat::zero(),
        ExactRat::zero(),
        ExactRat::zero(),
        ExactRat::one(),
    ]);

    // Fixed algebraic edge cases: irrational, negation, bounded interval, multiple, shared, zero poly, quintic
    assert_eq!(
        nra_decide_1(&BoolNRA::Atom {
            poly: z2_minus_2.clone(),
            op: CmpOp::Eq,
        }),
        Ok(true)
    );
    assert_eq!(
        nra_decide_1(&BoolNRA::Neg(Box::new(BoolNRA::Atom {
            poly: z2_minus_2.clone(),
            op: CmpOp::Ne,
        }))),
        Ok(true)
    );
    assert_eq!(
        nra_decide_1(&BoolNRA::Conj(
            Box::new(BoolNRA::Atom {
                poly: z2_minus_2.clone(),
                op: CmpOp::Eq,
            }),
            Box::new(BoolNRA::Conj(
                Box::new(BoolNRA::Atom {
                    poly: UniPolyRat::linear(ExactRat::new(-7, 5), ExactRat::one()),
                    op: CmpOp::Gt,
                }),
                Box::new(BoolNRA::Atom {
                    poly: UniPolyRat::linear(ExactRat::new(-3, 2), ExactRat::one()),
                    op: CmpOp::Lt,
                }),
            )),
        )),
        Ok(true)
    );
    assert_eq!(
        nra_decide_1(&BoolNRA::Conj(
            Box::new(BoolNRA::Atom {
                poly: z2_minus_2.clone(),
                op: CmpOp::Eq,
            }),
            Box::new(BoolNRA::Atom {
                poly: UniPolyRat::linear(ExactRat::new(-3, 2), ExactRat::one()),
                op: CmpOp::Gt,
            }),
        )),
        Ok(false)
    );
    assert_eq!(
        nra_decide_1(&BoolNRA::Atom {
            poly: z2_minus_2.mul(&z2_minus_2),
            op: CmpOp::Eq,
        }),
        Ok(true)
    );
    assert_eq!(
        nra_decide_1(&BoolNRA::Conj(
            Box::new(BoolNRA::Atom {
                poly: z3_minus_2z.clone(),
                op: CmpOp::Eq,
            }),
            Box::new(BoolNRA::Conj(
                Box::new(BoolNRA::Atom {
                    poly: z2_minus_2.clone(),
                    op: CmpOp::Eq,
                }),
                Box::new(BoolNRA::Atom {
                    poly: UniPolyRat::linear(ExactRat::zero(), ExactRat::one()),
                    op: CmpOp::Lt,
                }),
            )),
        )),
        Ok(true)
    );
    assert_eq!(
        nra_decide_1(&BoolNRA::Atom {
            poly: UniPolyRat::zero(),
            op: CmpOp::Eq,
        }),
        Ok(true)
    );
    assert_eq!(
        nra_decide_1(&BoolNRA::Atom {
            poly: quintic.clone(),
            op: CmpOp::Eq,
        }),
        Ok(true)
    );

    // Sturm ordered real root isolation & AlgebraicRoot arithmetic checks
    let roots_sq2 = isolate_ordered_real_roots(&z2_minus_2);
    assert_eq!(roots_sq2.len(), 2);
    assert_eq!(roots_sq2[0].sign_at_root(&z2_minus_2), Some(Sign3::Zero));
    assert_eq!(roots_sq2[1].sign_at_root(&z2_minus_2), Some(Sign3::Zero));
    assert_eq!(
        roots_sq2[0].sign_at_midpoint(&roots_sq2[1], &UniPolyRat::var_z()),
        Some(Sign3::Zero)
    ); // (-sqrt(2) + sqrt(2))/2 == 0!

    let roots_prod = isolate_ordered_real_roots(&z2_minus_2.mul(&z2_minus_3));
    assert_eq!(roots_prod.len(), 4);
    for w in roots_prod.windows(2) {
        assert_eq!(w[0].cmp_roots(&w[1]), std::cmp::Ordering::Less);
    }
    // Check (-sqrt(2) + sqrt(3)) / 2 > 0
    assert_eq!(
        roots_prod[1].sign_at_midpoint(&roots_prod[3], &UniPolyRat::var_z()),
        Some(Sign3::Pos)
    );
    // Check default_jth_root defaults to Exact(0) when out of range
    assert_eq!(
        default_jth_root(&z2_minus_2, 2),
        Some(AlgebraicRoot::Exact(ExactRat::zero()))
    );
    assert_eq!(
        roots_sq2[1]
            .add_rat(&ExactRat::one())
            .sign_at_root(&UniPolyRat::linear(
                ExactRat::from_i64(-2),
                ExactRat::one(),
            )),
        Some(Sign3::Pos) // sqrt(2) + 1 > 2
    );

    // Quintic `z^5 - 5z + 1` has 3 distinct real roots (~ -1.54, ~ 0.20, ~ 1.44)
    let q_roots = isolate_ordered_real_roots(&quintic);
    assert_eq!(q_roots.len(), 3);
    for r in &q_roots {
        assert_eq!(r.sign_at_root(&quintic), Some(Sign3::Zero));
    }

    // Explicit `hormander_table_1d` check on shared / repeated roots:
    // `z^2 - 2`, `(z^2 - 2)^2`, `z^3 - 2z`
    let tbl = hormander_table_1d(&[
        z2_minus_2.clone(),
        z2_minus_2.mul(&z2_minus_2),
        z3_minus_2z.clone(),
    ])
    .expect("valid polynomials yield exact Hörmander table");
    // At `-sqrt(2)`, `(z^2-2, (z^2-2)^2, z^3-2z) = (Zero, Zero, Zero)`.
    assert!(tbl.contains(&vec![Sign3::Zero, Sign3::Zero, Sign3::Zero]));
    // At `0`, `(z^2-2, (z^2-2)^2, z^3-2z) = (Neg, Pos, Zero)`.
    assert!(tbl.contains(&vec![Sign3::Neg, Sign3::Pos, Sign3::Zero]));
    // `(z^2 - 2)^2` never takes `Neg` anywhere.
    assert!(tbl.iter().all(|row| row[1] != Sign3::Neg));

    // 60 randomized BoolNRA formulas against Z3 QF_NRA
    let mut rng = Lcg(0xA11C_E057_900D_BEEF);
    let ops = [CmpOp::Eq, CmpOp::Ne, CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge];
    let mut smt_queries = Vec::new();
    let mut rust_results = Vec::new();

    for case_idx in 0..60 {
        let mut atoms = Vec::new();
        for _ in 0..3 {
            let deg = rng.gen_range(0, 4) as usize;
            let mut coeffs = Vec::with_capacity(deg + 1);
            for _ in 0..=deg {
                coeffs.push(rng.gen_rat(3));
            }
            let poly = UniPolyRat::from_coeffs(coeffs);
            let op = ops[(rng.next_u32() as usize) % ops.len()];
            let atom = BoolNRA::Atom { poly, op };
            atoms.push(if rng.gen_range(0, 3) == 0 {
                BoolNRA::Neg(Box::new(atom))
            } else {
                atom
            });
        }
        let phi = match case_idx % 3 {
            0 => BoolNRA::Conj(
                Box::new(atoms[0].clone()),
                Box::new(BoolNRA::Conj(Box::new(atoms[1].clone()), Box::new(atoms[2].clone()))),
            ),
            1 => BoolNRA::Disj(
                Box::new(BoolNRA::Conj(Box::new(atoms[0].clone()), Box::new(atoms[1].clone()))),
                Box::new(atoms[2].clone()),
            ),
            _ => BoolNRA::Conj(
                Box::new(BoolNRA::Disj(Box::new(atoms[0].clone()), Box::new(atoms[1].clone()))),
                Box::new(atoms[2].clone()),
            ),
        };
        rust_results.push(nra_decide_1(&phi).unwrap());
        smt_queries.push(bool_nra_smt(&phi, "z"));
    }

    let z3_out = run_z3_qf_nra_batch(&smt_queries);
    assert_eq!(z3_out.len(), rust_results.len());
    for (i, (r, z)) in rust_results.iter().zip(z3_out.iter()).enumerate() {
        assert_eq!(
            *z,
            Some(*r),
            "1D BoolNRA mismatch at case {i}: rust={r}, z3={z:?}, smt={}",
            smt_queries[i]
        );
    }
}

#[test]
fn z3_nra_deferred_quantifier_reduces_only_one_power_of_its_binder() {
    fn power(var: usize, n: usize) -> Poly {
        (1..n).fold(Poly::var(var), |p, _| p.mul(Poly::var(var)))
    }
    let ex = |body| CoreFormula::ExR(Box::new(body));
    let eq = |lhs, rhs| CoreFormula::Atom(ArithAtom::new(CmpOp::Eq, lhs, rhs));
    let plan = |source| compile_nra(&source).unwrap();
    let zero = Poly::constant(ExactRat::zero());
    let odd = plan(ex(eq(power(0, 5), Poly::var(1))));
    let even = plan(ex(eq(power(0, 4), Poly::var(1))));
    let mixed = plan(ex(eq(power(0, 4).sub(power(0, 2)), Poly::var(1))));
    let free_power = plan(ex(eq(power(0, 4), power(1, 3))));
    let parameter = plan(ex(eq(
        Poly::var(1)
            .mul(power(0, 4))
            .add(Poly::var(2).mul(power(0, 4))),
        Poly::var(3),
    )));
    // This inner binder is instantiated while the outer binder is still
    // symbolic. Variable two denotes the caller's free parameter in the body.
    let nested = plan(ex(ex(CoreFormula::Conj(
        Box::new(eq(power(0, 2), Poly::var(1))),
        Box::new(eq(Poly::var(1), Poly::var(2))),
    ))));
    // A canceled free variable still occupies its original environment slot.
    let canceled = plan(ex(eq(power(0, 3).add(Poly::var(1).sub(Poly::var(1))), zero)));

    let fixture = IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
    let cases = [
        (
            "odd negative image",
            &odd,
            vec![ExactRat::from_i64(-32)],
            "(exists ((x Real)) (= (* x x x x x) (- 32)))",
            true,
        ),
        (
            "even negative image",
            &even,
            vec![ExactRat::from_i64(-16)],
            "(exists ((x Real)) (= (* x x x x) (- 16)))",
            false,
        ),
        (
            "even positive image",
            &even,
            vec![ExactRat::from_i64(16)],
            "(exists ((x Real)) (= (* x x x x) 16))",
            true,
        ),
        (
            "even zero image",
            &even,
            vec![ExactRat::zero()],
            "(exists ((x Real)) (= (* x x x x) 0))",
            true,
        ),
        (
            "mixed lower endpoint",
            &mixed,
            vec![ExactRat::new(-1, 4)],
            "(exists ((x Real)) (= (- (* x x x x) (* x x)) (- (/ 1 4))))",
            true,
        ),
        (
            "mixed below lower endpoint",
            &mixed,
            vec![ExactRat::from_i64(-1)],
            "(exists ((x Real)) (= (- (* x x x x) (* x x)) (- 1)))",
            false,
        ),
        (
            "negative free power",
            &free_power,
            vec![ExactRat::from_i64(-2)],
            "(exists ((x Real)) (let ((a (- 2))) (= (* x x x x) (* a a a))))",
            false,
        ),
        (
            "positive free power",
            &free_power,
            vec![ExactRat::from_i64(2)],
            "(exists ((x Real)) (let ((a 2)) (= (* x x x x) (* a a a))))",
            true,
        ),
        (
            "negative total coefficient",
            &parameter,
            vec![
                ExactRat::from_i64(-2),
                ExactRat::one(),
                ExactRat::from_i64(-16),
            ],
            "(exists ((x Real)) (= (+ (* (- 2) x x x x) (* x x x x)) (- 16)))",
            true,
        ),
        (
            "zero total coefficient",
            &parameter,
            vec![ExactRat::from_i64(-1), ExactRat::one(), ExactRat::one()],
            "(exists ((x Real)) (= (+ (* (- 1) x x x x) (* x x x x)) 1))",
            false,
        ),
        (
            "nested negative target",
            &nested,
            vec![ExactRat::from_i64(-1)],
            "(exists ((y Real)) (exists ((x Real)) (and (= (* x x) y) (= y (- 1)))))",
            false,
        ),
        (
            "nested positive target",
            &nested,
            vec![ExactRat::from_i64(2)],
            "(exists ((y Real)) (exists ((x Real)) (and (= (* x x) y) (= y 2))))",
            true,
        ),
        (
            "cancelled free value",
            &canceled,
            vec![ExactRat::from_i64(-9)],
            "(exists ((x Real)) (let ((a (- 9))) (= (+ (* x x x) (- a a)) 0)))",
            true,
        ),
    ];
    let mut script = String::from("(set-logic NRA)\n(set-option :timeout 5000)\n");
    for (_, _, _, formula, _) in &cases {
        script.push_str(&format!(
            "(push 1)\n(assert {formula})\n(check-sat)\n(pop 1)\n"
        ));
    }
    let z3 = run_z3_lines(&script);
    assert_eq!(z3.len(), cases.len());
    for ((name, plan, environment, _, expected), answer) in cases.into_iter().zip(z3) {
        assert_eq!(
            eval_nra_plan(plan, &fixture, 0, &environment),
            Ok(expected),
            "{name}"
        );
        assert_eq!(answer, if expected { "sat" } else { "unsat" }, "{name}");
    }
    assert_eq!(
        eval_nra_plan(&canceled, &fixture, 0, &[]),
        Err(NraEvalError::MalformedEnv),
    );
}

#[test]
fn z3_nra_open_param_symbolic_elim_equiv() {
    let mut queries: Vec<(Vec<String>, String, String)> = Vec::new();

    // 1. Quadratic discriminant: ∃z. a*z^2 + b*z + c = 0  (Var(0)=z, Var(1)=a, Var(2)=b, Var(3)=c)
    let quad = QFPolyFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::var(1)
            .mul(Poly::var(0).mul(Poly::var(0)))
            .add(Poly::var(2).mul(Poly::var(0)))
            .add(Poly::var(3)),
        Poly::constant(ExactRat::zero()),
    ));
    let quad_elim = quad.symbolic_elim_nra_1();
    queries.push((
        vec!["a".to_string(), "b".to_string(), "c".to_string()],
        format!("(exists ((z Real)) {})", qf_poly_smt(&quad, &["z", "a", "b", "c"])),
        qf_poly_smt(&quad_elim, &["a", "b", "c"]),
    ));
    // Verify degree drop a = 0, b = 0, c = 1 -> false vs c = 0 -> true
    assert_eq!(
        quad_elim.eval_rat(&[ExactRat::zero(), ExactRat::zero(), ExactRat::one()]),
        Some(false)
    );
    assert_eq!(
        quad_elim.eval_rat(&[ExactRat::zero(), ExactRat::zero(), ExactRat::zero()]),
        Some(true)
    );
    assert_eq!(
        quad_elim.eval_rat(&[ExactRat::one(), ExactRat::from_i64(2), ExactRat::one()]),
        Some(true)
    );

    // 2. ∃z. z^2 = u ∧ z >= v  (Var(0)=z, Var(1)=u, Var(2)=v)
    let sqrt_ge = QFPolyFormula::Conj(
        Box::new(QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(0).mul(Poly::var(0)),
            Poly::var(1),
        ))),
        Box::new(QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Ge,
            Poly::var(0),
            Poly::var(2),
        ))),
    );
    let sqrt_ge_elim = sqrt_ge.symbolic_elim_nra_1();
    queries.push((
        vec!["u".to_string(), "v".to_string()],
        format!("(exists ((z Real)) {})", qf_poly_smt(&sqrt_ge, &["z", "u", "v"])),
        qf_poly_smt(&sqrt_ge_elim, &["u", "v"]),
    ));

    // 3. Circle-line 2-binder: ∃x ∃z. x^2 + z^2 = 1 ∧ x + z = u  (Var(0)=z, Var(1)=x, Var(2)=u)
    let circle_line = QFPolyFormula::Conj(
        Box::new(QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(1)
                .mul(Poly::var(1))
                .add(Poly::var(0).mul(Poly::var(0))),
            Poly::constant(ExactRat::one()),
        ))),
        Box::new(QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(1).add(Poly::var(0)),
            Poly::var(2),
        ))),
    );
    let cl_elim = circle_line.symbolic_elim_nra_many(2);
    queries.push((
        vec!["u".to_string()],
        format!(
            "(exists ((x Real) (z Real)) {})",
            qf_poly_smt(&circle_line, &["z", "x", "u"])
        ),
        qf_poly_smt(&cl_elim, &["u"]),
    ));

    // 4. 25 randomized 1/2-binder parametric formulas
    let mut rng = Lcg(0x5EED_F00D_2026_0025);
    let ops = [CmpOp::Eq, CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge];
    for idx in 0..25 {
        let binders = if idx < 18 { 1 } else { 2 };
        let free_count = 2usize;
        let total = binders + free_count;
        let mut atoms = Vec::new();
        for _ in 0..2 {
            let mut acc = Poly::constant(rng.gen_rat(2));
            // Add a degree-1 or degree-2 term in Var(0) with parametric or constant coeff
            let c2 = if rng.gen_range(0, 1) == 0 {
                Poly::constant(rng.gen_rat(2))
            } else {
                Poly::var(total - 1)
            };
            if rng.gen_range(0, 2) == 0 {
                acc = acc.add(c2.mul(Poly::var(0).mul(Poly::var(0))));
            }
            let c1 = Poly::var(binders);
            acc = acc.add(c1.mul(Poly::var(0)));
            if binders == 2 {
                acc = acc.add(Poly::var(1).mul(Poly::var(0)));
            }
            let op = ops[(rng.next_u32() as usize) % ops.len()];
            atoms.push(QFPolyFormula::Atom(ArithAtom::new(
                op,
                acc,
                Poly::constant(rng.gen_rat(2)),
            )));
        }
        let matrix = if idx % 3 == 0 {
            QFPolyFormula::Disj(Box::new(atoms[0].clone()), Box::new(atoms[1].clone()))
        } else {
            QFPolyFormula::Conj(Box::new(atoms[0].clone()), Box::new(atoms[1].clone()))
        };
        let elim = matrix.symbolic_elim_nra_many(binders);
        let free_names = vec!["u".to_string(), "v".to_string()];
        let all_names: Vec<&str> = if binders == 1 {
            vec!["z", "u", "v"]
        } else {
            vec!["z", "x", "u", "v"]
        };
        let quant = if binders == 1 {
            format!("(exists ((z Real)) {})", qf_poly_smt(&matrix, &all_names))
        } else {
            format!("(exists ((x Real) (z Real)) {})", qf_poly_smt(&matrix, &all_names))
        };
        queries.push((free_names, quant, qf_poly_smt(&elim, &["u", "v"])));
    }

    assert_z3_nra_equiv_batch(&queries);
}

#[test]
fn z3_nra_two_sided_temporal_and_tp_base_idx() {
    let mut s0 = Snapshot::new();
    s0.insert("Q", vec![vec![ExactRat::from_i64(1)]]);
    let mut s1 = Snapshot::new();
    s1.insert("P", vec![vec![ExactRat::from_i64(2)]]);
    let mut s2 = Snapshot::new();
    s2.insert("R", vec![vec![ExactRat::from_i64(3)]]);

    let trace = IndexedTrace::from_parts(
        vec![ExactRat::zero(), ExactRat::from_i64(2), ExactRat::from_i64(5)],
        vec![s0, s1, s2],
        100,
    )
    .unwrap();

    // 1. Irrational witness shared across past `Once([0, 5])`:
    //    ∃z. z^2 = 2 ∧ Once([0, 5], ∃a ∈ adom. Q(a) ∧ z > a)  (true at i=1: a=1, √2 > 1)
    let iv05 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let once_witness = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(0).mul(Poly::var(0)),
            Poly::constant(ExactRat::from_i64(2)),
        ))),
        Box::new(CoreFormula::Once(
            iv05.clone(),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Rel {
                    rel: "Q".to_string(),
                    args: vec![0],
                }),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Gt,
                    Poly::var(1),
                    Poly::var(0),
                ))),
            )))),
        )),
    )));
    let plan_once = compile_nra(&once_witness).unwrap();
    assert_eq!(eval_nra_plan(&plan_once, &trace, 1, &[]), Ok(true));
    let collapsed_once = rqc_collapse_core(&once_witness).expect("no bound Tp");
    assert!(is_no_ex_r(collapsed_once.try_formula().unwrap()));
    assert!(eval_collapsed_core(&collapsed_once, &trace, 1, &[]).unwrap());

    // 2. Future `Eventually([1, 4], ...)` with irrational witness z^2 = 5 ∧ z < a (=3)
    let iv14 = Interval::closed(ExactRat::one(), ExactRat::from_i64(4));
    let ev_witness = CoreFormula::Eventually(
        iv14.clone(),
        Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0).mul(Poly::var(0)),
                Poly::constant(ExactRat::from_i64(5)),
            ))),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Rel {
                    rel: "R".to_string(),
                    args: vec![0],
                }),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Lt,
                    Poly::var(1),
                    Poly::var(0),
                ))),
            )))),
        )))),
    );
    let plan_ev = compile_nra(&ev_witness).unwrap();
    assert_eq!(eval_nra_plan(&plan_ev, &trace, 1, &[]), Ok(true));
    assert_eq!(eval_nra_plan(&plan_ev, &trace, 2, &[]), Ok(false)); // no j > 2

    // 3. `Since([0, 5], P(a) -> z < a, Q(b) ∧ z > b)` with z^2 = 2 (√2 ∈ (1, 2) -> true at i=1!)
    let since_f = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(0).mul(Poly::var(0)),
            Poly::constant(ExactRat::from_i64(2)),
        ))),
        Box::new(CoreFormula::Since(
            iv05.clone(),
            Box::new(CoreFormula::Neg(Box::new(CoreFormula::ExAdom(Box::new(
                CoreFormula::Conj(
                    Box::new(CoreFormula::Rel {
                        rel: "P".to_string(),
                        args: vec![0],
                    }),
                    Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom::new(
                        CmpOp::Lt,
                        Poly::var(1),
                        Poly::var(0),
                    ))))),
                ),
            ))))),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Rel {
                    rel: "Q".to_string(),
                    args: vec![0],
                }),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Gt,
                    Poly::var(1),
                    Poly::var(0),
                ))),
            )))),
        )),
    )));
    assert_eq!(eval_nra_plan(&compile_nra(&since_f).unwrap(), &trace, 1, &[]), Ok(true));
    // At i=2, R replaces P and Q isn't at i=2, P isn't at i=2 -> still holds? Wait: P at k=2 is false?
    // `P(a) -> z < a` holds vacuously when `P` is empty at k=2! So `Since` holds at i=2 too.
    assert_eq!(eval_nra_plan(&compile_nra(&since_f).unwrap(), &trace, 2, &[]), Ok(true));

    // 4. `Tp` with `base_idx = 100`: at i=1, global_idx = 101, 101^2 = 10201
    let tp_nra = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Tp(0)),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(0).mul(Poly::var(0)),
            Poly::constant(ExactRat::from_i64(10201)),
        ))),
    )));
    let plan_tp = compile_nra(&tp_nra).unwrap();
    assert_eq!(eval_nra_plan(&plan_tp, &trace, 0, &[]), Ok(false));
    assert_eq!(eval_nra_plan(&plan_tp, &trace, 1, &[]), Ok(true));
    assert_eq!(eval_nra_plan(&plan_tp, &trace, 2, &[]), Ok(false));

    // 5. Error checks (`CompileError` does NOT reject NonAffineProduct in compile_nra)
    assert_eq!(
        compile_nra(&CoreFormula::Once(
            Interval::unbounded(ExactRat::zero(), false),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::constant(ExactRat::zero()),
                Poly::constant(ExactRat::zero()),
            ))),
        )),
        Err(CompileError::UnboundedHorizon)
    );
    assert_eq!(
        compile_nra(&CoreFormula::ExAdom(Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(0),
            Poly::constant(ExactRat::zero()),
        ))))),
        Err(CompileError::UnguardedAdom)
    );
}

// ============================================================================
// Lightweight Benchmark JSON Parser for `suite2/{q_cross_since, q_split_lia}.json`
// ============================================================================

#[derive(Debug, Clone)]
enum JsonVal {
    Num(i64),
    Str(String),
    Bool(bool),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

impl JsonVal {
    fn get(&self, key: &str) -> &JsonVal {
        let JsonVal::Obj(entries) = self else {
            panic!("expected object for key {key}");
        };
        entries
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
            .unwrap_or_else(|| panic!("missing key {key}"))
    }

    fn as_str(&self) -> &str {
        let JsonVal::Str(s) = self else {
            panic!("expected string");
        };
        s
    }

    fn as_i64(&self) -> i64 {
        match self {
            JsonVal::Num(n) => *n,
            JsonVal::Str(s) => s.parse().expect("numeric string"),
            _ => panic!("expected integer"),
        }
    }

    fn as_bool(&self) -> bool {
        let JsonVal::Bool(b) = self else {
            panic!("expected bool");
        };
        *b
    }

    fn as_arr(&self) -> &[JsonVal] {
        let JsonVal::Arr(a) = self else {
            panic!("expected array");
        };
        a
    }
}

fn parse_json(src: &str) -> JsonVal {
    struct Parser<'a> {
        bytes: &'a [u8],
        pos: usize,
    }
    impl<'a> Parser<'a> {
        fn skip_ws(&mut self) {
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
                self.pos += 1;
            }
        }
        fn parse_str(&mut self) -> String {
            assert_eq!(self.bytes[self.pos], b'"');
            self.pos += 1;
            let start = self.pos;
            while self.bytes[self.pos] != b'"' {
                self.pos += 1;
            }
            let s = std::str::from_utf8(&self.bytes[start..self.pos])
                .unwrap()
                .to_string();
            self.pos += 1;
            s
        }
        fn parse_val(&mut self) -> JsonVal {
            self.skip_ws();
            match self.bytes[self.pos] {
                b'{' => {
                    self.pos += 1;
                    let mut items = Vec::new();
                    self.skip_ws();
                    if self.bytes[self.pos] == b'}' {
                        self.pos += 1;
                        return JsonVal::Obj(items);
                    }
                    loop {
                        self.skip_ws();
                        let k = self.parse_str();
                        self.skip_ws();
                        assert_eq!(self.bytes[self.pos], b':');
                        self.pos += 1;
                        let v = self.parse_val();
                        items.push((k, v));
                        self.skip_ws();
                        if self.bytes[self.pos] == b',' {
                            self.pos += 1;
                        } else {
                            assert_eq!(self.bytes[self.pos], b'}');
                            self.pos += 1;
                            break;
                        }
                    }
                    JsonVal::Obj(items)
                }
                b'[' => {
                    self.pos += 1;
                    let mut items = Vec::new();
                    self.skip_ws();
                    if self.bytes[self.pos] == b']' {
                        self.pos += 1;
                        return JsonVal::Arr(items);
                    }
                    loop {
                        items.push(self.parse_val());
                        self.skip_ws();
                        if self.bytes[self.pos] == b',' {
                            self.pos += 1;
                        } else {
                            assert_eq!(self.bytes[self.pos], b']');
                            self.pos += 1;
                            break;
                        }
                    }
                    JsonVal::Arr(items)
                }
                b'"' => JsonVal::Str(self.parse_str()),
                b't' => {
                    self.pos += 4;
                    JsonVal::Bool(true)
                }
                b'f' => {
                    self.pos += 5;
                    JsonVal::Bool(false)
                }
                _ => {
                    let start = self.pos;
                    if self.bytes[self.pos] == b'-' {
                        self.pos += 1;
                    }
                    while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                        self.pos += 1;
                    }
                    let n = std::str::from_utf8(&self.bytes[start..self.pos])
                        .unwrap()
                        .parse()
                        .unwrap();
                    JsonVal::Num(n)
                }
            }
        }
    }
    let mut p = Parser {
        bytes: src.as_bytes(),
        pos: 0,
    };
    p.parse_val()
}

fn parse_cmp(s: &str) -> CmpOp {
    match s.to_ascii_lowercase().as_str() {
        "eq" => CmpOp::Eq,
        "ne" => CmpOp::Ne,
        "lt" => CmpOp::Lt,
        "le" => CmpOp::Le,
        "gt" => CmpOp::Gt,
        "ge" => CmpOp::Ge,
        other => panic!("unknown cmp op {other}"),
    }
}

fn parse_core_poly(v: &JsonVal) -> Poly {
    match v.get("kind").as_str() {
        "var" => Poly::var(v.get("id").as_i64() as usize),
        "const" => Poly::constant(ExactRat::from_i64(v.get("value").as_i64())),
        other => panic!("unexpected poly kind {other}"),
    }
}

fn parse_core_formula(v: &JsonVal) -> CoreFormula {
    match v.get("kind").as_str() {
        "ex_r" => CoreFormula::ExR(Box::new(parse_core_formula(v.get("inner")))),
        "ex_adom" => CoreFormula::ExAdom(Box::new(parse_core_formula(v.get("inner")))),
        "neg" => CoreFormula::Neg(Box::new(parse_core_formula(v.get("inner")))),
        "conj" => CoreFormula::Conj(
            Box::new(parse_core_formula(v.get("lhs"))),
            Box::new(parse_core_formula(v.get("rhs"))),
        ),
        "since" => {
            let iv = v.get("interval");
            let interval = Interval {
                left: ExactRat::from_i64(iv.get("left").as_i64()),
                right: RightBound::Finite(ExactRat::from_i64(iv.get("right").as_i64())),
                left_open: iv.get("left_open").as_bool(),
                right_open: iv.get("right_open").as_bool(),
            };
            CoreFormula::Since(
                interval,
                Box::new(parse_core_formula(v.get("lhs"))),
                Box::new(parse_core_formula(v.get("rhs"))),
            )
        }
        "rel" => CoreFormula::Rel {
            rel: v.get("rel").as_str().to_string(),
            args: v
                .get("args")
                .as_arr()
                .iter()
                .map(|x| x.as_i64() as usize)
                .collect(),
        },
        "atom" => CoreFormula::Atom(ArithAtom::new(
            parse_cmp(v.get("op").as_str()),
            parse_core_poly(v.get("lhs")),
            parse_core_poly(v.get("rhs")),
        )),
        other => panic!("unexpected CoreFormula kind {other}"),
    }
}

fn parse_int_poly(v: &JsonVal) -> IntPoly {
    let constant = ExactInt::from_i64(v.get("constant").as_i64());
    let mut acc = IntPoly::constant(constant);
    for term in v.get("terms").as_arr() {
        let pair = term.as_arr();
        let var_id = pair[0].as_i64() as usize;
        let coeff = ExactInt::from_i64(pair[1].as_i64());
        acc = acc.add(IntPoly::constant(coeff).mul(IntPoly::var(var_id)));
    }
    acc
}

fn parse_int_formula(v: &JsonVal) -> IntFormula {
    match v.get("op").as_str() {
        "ExZ" => IntFormula::ExZ(Box::new(parse_int_formula(v.get("body")))),
        "ExAdom" => IntFormula::ExAdom(Box::new(parse_int_formula(v.get("body")))),
        "Neg" => IntFormula::Neg(Box::new(parse_int_formula(v.get("sub")))),
        "Conj" => IntFormula::Conj(
            Box::new(parse_int_formula(v.get("lhs"))),
            Box::new(parse_int_formula(v.get("rhs"))),
        ),
        "Once" => {
            let iv = v.get("interval");
            let interval = Interval {
                left: ExactRat::from_i64(iv.get("lower").as_i64()),
                right: RightBound::Finite(ExactRat::from_i64(iv.get("upper").as_i64())),
                left_open: iv.get("left_open").as_bool(),
                right_open: iv.get("right_open").as_bool(),
            };
            IntFormula::Once(interval, Box::new(parse_int_formula(v.get("sub"))))
        }
        "Rel" => IntFormula::Rel {
            rel: format!("R{}", v.get("rel").as_i64()),
            args: v
                .get("vars")
                .as_arr()
                .iter()
                .map(|x| x.as_i64() as usize)
                .collect(),
        },
        "Congr" => IntFormula::Atom(IntArithAtom::congr(
            parse_int_poly(v.get("poly")),
            v.get("modulus").as_i64() as usize,
            ExactInt::from_i64(v.get("remainder").as_i64()),
        )),
        "IntCmp" => IntFormula::Atom(IntArithAtom::cmp(
            parse_cmp(v.get("cmp").as_str()),
            parse_int_poly(v.get("poly")),
            IntPoly::constant(ExactInt::zero()),
        )),
        other => panic!("unexpected IntFormula op {other}"),
    }
}

#[test]
fn online_classifier_suite2_and_structural_cases() {
    // 1. Real policy files from benchmarks/policies/suite2/
    //    `q_cross_since.json` has positive two-sided `ExAdom(Auth(lo, hi) ∧ lo <= x <= hi)`
    //    whose union over multi-row `Auth` can be non-convex; static classifier conservatively
    //    falls back to `GeneralFallback`, while `extract_shared_since_template` supports dynamic
    //    per-event convexity routing.
    let q_cross_json = include_str!("../../../../benchmarks/policies/suite2/q_cross_since.json");
    let q_cross = parse_core_formula(&parse_json(q_cross_json));
    assert_eq!(classify_lra_online(&q_cross), OnlineLraClass::GeneralFallback);
    let q_cross_tmpl = extract_shared_since_template(&q_cross)
        .expect("q_cross_since.json must extract as dynamic SharedSinceTemplate");

    let mut snap_convex = Snapshot::new();
    snap_convex.insert("Action", vec![vec![ExactRat::from_i64(2)]]);
    snap_convex.insert(
        "Auth",
        vec![
            vec![ExactRat::from_i64(1), ExactRat::from_i64(3)],
            vec![ExactRat::from_i64(2), ExactRat::from_i64(5)],
        ],
    );
    let (lhs_w, rhs_w) = q_cross_tmpl
        .eval_convex_at_event(&snap_convex, 0, &[])
        .expect("overlapping Auth intervals merge to [1, 5]");
    assert_eq!(
        lhs_w,
        RuntimeConvexWitness::Interval(RuntimeRatInterval {
            lower: Some(RuntimeRatBound {
                value: ExactRat::from_i64(2),
                strict: false
            }),
            upper: None,
        })
    );
    assert_eq!(
        rhs_w,
        RuntimeConvexWitness::Interval(RuntimeRatInterval {
            lower: Some(RuntimeRatBound {
                value: ExactRat::from_i64(1),
                strict: false
            }),
            upper: Some(RuntimeRatBound {
                value: ExactRat::from_i64(5),
                strict: false
            }),
        })
    );

    let mut snap_nonconvex = Snapshot::new();
    snap_nonconvex.insert("Action", vec![vec![ExactRat::from_i64(0)]]);
    snap_nonconvex.insert(
        "Auth",
        vec![
            vec![ExactRat::from_i64(1), ExactRat::from_i64(2)],
            vec![ExactRat::from_i64(5), ExactRat::from_i64(6)],
        ],
    );
    assert!(
        q_cross_tmpl
            .eval_convex_at_event(&snap_nonconvex, 0, &[])
            .is_none(),
        "disconnected Auth intervals [1,2] ∪ [5,6] must trigger non-convex fallback"
    );

    let q_split_json = include_str!("../../../../benchmarks/policies/suite2/q_split_lia.json");
    let q_split_root = parse_json(q_split_json);
    let q_split = parse_int_formula(q_split_root.get("formula"));
    assert_eq!(classify_lia_online(&q_split), OnlineLiaClass::LiaHellyWindow);

    // 2. Lower-only `Since` with `0 ∈ I` -> OneSidedSharedSince; with `0 ∉ I` -> TwoSidedSharedSince
    let iv_0_5 = Interval::closed(ExactRat::zero(), ExactRat::from_i64(5));
    let iv_1_5 = Interval::closed(ExactRat::one(), ExactRat::from_i64(5));
    let one_sided_body = |iv: Interval| {
        CoreFormula::ExR(Box::new(CoreFormula::Since(
            iv,
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Rel {
                    rel: "Action".to_string(),
                    args: vec![0],
                }),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Ge,
                    Poly::var(1),
                    Poly::var(0),
                ))),
            )))),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Rel {
                    rel: "Auth".to_string(),
                    args: vec![0],
                }),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Gt,
                    Poly::var(1),
                    Poly::var(0),
                ))),
            )))),
        )))
    };
    assert_eq!(
        classify_lra_online(&one_sided_body(iv_0_5.clone())),
        OnlineLraClass::OneSidedSharedSince
    );
    assert_eq!(
        classify_lra_online(&one_sided_body(iv_1_5.clone())),
        OnlineLraClass::TwoSidedSharedSince
    );

    // 3. LRA `[0, W]` negated `Once(ExAdom)` 1D Helly window
    let lra_helly = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
        iv_0_5.clone(),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "Guard".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Neg(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Ge,
                    Poly::var(1),
                    Poly::var(0),
                ))),
                Box::new(CoreFormula::Atom(ArithAtom::new(
                    CmpOp::Ne,
                    Poly::var(1),
                    Poly::constant(ExactRat::zero()),
                ))),
            )))),
        )))),
    )))));
    assert_eq!(classify_lra_online(&lra_helly), OnlineLraClass::LraHellyWindow);

    // 4. Propositional past `Since` (`0 ∈ I` vs `0 ∉ I`)
    let prop_lra = |iv: Interval| {
        CoreFormula::Since(
            iv,
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Rel {
                rel: "A".to_string(),
                args: vec![0],
            }))),
            Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Rel {
                rel: "B".to_string(),
                args: vec![0],
            }))),
        )
    };
    assert_eq!(
        classify_lra_online(&prop_lra(iv_0_5.clone())),
        OnlineLraClass::PropSinceZeroIn
    );
    assert_eq!(
        classify_lra_online(&prop_lra(iv_1_5.clone())),
        OnlineLraClass::PropSinceGeneral
    );

    let prop_lia = |iv: Interval| {
        IntFormula::Since(
            iv,
            Box::new(IntFormula::ExAdom(Box::new(IntFormula::Rel {
                rel: "A".to_string(),
                args: vec![0],
            }))),
            Box::new(IntFormula::ExAdom(Box::new(IntFormula::Rel {
                rel: "B".to_string(),
                args: vec![0],
            }))),
        )
    };
    assert_eq!(
        classify_lia_online(&prop_lia(iv_0_5.clone())),
        OnlineLiaClass::PropSinceZeroIn
    );
    assert_eq!(
        classify_lia_online(&prop_lia(iv_1_5.clone())),
        OnlineLiaClass::PropSinceGeneral
    );

    // 5. Fallback cases: future operators, NRA nonlinearities, alternating quantifiers
    let future_lra = CoreFormula::Eventually(
        iv_0_5.clone(),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Rel {
            rel: "A".to_string(),
            args: vec![0],
        }))),
    );
    assert_eq!(classify_lra_online(&future_lra), OnlineLraClass::GeneralFallback);

    let nonlinear_lra = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
        iv_0_5.clone(),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(0).mul(Poly::var(0)),
            Poly::constant(ExactRat::from_i64(2)),
        ))))),
    )))));
    assert_eq!(classify_lra_online(&nonlinear_lra), OnlineLraClass::GeneralFallback);

    let alt_lra = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::ExR(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Lt,
            Poly::var(1),
            Poly::var(0),
        ))),
    )))));
    assert_eq!(classify_lra_online(&alt_lra), OnlineLraClass::GeneralFallback);

    let coupled_adom_lia = IntFormula::ExAdom(Box::new(IntFormula::Once(
        iv_0_5.clone(),
        Box::new(IntFormula::Rel {
            rel: "A".to_string(),
            args: vec![0],
        }),
    )));
    assert_eq!(classify_lia_online(&coupled_adom_lia), OnlineLiaClass::GeneralFallback);

    // 6. Finding #4-core regressions:
    //    (a) `β(x) = ∃y ∈ adom. R(y) ∧ x = y` must classify as GeneralFallback (not SharedSince),
    //        and trace evaluation returns `false` on disconnected `R={0, 2}` -> `α: x = 1`.
    let nonconvex_eq_since = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv_0_5.clone(),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::var(0),
            Poly::constant(ExactRat::one()),
        ))),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "R".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    )));
    assert_eq!(
        classify_lra_online(&nonconvex_eq_since),
        OnlineLraClass::GeneralFallback
    );
    let tmpl_eq = extract_shared_since_template(&nonconvex_eq_since).unwrap();
    let mut s_r02 = Snapshot::new();
    s_r02.insert(
        "R",
        vec![
            vec![ExactRat::zero()],
            vec![ExactRat::from_i64(2)],
        ],
    );
    let s_r_empty = Snapshot::new();
    assert!(tmpl_eq.eval_convex_at_event(&s_r02, 0, &[]).is_none());
    let trace_r02 = IndexedTrace::from_parts(
        vec![ExactRat::zero(), ExactRat::one()],
        vec![s_r02, s_r_empty],
        0,
    )
    .unwrap();
    assert!(!eval_plan(&compile_lra(&nonconvex_eq_since).unwrap(), &trace_r02, 1, &[]));
    assert_eq!(
        eval_nra_plan(&compile_nra(&nonconvex_eq_since).unwrap(), &trace_r02, 1, &[]),
        Ok(false)
    );

    //    (b) `Disj` producing disconnected witness sets `(x = 0) ∨ (x = 2)` -> GeneralFallback.
    let disj_since = CoreFormula::ExR(Box::new(CoreFormula::Since(
        iv_0_5.clone(),
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Ge,
            Poly::var(0),
            Poly::constant(ExactRat::zero()),
        ))),
        Box::new(CoreFormula::Disj(
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0),
                Poly::constant(ExactRat::zero()),
            ))),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0),
                Poly::constant(ExactRat::from_i64(2)),
            ))),
        )),
    )));
    assert_eq!(classify_lra_online(&disj_since), OnlineLraClass::GeneralFallback);

    //    (c) LIA negated congruence `k ≢ 0 (mod 3)` -> GeneralFallback (top-level & inside ¬Once).
    let neg_congr_top = IntFormula::ExZ(Box::new(IntFormula::Conj(
        Box::new(IntFormula::Neg(Box::new(IntFormula::Atom(IntArithAtom::congr(
            IntPoly::var(0),
            3,
            ExactInt::zero(),
        ))))),
        Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
            iv_0_5.clone(),
            Box::new(IntFormula::Atom(IntArithAtom::cmp(
                CmpOp::Lt,
                IntPoly::var(0),
                IntPoly::constant(ExactInt::zero()),
            ))),
        )))),
    )));
    assert_eq!(classify_lia_online(&neg_congr_top), OnlineLiaClass::GeneralFallback);

    let neg_congr_win = IntFormula::ExZ(Box::new(IntFormula::Neg(Box::new(IntFormula::Once(
        iv_0_5.clone(),
        Box::new(IntFormula::Atom(IntArithAtom::congr(
            IntPoly::var(0),
            3,
            ExactInt::zero(),
        ))),
    )))));
    assert_eq!(classify_lia_online(&neg_congr_win), OnlineLiaClass::GeneralFallback);
    assert!(LiaHellyMonitorSpec::extract(&neg_congr_win).is_none());

    // 6. Round-2 #4 + [Minor] `ExAdomIntervalClause::try_new` bounds validation and executable
    //    `LraHellyMonitorSpec` / `LiaHellyMonitorSpec` extraction & evaluation parity.
    assert_eq!(
        ExAdomIntervalClause::try_new(
            1,
            vec![TupleAtomConstraint::Rel {
                negated: false,
                rel: "R".to_string(),
                args: vec![TemplateVar::Slot(1)],
            }],
        ),
        Err(TemplateSlotError::SlotOutOfBounds {
            slot: 1,
            ex_adom_slots: 1,
        })
    );
    let valid_clause = ExAdomIntervalClause::try_new(
        1,
        vec![TupleAtomConstraint::Rel {
            negated: false,
            rel: "R".to_string(),
            args: vec![TemplateVar::Slot(0)],
        }],
    )
    .expect("Slot(0) < ex_adom_slots=1");
    assert_eq!(valid_clause.ex_adom_slots(), 1);
    assert_eq!(valid_clause.constraints().len(), 1);

    let lra_spec = LraHellyMonitorSpec::extract(&lra_helly)
        .expect("LraHellyWindow must extract LraHellyMonitorSpec");
    assert_eq!(lra_spec.window(), &ExactRat::from_i64(5));
    let mut s_guard = Snapshot::new();
    s_guard.insert(
        "Guard",
        vec![vec![ExactRat::from_i64(2)], vec![ExactRat::from_i64(5)]],
    );
    assert_eq!(
        lra_spec.eval_event(&s_guard, &[]),
        Some(LraHellyEventEval {
            guard_ok: true,
            lower: Some((ExactRat::from_i64(5), false)),
            upper: None,
            excl: Some(ExactRat::zero()),
        })
    );
    assert_eq!(
        lra_spec.eval_event(&Snapshot::new(), &[]),
        Some(LraHellyEventEval {
            guard_ok: true,
            lower: None,
            upper: None,
            excl: None,
        })
    );

    // Multi-exclusion at a single event (`x != 2 ∧ x != 5`) triggers `eval_event -> None` fallback.
    let multi_excl_lra = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
        iv_0_5.clone(),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "Blk".to_string(),
                args: vec![0],
            }),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(1),
                Poly::var(0),
            ))),
        )))),
    )))));
    let multi_excl_spec = LraHellyMonitorSpec::extract(&multi_excl_lra).unwrap();
    let mut s_two_blk = Snapshot::new();
    s_two_blk.insert(
        "Blk",
        vec![vec![ExactRat::from_i64(2)], vec![ExactRat::from_i64(5)]],
    );
    assert_eq!(multi_excl_spec.eval_event(&s_two_blk, &[]), None);

    // `q_split_lia.json` extracts cleanly into `LiaHellyMonitorSpec`.
    let lia_spec = LiaHellyMonitorSpec::extract(&q_split)
        .expect("q_split_lia must extract LiaHellyMonitorSpec");
    assert_eq!(lia_spec.window(), &ExactRat::from_i64(10));
    assert_eq!(
        lia_spec.static_congr(),
        Some((ExactInt::from_i64(2), ExactInt::zero()))
    );
    let mut s_qsplit = IntSnapshot::new();
    s_qsplit.insert(
        "R0",
        vec![
            vec![ExactInt::from_i64(1), ExactInt::from_i64(10)],
            vec![ExactInt::from_i64(3), ExactInt::from_i64(8)],
        ],
    );
    assert_eq!(
        lia_spec.eval_event(&s_qsplit, &[]),
        Some(LiaHellyEventEval {
            guard_ok: true,
            lower: Some((ExactInt::from_i64(3), false)),
            upper: Some((ExactInt::from_i64(8), false)),
            congr: None,
            excl: None,
        })
    );

    // Strict classifier rejections: mismatched Once windows, static Rel, Tp, and future ops.
    let mismatched_windows = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_0_5.clone(),
            Box::new(CoreFormula::Rel {
                rel: "A".to_string(),
                args: vec![],
            }),
        )))),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            Interval::closed(ExactRat::zero(), ExactRat::from_i64(6)),
            Box::new(CoreFormula::Rel {
                rel: "B".to_string(),
                args: vec![],
            }),
        )))),
    )));
    assert_eq!(
        classify_lra_online(&mismatched_windows),
        OnlineLraClass::GeneralFallback
    );
    assert!(LraHellyMonitorSpec::extract(&mismatched_windows).is_none());

    let static_rel_lra = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "StaticFlag".to_string(),
            args: vec![],
        }),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_0_5.clone(),
            Box::new(CoreFormula::Rel {
                rel: "Bad".to_string(),
                args: vec![],
            }),
        )))),
    )));
    assert_eq!(classify_lra_online(&static_rel_lra), OnlineLraClass::GeneralFallback);

    let tp_in_helly = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
        iv_0_5.clone(),
        Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Tp(0)),
            Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Ge,
                Poly::var(1),
                Poly::var(0),
            ))))),
        )))),
    )))));
    assert_eq!(classify_lra_online(&tp_in_helly), OnlineLraClass::GeneralFallback);
    assert!(LraHellyMonitorSpec::extract(&tp_in_helly).is_none());

    let future_lra = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Next(
            Interval::closed(ExactRat::zero(), ExactRat::one()),
            Box::new(CoreFormula::Rel {
                rel: "P".to_string(),
                args: vec![],
            }),
        )),
        Box::new(CoreFormula::Neg(Box::new(CoreFormula::Once(
            iv_0_5,
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Lt,
                Poly::var(0),
                Poly::constant(ExactRat::zero()),
            ))),
        )))),
    )));
    assert_eq!(classify_lra_online(&future_lra), OnlineLraClass::GeneralFallback);
    assert!(LraHellyMonitorSpec::extract(&future_lra).is_none());
}

#[derive(Debug, Clone)]
enum SmtBool {
    True,
    False,
    Expr(String),
}

impl SmtBool {
    fn into_smt(self) -> String {
        match self {
            SmtBool::True => "true".to_string(),
            SmtBool::False => "false".to_string(),
            SmtBool::Expr(s) => s,
        }
    }

    fn not(self) -> Self {
        match self {
            SmtBool::True => SmtBool::False,
            SmtBool::False => SmtBool::True,
            SmtBool::Expr(s) => SmtBool::Expr(format!("(not {s})")),
        }
    }

    fn and(a: Self, b: Self) -> Self {
        match (a, b) {
            (SmtBool::False, _) | (_, SmtBool::False) => SmtBool::False,
            (SmtBool::True, x) | (x, SmtBool::True) => x,
            (SmtBool::Expr(sa), SmtBool::Expr(sb)) => SmtBool::Expr(format!("(and {sa} {sb})")),
        }
    }

    fn or(a: Self, b: Self) -> Self {
        match (a, b) {
            (SmtBool::True, _) | (_, SmtBool::True) => SmtBool::True,
            (SmtBool::False, x) | (x, SmtBool::False) => x,
            (SmtBool::Expr(sa), SmtBool::Expr(sb)) => SmtBool::Expr(format!("(or {sa} {sb})")),
        }
    }
}

#[derive(Debug, Clone)]
enum SmtVal {
    Rat(ExactRat),
    Sym(String),
}

impl SmtVal {
    fn to_smt(&self) -> String {
        match self {
            SmtVal::Rat(q) => q.to_smtlib_real(),
            SmtVal::Sym(s) => s.clone(),
        }
    }
}

fn eval_poly_if_const(p: &Poly, env: &[SmtVal]) -> Result<ExactRat, ()> {
    match p {
        Poly::Const(q) => Ok(q.clone()),
        Poly::Var(v) => match &env[*v] {
            SmtVal::Rat(q) => Ok(q.clone()),
            SmtVal::Sym(_) => Err(()),
        },
        Poly::Add(a, b) => Ok(eval_poly_if_const(a, env)?.add(&eval_poly_if_const(b, env)?)),
        Poly::Sub(a, b) => Ok(eval_poly_if_const(a, env)?.sub(&eval_poly_if_const(b, env)?)),
        Poly::Mul(a, b) => Ok(eval_poly_if_const(a, env)?.mul(&eval_poly_if_const(b, env)?)),
    }
}

struct CoreSmtEmitter<'a> {
    rel_tuples: &'a [(&'a str, Vec<Vec<SmtVal>>)],
    adom_terms: &'a [SmtVal],
    tp_term: &'a SmtVal,
}

impl<'a> CoreSmtEmitter<'a> {
    fn emit(&mut self, f: &CoreFormula, env: &mut Vec<SmtVal>) -> SmtBool {
        match f {
            CoreFormula::Atom(a) => {
                if let (Ok(lv), Ok(rv)) = (
                    eval_poly_if_const(&a.lhs, env),
                    eval_poly_if_const(&a.rhs, env),
                ) {
                    return if a.op.eval_rat(&lv, &rv) {
                        SmtBool::True
                    } else {
                        SmtBool::False
                    };
                }
                let names_owned: Vec<String> = env.iter().map(SmtVal::to_smt).collect();
                let names: Vec<&str> = names_owned.iter().map(String::as_str).collect();
                SmtBool::Expr(cmp_op_smt(
                    a.op,
                    &poly_smt(&a.lhs, &names),
                    &poly_smt(&a.rhs, &names),
                ))
            }
            CoreFormula::Rel { rel, args } => {
                let tuples = self
                    .rel_tuples
                    .iter()
                    .find(|(name, _)| *name == rel.as_str())
                    .map(|(_, rows)| rows.as_slice())
                    .unwrap_or(&[]);
                let mut acc = SmtBool::False;
                for row in tuples {
                    if row.len() != args.len() {
                        continue;
                    }
                    let mut row_conj = SmtBool::True;
                    for (&v, rval) in args.iter().zip(row.iter()) {
                        let eq = match (&env[v], rval) {
                            (SmtVal::Rat(a), SmtVal::Rat(b)) => {
                                if a.eq_rat(b) {
                                    SmtBool::True
                                } else {
                                    SmtBool::False
                                }
                            }
                            (a, b) => SmtBool::Expr(format!("(= {} {})", a.to_smt(), b.to_smt())),
                        };
                        row_conj = SmtBool::and(row_conj, eq);
                        if matches!(row_conj, SmtBool::False) {
                            break;
                        }
                    }
                    acc = SmtBool::or(acc, row_conj);
                    if matches!(acc, SmtBool::True) {
                        break;
                    }
                }
                acc
            }
            CoreFormula::Tp(v) => match (&env[*v], self.tp_term) {
                (SmtVal::Rat(a), SmtVal::Rat(b)) => {
                    if a.eq_rat(b) {
                        SmtBool::True
                    } else {
                        SmtBool::False
                    }
                }
                (a, b) => SmtBool::Expr(format!("(= {} {})", a.to_smt(), b.to_smt())),
            },
            CoreFormula::Neg(p) => self.emit(p, env).not(),
            CoreFormula::Conj(p, q) => {
                let lp = self.emit(p, env);
                if matches!(lp, SmtBool::False) {
                    return SmtBool::False;
                }
                let rq = self.emit(q, env);
                SmtBool::and(lp, rq)
            }
            CoreFormula::Disj(p, q) => {
                let lp = self.emit(p, env);
                if matches!(lp, SmtBool::True) {
                    return SmtBool::True;
                }
                let rq = self.emit(q, env);
                SmtBool::or(lp, rq)
            }
            CoreFormula::ExAdom(p) => {
                if self.adom_terms.is_empty() {
                    return SmtBool::False;
                }
                let mut acc = SmtBool::False;
                for val in self.adom_terms {
                    env.insert(0, val.clone());
                    let branch = self.emit(p, env);
                    env.remove(0);
                    acc = SmtBool::or(acc, branch);
                    if matches!(acc, SmtBool::True) {
                        return SmtBool::True;
                    }
                }
                acc
            }
            other => panic!("unexpected non-atemporal / uncollapsed CoreFormula node: {other:?}"),
        }
    }
}

fn core_formula_to_smt_with_env(
    f: &CoreFormula,
    rel_tuples: &[(&str, Vec<Vec<SmtVal>>)],
    adom_terms: &[SmtVal],
    tp_term: &SmtVal,
    init_env: &[SmtVal],
) -> (String, String) {
    let mut emitter = CoreSmtEmitter {
        rel_tuples,
        adom_terms,
        tp_term,
    };
    let expr = emitter.emit(f, &mut init_env.to_vec()).into_smt();
    (String::new(), expr)
}

fn core_formula_to_smt(
    f: &CoreFormula,
    rel_tuples: &[(&str, Vec<Vec<SmtVal>>)],
    adom_terms: &[SmtVal],
    tp_term: &SmtVal,
) -> (String, String) {
    core_formula_to_smt_with_env(f, rel_tuples, adom_terms, tp_term, &[])
}

#[test]
fn z3_nra_sparse_overflow_tp_locality_and_collapsed_ast_regressions() {
    // 1. Finding #1: 512-monomial sparse budget boundary vs >512 (`A(u) = ∏_{i=1..10}(1 + u_i)`).
    let make_prod = |n_factors: usize, start_var: usize| -> Poly {
        let mut p = Poly::constant(ExactRat::one());
        for i in 0..n_factors {
            p = p.mul(Poly::constant(ExactRat::one()).add(Poly::var(start_var + i)));
        }
        p
    };

    let p_256 = make_prod(8, 0);
    let p_512 = make_prod(9, 0);
    let p_1024 = make_prod(10, 0);
    assert!(!matches!(canonical_sign_key(&p_256), CanonicalSignKey::Constant(Sign3::Zero)));
    assert!(matches!(canonical_sign_key(&p_512), CanonicalSignKey::Normalized { .. }));
    assert!(
        matches!(canonical_sign_key(&p_1024), CanonicalSignKey::Unexpanded(_)),
        "1024-monomial product must map to CanonicalSignKey::Unexpanded, never Sign3::Zero"
    );

    let mut xor_checks = Vec::new();
    for &(n_factors, var_count, z3_pin_tail) in &[
        (3usize, 3usize, false),
        (9usize, 9usize, true),
        (10usize, 10usize, true),
    ] {
        let a_outer = make_prod(n_factors, 1);
        // Formula A: ∃z. A(u) * z = 1  (true at u = 0 via z = 1)
        let f_linear = QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            a_outer.clone().mul(Poly::var(0)),
            Poly::constant(ExactRat::one()),
        ));
        let zeros = vec![ExactRat::zero(); var_count];
        let elim_lin = f_linear.symbolic_elim_nra_1();
        assert_eq!(elim_lin.eval_rat(&zeros), Some(true), "n={n_factors}: A(0)=1 => ∃z. A*z=1 must be true");
        let mut one_neg = vec![ExactRat::zero(); var_count];
        one_neg[0] = ExactRat::from_i64(-1);
        assert_eq!(elim_lin.eval_rat(&one_neg), Some(false), "n={n_factors}: A(-1,0..)=0 => ∃z. A*z=1 is false");

        // Also check normal `compile_nra -> eval_nra_plan` entry path (`smart_ex_r` on PureQF).
        let core_lin = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            a_outer.clone().mul(Poly::var(0)),
            Poly::constant(ExactRat::one()),
        ))));
        let snap = Snapshot::new();
        let tr = IndexedTrace::from_parts(vec![ExactRat::zero()], vec![snap], 0).unwrap();
        let plan_lin = compile_nra(&core_lin).unwrap();
        assert_eq!(eval_nra_plan(&plan_lin, &tr, 0, &zeros), Ok(true));
        assert_eq!(eval_nra_plan(&plan_lin, &tr, 0, &one_neg), Ok(false));

        // Formula B: ∃z. A(u) * (z^2 + 1) = 0  (false at u = 0 over reals!)
        let z2_p1 = Poly::var(0).mul(Poly::var(0)).add(Poly::constant(ExactRat::one()));
        let f_quad = QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            a_outer.clone().mul(z2_p1.clone()),
            Poly::constant(ExactRat::zero()),
        ));
        let elim_quad = f_quad.symbolic_elim_nra_1();
        assert_eq!(elim_quad.eval_rat(&zeros), Some(false), "n={n_factors}: A(0)=1 => ∃z. A*(z^2+1)=0 must be false");
        assert_eq!(elim_quad.eval_rat(&one_neg), Some(true), "n={n_factors}: A(-1,0..)=0 => ∃z. A*(z^2+1)=0 is true");

        let core_quad = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            a_outer.mul(z2_p1),
            Poly::constant(ExactRat::zero()),
        ))));
        let plan_quad = compile_nra(&core_quad).unwrap();
        assert_eq!(eval_nra_plan(&plan_quad, &tr, 0, &zeros), Ok(false));
        assert_eq!(eval_nra_plan(&plan_quad, &tr, 0, &one_neg), Ok(true));

        let free_names: Vec<String> = (0..var_count).map(|k| format!("u{k}")).collect();
        let mut all_names = vec!["z".to_string()];
        all_names.extend(free_names.iter().cloned());
        let free_refs: Vec<&str> = free_names.iter().map(String::as_str).collect();
        let all_refs: Vec<&str> = all_names.iter().map(String::as_str).collect();

        let (kept_free, pin_defs) = if z3_pin_tail && var_count > 2 {
            let defs = (2..var_count)
                .map(|k| format!("(define-fun u{k} () Real 0.0)"))
                .collect::<Vec<_>>()
                .join("\n");
            (free_names[..2].to_vec(), defs)
        } else {
            (free_names.clone(), String::new())
        };

        let lin_lhs = format!("(exists ((z Real)) {})", qf_poly_smt(&f_linear, &all_refs));
        let lin_rhs = qf_poly_smt(&elim_lin, &free_refs);
        let quad_lhs = format!("(exists ((z Real)) {})", qf_poly_smt(&f_quad, &all_refs));
        let quad_rhs = qf_poly_smt(&elim_quad, &free_refs);

        xor_checks.push((kept_free.clone(), pin_defs.clone(), lin_lhs, lin_rhs));
        xor_checks.push((kept_free, pin_defs, quad_lhs, quad_rhs));
    }

    // 2. Finding #2: `∃x. Tp(x)` with `base_idx = 17` and `0usize - 1` underflow guard.
    let f_bound_tp = CoreFormula::ExR(Box::new(CoreFormula::Tp(0)));
    assert!(!has_no_bound_real_tp(&f_bound_tp));
    assert_eq!(
        rqc_collapse_core(&f_bound_tp),
        Err(RqcCollapseError::BoundRealTpRequiresTimesInDomain)
    );
    assert_eq!(
        rqc_collapse_core_with(true, &f_bound_tp, None),
        Err(RqcCollapseError::BoundRealTpRequiresTimesInDomain)
    );

    let tr_missing_tp = IndexedTrace::from_parts(
        vec![ExactRat::zero()],
        vec![Snapshot::new()],
        17,
    )
    .unwrap();
    assert!(!trace_times_in_data_domain(&tr_missing_tp));
    assert_eq!(
        rqc_collapse_core_with(true, &f_bound_tp, Some(&tr_missing_tp)),
        Err(RqcCollapseError::TimesNotInDataDomain)
    );
    // Direct compilation handles `∃x. Tp(x)` cleanly on empty snapshot at `base_idx = 17`.
    assert_eq!(
        eval_nra_plan(&compile_nra(&f_bound_tp).unwrap(), &tr_missing_tp, 0, &[]),
        Ok(true)
    );

    let mut snap_tp = Snapshot::new();
    snap_tp.insert("R", vec![vec![ExactRat::from_i64(17)]]);
    let tr_in_dom_tp = IndexedTrace::from_parts(vec![ExactRat::zero()], vec![snap_tp], 17).unwrap();
    assert!(trace_times_in_data_domain(&tr_in_dom_tp));
    let collapsed_tp = rqc_collapse_core_with(true, &f_bound_tp, Some(&tr_in_dom_tp))
        .expect("TimesInDataDomain holds for tr_in_dom_tp");
    assert!(collapsed_tp.requires_times_in_data_domain());
    assert!(collapsed_tp.is_ex_r_free());
    // Round-3 Finding 2: `formula_for_trace` removed; conditional certificates NEVER expose raw AST.
    assert_eq!(
        collapsed_tp.try_formula(),
        Err(RqcCollapseError::BoundRealTpRequiresTimesInDomain)
    );
    assert_eq!(
        collapsed_tp.clone().try_into_formula(),
        Err(RqcCollapseError::BoundRealTpRequiresTimesInDomain)
    );
    assert_eq!(eval_collapsed_core(&collapsed_tp, &tr_in_dom_tp, 0, &[]), Ok(true));
    assert_eq!(
        eval_collapsed_core(&collapsed_tp, &tr_missing_tp, 0, &[]),
        Err(RqcCollapseError::TimesNotInDataDomain)
    );

    // Round-2 + Round-3 Finding 5: checked binder lifting across `separate_db_with`,
    // `rqc_collapse_core`, and `ParamPoly::to_poly_var0`.
    let rel_overflow = CoreFormula::ExR(Box::new(CoreFormula::Rel {
        rel: "R".to_string(),
        args: vec![0, usize::MAX],
    }));
    assert_eq!(
        rqc_collapse_core(&rel_overflow),
        Err(RqcCollapseError::BinderIndexOverflow)
    );
    assert_eq!(
        ParamPoly::from_coeffs(vec![Poly::var(usize::MAX)]).to_poly_var0(),
        Err(RqcCollapseError::BinderIndexOverflow)
    );

    // Round-3 Finding 4: `Snapshot::try_insert`, `IndexedTrace::{try_new, from_parts}`,
    // `IntIndexedTrace::{try_new, from_parts}`, `Interval::is_well_formed` on `[0/0, 1]`,
    // and `MalformedEnv` / `MalformedTrace` across all NRA evaluators without panic.
    let bad_rat = ExactRat::Small { num: 1, den: 0 };
    let zero_over_zero = ExactRat::Small { num: 0, den: 0 };
    let mut bad_snap = Snapshot::new();
    assert!(bad_snap.try_insert("Bad", vec![vec![bad_rat.clone()]]).is_err());
    assert!(bad_snap.relations().is_empty());
    bad_snap.insert("Bad", vec![vec![bad_rat.clone()]]);
    assert!(!bad_snap.is_wf());
    assert!(IndexedTrace::try_new(vec![ExactRat::zero()], vec![bad_snap.clone()], 0).is_none());
    assert!(IndexedTrace::from_parts(vec![ExactRat::zero()], vec![bad_snap.clone()], 0).is_err());
    assert!(IndexedTrace::try_new(vec![bad_rat.clone()], vec![Snapshot::new()], 0).is_none());
    assert!(IndexedTrace::from_parts(vec![bad_rat.clone()], vec![Snapshot::new()], 0).is_err());

    assert!(IntIndexedTrace::try_new(vec![bad_rat.clone()], vec![IntSnapshot::new()], 0).is_none());
    assert!(IntIndexedTrace::from_parts(vec![bad_rat.clone()], vec![IntSnapshot::new()], 0).is_err());

    let bad_big_rat = ExactRat::Big(BigRat(BigRational::new_raw(BigInt::from(1), BigInt::from(0))));
    assert!(IndexedTrace::try_new(vec![bad_big_rat.clone()], vec![Snapshot::new()], 0).is_none());
    assert!(IntIndexedTrace::try_new(vec![bad_big_rat.clone()], vec![IntSnapshot::new()], 0).is_none());
    assert!(!Interval::closed(bad_big_rat.clone(), ExactRat::one()).is_well_formed());

    let iv_bad_rat = Interval::closed(zero_over_zero.clone(), ExactRat::one());
    assert!(!iv_bad_rat.is_well_formed());
    let once_bad_iv_core = CoreFormula::Once(
        iv_bad_rat.clone(),
        Box::new(CoreFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    assert_eq!(compile_lra(&once_bad_iv_core), Err(CompileError::MalformedInterval));
    assert_eq!(compile_nra(&once_bad_iv_core), Err(CompileError::MalformedInterval));
    let once_bad_iv_int = IntFormula::Once(
        iv_bad_rat,
        Box::new(IntFormula::Rel {
            rel: "P".to_string(),
            args: vec![],
        }),
    );
    assert_eq!(compile_lia(&once_bad_iv_int), Err(LiaCompileError::MalformedInterval));

    let valid_tr = IndexedTrace::from_parts(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
    let x_plus_1_eq_0 = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::var(0).add(Poly::constant(ExactRat::one())),
        Poly::constant(ExactRat::zero()),
    ));
    let plan_x_plus_1 = compile_nra(&x_plus_1_eq_0).unwrap();
    assert_eq!(
        eval_nra_plan(&plan_x_plus_1, &valid_tr, 0, &[bad_rat.clone()]),
        Err(NraEvalError::MalformedEnv)
    );
    assert_eq!(
        try_eval_nra_plan(&plan_x_plus_1, &valid_tr, 0, &[bad_rat.clone()]),
        Err(NraEvalError::MalformedEnv)
    );
    assert_eq!(
        eval_nra_plan(&plan_x_plus_1, &valid_tr, 1, &[]),
        Err(NraEvalError::MalformedTrace)
    );
    assert_eq!(
        eval_core_no_ex_r(&x_plus_1_eq_0, &valid_tr, 0, &[bad_rat.clone()]),
        Err(NraEvalError::MalformedEnv)
    );
    assert_eq!(
        eval_core_no_ex_r(&x_plus_1_eq_0, &valid_tr, 5, &[]),
        Err(NraEvalError::MalformedTrace)
    );
    assert_eq!(
        eval_core_no_ex_r_window_local(&x_plus_1_eq_0, &valid_tr, 0, &[bad_rat.clone()]),
        Err(NraEvalError::MalformedEnv)
    );
    assert_eq!(
        eval_collapsed_core(
            &rqc_collapse_core(&x_plus_1_eq_0).unwrap(),
            &valid_tr,
            0,
            &[bad_rat.clone()]
        ),
        Err(RqcCollapseError::MalformedEnv)
    );
    let huge_clause = ExAdomIntervalClause::try_new(usize::MAX, vec![]).unwrap();
    let huge_tpl = LraEventWitnessTemplate::try_new(vec![huge_clause]).unwrap();
    assert_eq!(
        huge_tpl.eval_convex_at_event(&Snapshot::new(), 0, &[]),
        Some(RuntimeConvexWitness::Empty)
    );
    let mut non_empty_snap = Snapshot::new();
    non_empty_snap.insert("D", vec![vec![ExactRat::zero()]]);
    assert_eq!(
        huge_tpl.eval_convex_at_event(&non_empty_snap, 0, &[]),
        Some(RuntimeConvexWitness::Interval(RuntimeRatInterval {
            lower: None,
            upper: None,
        }))
    );
    assert!(huge_tpl.eval_convex_at_event(&bad_snap, 0, &[]).is_none());
    assert!(huge_tpl.eval_convex_at_event(&Snapshot::new(), 0, &[bad_rat.clone()]).is_none());

    // Adom-bound `Tp` under `ExR` satisfies `NoBoundRealTp` and succeeds even with default collapse.
    let f_adom_tp = CoreFormula::ExR(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Rel {
            rel: "R".to_string(),
            args: vec![0],
        }),
        Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Tp(0)),
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Gt,
                Poly::var(1),
                Poly::var(0),
            ))),
        )),
    )))));
    assert!(has_no_bound_real_tp(&f_adom_tp));
    let c_adom_tp = rqc_collapse_core(&f_adom_tp).unwrap();
    assert_eq!(eval_collapsed_core(&c_adom_tp, &tr_in_dom_tp, 0, &[]), Ok(true));

    // 3. Finding #3(a): Unguarded `ExAdom` locality rejection vs full-trace evaluation.
    let f_unguarded = CoreFormula::ExAdom(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::var(0),
        Poly::constant(ExactRat::one()),
    ))));
    let mut s_one = Snapshot::new();
    s_one.insert("R", vec![vec![ExactRat::one()]]);
    let tr_locality = IndexedTrace::from_parts(
        vec![ExactRat::zero(), ExactRat::from_i64(100)],
        vec![Snapshot::new(), s_one],
        0,
    )
    .unwrap();
    assert_eq!(
        eval_core_no_ex_r_window_local(&f_unguarded, &tr_locality, 0, &[]),
        Err(NraEvalError::Compile(CompileError::UnguardedAdom))
    );
    assert_eq!(eval_core_no_ex_r(&f_unguarded, &tr_locality, 0, &[]), Ok(true));

    // 4. Finding #3(b): Real collapsed AST emitted by `rqc_collapse_core` serialized to Z3 AST
    //    vs specification AST (`collapsed_ast XOR spec_ast` unsat over free real parameters!).
    let col_collapsed = rqc_collapse_core(&make_collinearity_formula()).unwrap();
    let circ_collapsed = rqc_collapse_core(&make_circle_formula()).unwrap();

    // Empty `E` and `P` with symbolic non-empty `adom = {z0, z1}`
    let (col_empty_defs, col_empty_smt) = core_formula_to_smt(
        col_collapsed.try_formula().unwrap(),
        &[("E", Vec::new())],
        &[SmtVal::Sym("z0".to_string()), SmtVal::Sym("z1".to_string())],
        &SmtVal::Rat(ExactRat::zero()),
    );
    xor_checks.push((
        vec!["z0".to_string(), "z1".to_string()],
        col_empty_defs,
        "true".to_string(),
        col_empty_smt,
    ));

    let (circ_empty_defs, circ_empty_smt) = core_formula_to_smt(
        circ_collapsed.try_formula().unwrap(),
        &[("P", Vec::new())],
        &[SmtVal::Sym("z0".to_string()), SmtVal::Sym("z1".to_string())],
        &SmtVal::Rat(ExactRat::zero()),
    );
    xor_checks.push((
        vec!["z0".to_string(), "z1".to_string()],
        circ_empty_defs,
        "true".to_string(),
        circ_empty_smt,
    ));

    // Free parameter `py` across all of ℝ: `P = {(1, 1), (-1, py)}` (circle iff `py = ±1`, `r = √2`!).
    let circ2_pts = vec![
        vec![SmtVal::Rat(ExactRat::one()), SmtVal::Rat(ExactRat::one())],
        vec![SmtVal::Rat(ExactRat::from_i64(-1)), SmtVal::Sym("py".to_string())],
    ];
    let circ2_adom = vec![
        SmtVal::Rat(ExactRat::one()),
        SmtVal::Rat(ExactRat::from_i64(-1)),
        SmtVal::Sym("py".to_string()),
    ];
    let (circ_2_defs, circ_2_smt) = core_formula_to_smt(
        circ_collapsed.try_formula().unwrap(),
        &[("P", circ2_pts)],
        &circ2_adom,
        &SmtVal::Rat(ExactRat::zero()),
    );
    xor_checks.push((
        vec!["py".to_string()],
        circ_2_defs,
        "(exists ((r Real)) (and (> r 0.0) (= 2.0 (* r r)) (= (+ 1.0 (* py py)) (* r r))))"
            .to_string(),
        circ_2_smt,
    ));

    // Vertical collinearity with full 2-quantifier `col_collapsed` and free parameter `py`:
    // `E = {(1, 1), (1, py)}` (`adom = {1, py}`, true iff `py = 1`).
    let col_vert_pts = vec![
        vec![SmtVal::Rat(ExactRat::one()), SmtVal::Rat(ExactRat::one())],
        vec![SmtVal::Rat(ExactRat::one()), SmtVal::Sym("py".to_string())],
    ];
    let col_vert_adom = vec![
        SmtVal::Rat(ExactRat::one()),
        SmtVal::Sym("py".to_string()),
    ];
    let (col_vert_defs, col_vert_smt) = core_formula_to_smt(
        col_collapsed.try_formula().unwrap(),
        &[("E", col_vert_pts)],
        &col_vert_adom,
        &SmtVal::Rat(ExactRat::zero()),
    );
    xor_checks.push((
        vec!["py".to_string()],
        col_vert_defs,
        "(exists ((u Real) (v Real)) (and (= 1.0 (+ u v)) (= py (+ u v))))".to_string(),
        col_vert_smt,
    ));

    // Non-vertical 3-point collinearity with open slope parameter `u` and collapsed intercept `v`:
    // `∃v. ∀x,y ∈ adom. (E(x,y) -> y = u*x + v)` on `E = {(0, 1), (1, 3), (2, py)}`.
    let col_open_slope = CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(
        CoreFormula::ExAdom(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Rel {
                rel: "E".to_string(),
                args: vec![1, 0],
            }),
            Box::new(CoreFormula::Neg(Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0),
                Poly::var(3).mul(Poly::var(1)).add(Poly::var(2)),
            ))))),
        ))))),
    ))));
    let col_open_collapsed = rqc_collapse_core(&col_open_slope).unwrap();
    let col3_pts = vec![
        vec![SmtVal::Rat(ExactRat::zero()), SmtVal::Rat(ExactRat::one())],
        vec![SmtVal::Rat(ExactRat::one()), SmtVal::Rat(ExactRat::from_i64(3))],
        vec![SmtVal::Rat(ExactRat::from_i64(2)), SmtVal::Sym("py".to_string())],
    ];
    let col3_adom = vec![
        SmtVal::Rat(ExactRat::zero()),
        SmtVal::Rat(ExactRat::one()),
        SmtVal::Rat(ExactRat::from_i64(2)),
        SmtVal::Rat(ExactRat::from_i64(3)),
        SmtVal::Sym("py".to_string()),
    ];
    let (col3_defs, col3_smt) = core_formula_to_smt_with_env(
        col_open_collapsed.try_formula().unwrap(),
        &[("E", col3_pts)],
        &col3_adom,
        &SmtVal::Rat(ExactRat::zero()),
        &[SmtVal::Sym("u".to_string())],
    );
    xor_checks.push((
        vec!["py".to_string()],
        format!("{col3_defs}\n(define-fun u () Real 2.0)"),
        "(exists ((v Real)) (and (= 1.0 v) (= 3.0 (+ u v)) (= py (+ (* u 2.0) v))))"
            .to_string(),
        col3_smt.clone(),
    ));
    xor_checks.push((
        vec!["u".to_string()],
        format!("{col3_defs}\n(define-fun py () Real 5.0)"),
        "(exists ((v Real)) (and (= 1.0 v) (= 3.0 (+ u v)) (= py (+ (* u 2.0) v))))"
            .to_string(),
        col3_smt,
    ));

    for (q_idx, (free_decls, defs_smt, lhs_smt, rhs_smt)) in xor_checks.iter().enumerate() {
        let mut script = String::from("(set-logic NRA)\n");
        for decl in free_decls {
            script.push_str(&format!("(declare-const {decl} Real)\n"));
        }
        let trimmed_defs = defs_smt.trim();
        if !trimmed_defs.is_empty() {
            script.push_str(trimmed_defs);
            script.push('\n');
        }
        script.push_str(&format!("(assert (xor {lhs_smt} {rhs_smt}))\n(check-sat)\n"));
        let results = run_z3_lines(&script);
        assert_eq!(
            results,
            vec!["unsat".to_string()],
            "regression query {q_idx} failed: results={results:?}"
        );
    }
}

#[test]
fn algebraic_root_isolation_validation_and_mathematical_eq() {
    let z = UniPolyRat::var_z();
    let z2_minus_2 = UniPolyRat::from_coeffs(vec![
        ExactRat::from_i64(-2),
        ExactRat::zero(),
        ExactRat::one(),
    ]);
    let x2_plus_1 = UniPolyRat::from_coeffs(vec![
        ExactRat::one(),
        ExactRat::zero(),
        ExactRat::one(),
    ]);

    // Invalid intervals rejected cleanly by `IsolatedRoot::try_new`.
    assert_eq!(
        IsolatedRoot::try_new(z2_minus_2.clone(), ExactRat::from_i64(2), ExactRat::one()),
        Err(IsolatedRootError::NonPositiveWidth)
    );
    assert_eq!(
        IsolatedRoot::try_new(UniPolyRat::constant(ExactRat::one()), ExactRat::zero(), ExactRat::one()),
        Err(IsolatedRootError::NonPositiveDegree)
    );
    assert_eq!(
        IsolatedRoot::try_new(z2_minus_2.mul(&z2_minus_2), ExactRat::one(), ExactRat::from_i64(2)),
        Err(IsolatedRootError::NotSquareFree)
    );
    assert_eq!(
        IsolatedRoot::try_new(x2_plus_1, ExactRat::from_i64(-1), ExactRat::one()),
        Err(IsolatedRootError::SameOrZeroEndpointSigns)
    );
    assert_eq!(
        IsolatedRoot::try_new(
            z.clone(),
            ExactRat::Small { num: -1, den: 0 },
            ExactRat::one()
        ),
        Err(IsolatedRootError::InvalidRational)
    );
    assert_eq!(
        IsolatedRoot::try_new(z.clone(), ExactRat::zero(), ExactRat::one()),
        Err(IsolatedRootError::SameOrZeroEndpointSigns)
    );
    let three_roots = z.mul(&z.mul(&z).sub(&UniPolyRat::constant(ExactRat::one()))); // z*(z^2 - 1) has roots -1, 0, 1
    assert_eq!(
        IsolatedRoot::try_new(three_roots, ExactRat::from_i64(-2), ExactRat::from_i64(2)),
        Err(IsolatedRootError::NonUniqueRootInInterval)
    );

    // Distinct valid isolating intervals for +sqrt(2) compare mathematically equal (`==` and `Ord`).
    let iso_wide = IsolatedRoot::try_new(
        z2_minus_2.clone(),
        ExactRat::one(),
        ExactRat::from_i64(2),
    )
    .expect("[1, 2] isolates sqrt(2)");
    let iso_tight = IsolatedRoot::try_new(
        z2_minus_2.clone(),
        ExactRat::one(),
        ExactRat::new(3, 2),
    )
    .expect("[1, 3/2] isolates sqrt(2)");
    assert_eq!(iso_wide, iso_tight);
    assert_eq!(iso_wide.cmp(&iso_tight), std::cmp::Ordering::Equal);

    let mut refined = AlgebraicRoot::Isolated(iso_wide.clone());
    refined.refine_step();
    assert_eq!(AlgebraicRoot::Isolated(iso_wide), refined);
    assert_eq!(
        AlgebraicRoot::Isolated(iso_tight).cmp_roots(&refined),
        std::cmp::Ordering::Equal
    );

    // -sqrt(2) != +sqrt(2)
    let neg_sqrt2 = AlgebraicRoot::try_isolated(
        z2_minus_2.clone(),
        ExactRat::from_i64(-2),
        ExactRat::from_i64(-1),
    )
    .expect("[-2, -1] isolates -sqrt(2)");
    assert_ne!(neg_sqrt2, refined);
    assert!(neg_sqrt2 < refined);

    let avg = composed_avg_poly(&z2_minus_2, &z2_minus_2)
        .expect("quadratic composed_avg_poly must succeed without overflow");
    assert!(avg.degree() == 4);

    // Round-3 Finding 7: `ExactRat` & `ExactInt` `PartialEq`/`Eq`/`Ord`/`Hash` agreement across representations.
    let unreduced_one = ExactRat::Small { num: 2, den: 2 };
    let canonical_one = ExactRat::one();
    assert_eq!(unreduced_one.cmp(&canonical_one), std::cmp::Ordering::Equal);
    assert_eq!(unreduced_one, canonical_one);
    let mut rat_set = HashSet::new();
    rat_set.insert(unreduced_one);
    assert!(rat_set.contains(&canonical_one));

    let small_half = ExactRat::Small { num: 1, den: 2 };
    let big_half = ExactRat::Big(BigRat::from_i128_pair(1, 2));
    assert_eq!(small_half.cmp(&big_half), std::cmp::Ordering::Equal);
    assert_eq!(small_half, big_half);

    // Non-well-formed rationals (den <= 0, including 0/0 and new_raw(1, 0)) never break
    // Eq transitivity, Ord totality, Hash consistency, or panic in BigRational::new.
    let zero_over_zero = ExactRat::Small { num: 0, den: 0 };
    let big_zero_over_zero = ExactRat::Big(BigRat(BigRational::new_raw(
        BigInt::from(0),
        BigInt::from(0),
    )));
    let neg_den = ExactRat::Small { num: 1, den: -2 };
    let valid_neg_half = ExactRat::new(-1, 2);
    let big_raw_div0 = ExactRat::Big(BigRat(BigRational::new_raw(
        BigInt::from(1),
        BigInt::from(0),
    )));
    assert_ne!(zero_over_zero, small_half);
    assert_ne!(zero_over_zero, big_half);
    assert_eq!(zero_over_zero, big_zero_over_zero);
    assert_eq!(zero_over_zero.cmp(&big_zero_over_zero), std::cmp::Ordering::Equal);
    assert_ne!(neg_den, valid_neg_half);
    assert!(neg_den < valid_neg_half);
    assert!(zero_over_zero < small_half);
    assert!(big_raw_div0 < small_half);
    let mut mixed_set = HashSet::new();
    mixed_set.insert(zero_over_zero.clone());
    assert!(mixed_set.contains(&big_zero_over_zero));
    assert!(!mixed_set.contains(&small_half));
    mixed_set.insert(small_half.clone());
    mixed_set.insert(big_raw_div0);
    assert!(mixed_set.contains(&big_half));

    let big_one = ExactInt::Big(BigIntVal::from_i128(1));
    let small_one = ExactInt::Small(1);
    assert_eq!(big_one.cmp(&small_one), std::cmp::Ordering::Equal);
    assert_eq!(big_one, small_one);
    let mut int_set = HashSet::new();
    int_set.insert(big_one);
    assert!(int_set.contains(&small_one));

    // Round-4 Finding #3 & #5 regressions: malformed rationals at arithmetic boundaries & try_rename
    assert_eq!(
        nra_decide_1(&BoolNRA::Atom {
            poly: UniPolyRat::from_coeffs(vec![
                ExactRat::Small { num: 1, den: 0 },
                ExactRat::one(),
            ]),
            op: CmpOp::Eq,
        }),
        Err(NraEvalError::Compile(CompileError::MalformedInterval))
    );

    let malformed_eq = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::var(0).add(Poly::constant(ExactRat::Small { num: 1, den: 0 })),
        Poly::constant(ExactRat::zero()),
    ));
    assert_eq!(compile_lra(&malformed_eq), Err(CompileError::MalformedInterval));
    assert_eq!(compile_nra(&malformed_eq), Err(CompileError::MalformedInterval));
    assert_eq!(
        rqc_collapse_core(&CoreFormula::ExR(Box::new(malformed_eq))),
        Err(RqcCollapseError::InvalidFormula(CompileError::MalformedInterval))
    );

    let x_plus_1 = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::var(0).add(Poly::constant(ExactRat::one())),
        Poly::constant(ExactRat::zero()),
    ));
    let lra_x_plan = compile_lra(&x_plus_1).unwrap();
    let unit_tr = IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
    assert_eq!(
        try_eval_plan(&lra_x_plan, &unit_tr, 0, &[ExactRat::Small { num: 1, den: 0 }]),
        Err(NraEvalError::MalformedEnv)
    );
    assert_eq!(try_eval_plan(&lra_x_plan, &unit_tr, 0, &[ExactRat::from_i64(-1)]), Ok(true));

    // Standalone Snapshot with malformed rationals never panics and suppresses malformed data
    let mut bad_standalone = Snapshot::new();
    let bad_big_raw = ExactRat::Big(BigRat(BigRational::new_raw(
        BigInt::from(1),
        BigInt::from(0),
    )));
    bad_standalone.insert(
        "R",
        vec![vec![ExactRat::Small { num: 1, den: 0 }, bad_big_raw.clone()]],
    );
    assert!(bad_standalone.active_domain_values().is_empty());
    assert!(bad_standalone.try_active_domain_values().is_err());
    assert!(!bad_standalone.holds(
        "R",
        &[ExactRat::Small { num: 1, den: 0 }, bad_big_raw.clone()]
    ));
    assert!(bad_standalone
        .try_holds("R", &[ExactRat::Small { num: 1, den: 0 }, bad_big_raw])
        .is_err());
    assert!(!bad_standalone.holds("R", &[ExactRat::zero(), ExactRat::one()]));
    assert!(IndexedTrace::try_new(vec![ExactRat::zero()], vec![bad_standalone], 0).is_none());

    // Round-5 Finding #5: 0/0 is never erased as ExactRat::is_zero() or UniPolyRat::zero()
    let zero_div_zero_small = ExactRat::Small { num: 0, den: 0 };
    let zero_div_zero_neg = ExactRat::Small { num: 0, den: -1 };
    let zero_div_zero_big = ExactRat::Big(BigRat(BigRational::new_raw(
        BigInt::from(0),
        BigInt::from(0),
    )));
    assert!(!zero_div_zero_small.is_zero());
    assert!(!zero_div_zero_neg.is_zero());
    assert!(!zero_div_zero_big.is_zero());

    let bad_poly_coeffs = UniPolyRat::from_coeffs(vec![zero_div_zero_small.clone()]);
    assert!(!bad_poly_coeffs.is_zero());
    assert!(!bad_poly_coeffs.is_wf());
    assert!(UniPolyRat::try_from_coeffs(vec![zero_div_zero_small.clone()]).is_err());
    assert!(nra_decide_1(&BoolNRA::Atom {
        op: CmpOp::Eq,
        poly: bad_poly_coeffs,
    })
    .is_err());

    let bad_poly_const = UniPolyRat::constant(zero_div_zero_big.clone());
    assert!(!bad_poly_const.is_zero());
    assert!(!bad_poly_const.is_wf());
    assert!(UniPolyRat::try_constant(zero_div_zero_neg.clone()).is_err());
    assert!(nra_decide_1(&BoolNRA::Atom {
        op: CmpOp::Eq,
        poly: bad_poly_const,
    })
    .is_err());

    // Round-6 Finding #4: malformed rationals propagate as poison through ALL UniPolyRat ops
    let malformed_rats = [
        ExactRat::Small { num: 0, den: 0 },
        ExactRat::Small { num: 1, den: 0 },
        ExactRat::Small { num: 0, den: -2 },
        zero_div_zero_big,
    ];
    for bad in &malformed_rats {
        let p = UniPolyRat::constant(bad.clone());
        let zero_p = UniPolyRat::zero();
        let z_p = UniPolyRat::var_z();
        let results = vec![
            p.smul(&ExactRat::zero()),
            zero_p.smul(bad),
            p.mul(&zero_p),
            zero_p.mul(&p),
            p.sub(&p),
            p.add(&zero_p),
            zero_p.add(&p),
            p.neg(),
            p.deriv(),
            p.mul_monomial(3),
            p.compose_linear(&ExactRat::zero(), &ExactRat::zero()),
            p.div_linear_factor(&ExactRat::one()),
            p.signed_pseudo_rem(&z_p).0,
            p.sturm_neg_rem(&z_p),
            p.gcd(&z_p),
            p.square_free_part(),
            p.normalize_positive_scale(),
            p.monic(),
        ];
        for r in results {
            assert!(!r.is_wf(), "malformed coeff erased for bad={bad:?}: {r:?}");
            assert!(nra_decide_1(&BoolNRA::Atom {
                op: CmpOp::Eq,
                poly: r,
            })
            .is_err());
        }
        assert!(!crv_core::trace::exact_rat_is_wf(&p.eval_rat(&ExactRat::zero())));
        assert!(!crv_core::trace::exact_rat_is_wf(&zero_p.eval_rat(bad)));

        // Round-7 Finding #6: cauchy_bound, sturm_chain, composed_avg_poly, root isolation,
        // default_jth_root, and hormander_table_1d never erase malformed rationals or panic.
        let lin_bad = UniPolyRat::linear(bad.clone(), ExactRat::one());
        assert!(!crv_core::trace::exact_rat_is_wf(&p.cauchy_bound()));
        assert!(!crv_core::trace::exact_rat_is_wf(&lin_bad.cauchy_bound()));
        assert_eq!(p.try_cauchy_bound(), None);
        assert_eq!(lin_bad.try_cauchy_bound(), None);

        let chain_bad = lin_bad.sturm_chain();
        assert!(chain_bad.iter().any(|q| !q.is_wf()));
        assert_eq!(composed_avg_poly(&p, &z_p), None);
        assert_eq!(composed_avg_poly(&z_p, &p), None);

        let iso_bad = isolate_ordered_real_roots(&lin_bad);
        assert_eq!(iso_bad.len(), 1);
        assert!(!iso_bad[0].is_wf());
        assert_eq!(try_isolate_ordered_real_roots(&lin_bad), None);

        assert_eq!(default_jth_root(&lin_bad, 0), None);
        assert_eq!(default_jth_root(&lin_bad, 5), None);
        assert_eq!(try_default_jth_root(&lin_bad, 0), None);
        assert_eq!(hormander_table_1d(&[lin_bad.clone()]), None);
        assert_eq!(try_hormander_table_1d(&[lin_bad]), None);
    }

    // Round-8 #4: direct malformed AlgebraicRoot(0/0) & malformed constant(0/0) checks
    let zero_over_zero = ExactRat::Small { num: 0, den: 0 };
    assert_eq!(Sign3::try_from_rat(&zero_over_zero), None);
    assert_eq!(
        default_jth_root(&UniPolyRat::constant(zero_over_zero.clone()), 9),
        None
    );
    let direct_bad_root = AlgebraicRoot::Exact(zero_over_zero.clone());
    let one_poly = UniPolyRat::constant(ExactRat::one());
    assert_eq!(direct_bad_root.sign_at_root(&one_poly), None);
    assert_eq!(
        BoolNRA::Atom {
            poly: one_poly,
            op: CmpOp::Eq
        }
        .eval_algebraic(&direct_bad_root),
        None
    );
    assert_eq!(
        direct_bad_root.midpoint(&AlgebraicRoot::Exact(ExactRat::one())),
        None
    );
    assert_eq!(
        direct_bad_root.try_midpoint(&AlgebraicRoot::Exact(ExactRat::one())),
        None
    );
    assert_eq!(
        direct_bad_root.sign_at_midpoint(&AlgebraicRoot::Exact(ExactRat::one()), &UniPolyRat::var_z()),
        None
    );
    assert_eq!(
        hormander_table_1d(&[UniPolyRat::constant(zero_over_zero.clone())]),
        None
    );
    assert_eq!(
        crv_core::sturm_variations(
            &[
                UniPolyRat::constant(ExactRat::one()),
                UniPolyRat::constant(zero_over_zero.clone())
            ],
            &ExactRat::zero()
        ),
        None
    );

    // Pre-audit Round-9 guard regressions: BoolNRA::eval_rat, BoolNRA::to_bool_lra, AlgebraicRoot Eq/Ord
    let bad_const_eq0 = BoolNRA::Atom {
        poly: UniPolyRat::constant(zero_over_zero.clone()),
        op: CmpOp::Eq,
    };
    assert_eq!(bad_const_eq0.eval_rat(&ExactRat::zero()), None);
    assert_eq!(bad_const_eq0.to_bool_lra(), None);
    let well_const_eq0 = BoolNRA::Atom {
        poly: UniPolyRat::constant(ExactRat::zero()),
        op: CmpOp::Eq,
    };
    assert_eq!(well_const_eq0.eval_rat(&zero_over_zero), None);
    assert_eq!(well_const_eq0.eval_rat(&ExactRat::zero()), Some(true));
    let bad_lin_lra = BoolNRA::Atom {
        poly: UniPolyRat::linear(ExactRat::Small { num: 1, den: 0 }, ExactRat::one()),
        op: CmpOp::Eq,
    };
    assert_eq!(bad_lin_lra.to_bool_lra(), None);
    assert_eq!(bad_lin_lra.eval_rat(&ExactRat::zero()), None);

    // AlgebraicRoot::add_rat & cmp & midpoint preserve malformed inputs without turning into 0/1
    let zero_neg_two = ExactRat::Small { num: 0, den: -2 };
    let one_over_zero = ExactRat::Small { num: 1, den: 0 };
    let shifted_malformed = AlgebraicRoot::Exact(ExactRat::zero()).add_rat(&zero_neg_two);
    assert!(!shifted_malformed.is_wf());
    assert!(matches!(
        shifted_malformed,
        AlgebraicRoot::Exact(ExactRat::Small { num: 0, den: -2 })
    ));
    let root_sqrt2 = default_jth_root(
        &UniPolyRat::from_coeffs(vec![
            ExactRat::from_i64(-2),
            ExactRat::zero(),
            ExactRat::one(),
        ]),
        1,
    )
    .unwrap();
    assert!(root_sqrt2.is_wf());
    assert_eq!(
        shifted_malformed.try_midpoint(&AlgebraicRoot::Exact(ExactRat::one())),
        None
    );
    assert_eq!(
        shifted_malformed.cmp_roots(&root_sqrt2),
        std::cmp::Ordering::Less
    );
    assert_eq!(
        root_sqrt2.cmp_with_rat(&zero_neg_two),
        std::cmp::Ordering::Greater
    );
    assert_eq!(root_sqrt2.try_cmp_with_rat(&zero_neg_two), None);
    assert_eq!(
        root_sqrt2.try_cmp_with_rat(&ExactRat::one()),
        Some(std::cmp::Ordering::Greater)
    );

    let r_bad00 = AlgebraicRoot::Exact(zero_over_zero);
    let r_bad10 = AlgebraicRoot::Exact(one_over_zero);
    let r_bad0neg2 = AlgebraicRoot::Exact(zero_neg_two);
    let r_valid0 = AlgebraicRoot::Exact(ExactRat::zero());
    let roots_order_check = [&r_bad00, &r_bad10, &r_bad0neg2, &r_valid0, &root_sqrt2];
    for (i, a) in roots_order_check.iter().enumerate() {
        assert_eq!(a, a);
        for (j, b) in roots_order_check.iter().enumerate() {
            assert_eq!(a == b, i == j);
            assert_eq!(a.cmp(b), b.cmp(a).reverse());
            for c in &roots_order_check {
                if a < b && b < c {
                    assert!(a < c);
                }
            }
        }
    }

    // CoreFormula::try_rename rejects usize::MAX + 1 overflow cleanly
    let exr_tp1 = CoreFormula::ExR(Box::new(CoreFormula::Tp(1)));
    assert_eq!(
        exr_tp1.try_rename(&|_| usize::MAX),
        Err(VarRenameError::VarIndexOverflow)
    );
    let exadom_tp1 = CoreFormula::ExAdom(Box::new(CoreFormula::Tp(1)));
    assert_eq!(
        exadom_tp1.try_rename(&|_| usize::MAX),
        Err(VarRenameError::VarIndexOverflow)
    );
    assert_eq!(
        exr_tp1.try_rename(&|v| v + 2),
        Ok(CoreFormula::ExR(Box::new(CoreFormula::Tp(3))))
    );

    // Round-9 m1: canonical_sign_key / try_canonical_sign_key never fold malformed rationals
    // (0/0, 1/0, 1/-2) in either Small or Big representations.
    let bad_rats = [
        ExactRat::Small { num: 0, den: 0 },
        ExactRat::Small { num: 1, den: 0 },
        ExactRat::Small { num: 1, den: -2 },
        ExactRat::Big(BigRat(BigRational::new_raw(BigInt::from(0), BigInt::from(0)))),
        ExactRat::Big(BigRat(BigRational::new_raw(BigInt::from(1), BigInt::from(0)))),
        ExactRat::Big(BigRat(BigRational::new_raw(BigInt::from(1), BigInt::from(-2)))),
    ];
    for bad in bad_rats.clone() {
        let p_add = Poly::Add(Box::new(Poly::Const(bad.clone())), Box::new(Poly::Const(ExactRat::one())));
        let p_mul_x = Poly::Mul(Box::new(Poly::Const(bad.clone())), Box::new(Poly::Var(0)));
        for p in [p_add, p_mul_x] {
            assert!(!poly_all_consts_wf(&p));
            assert_eq!(try_canonical_sign_key(&p), None);
            assert!(matches!(
                canonical_sign_key(&p),
                CanonicalSignKey::Unexpanded(ref inner) if *inner == p
            ));
        }
    }

    // Round-10 Minor #4: Poly::poly_constant, ConstAffineExpr::from_poly, CoreFormula::horizon,
    // QFPolyFormula::{subst_zero, try_subst_zero, substitute, try_substitute, to_qf_linear,
    // to_bool_nra_1d, symbolic_elim_nra_1, symbolic_elim_nra_many}, elim_pure_nra/try_elim_pure_nra,
    // and ParamPoly operations preserve malformed rationals (0/0, 1/0, 1/-2 in Small & Big)
    // without panicking or erasing them.
    for bad in bad_rats {
        let bad_poly = Poly::Const(bad.clone());
        assert_eq!(bad_poly.poly_constant(), None);
        let zero_mul_bad = Poly::Mul(Box::new(Poly::Const(ExactRat::zero())), Box::new(bad_poly.clone()));
        assert_eq!(zero_mul_bad.poly_constant(), None);
        assert_eq!(ConstAffineExpr::from_poly(&bad_poly), None);
        assert_eq!(
            ConstAffineExpr::from_poly(&Poly::Add(Box::new(zero_mul_bad.clone()), Box::new(Poly::Var(0)))),
            None
        );

        let x_plus_1_eq0 = QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Var(0).add(Poly::Const(ExactRat::one())),
            Poly::Const(ExactRat::zero()),
        ));
        assert_eq!(x_plus_1_eq0.try_subst_zero(&bad_poly), None);
        assert_eq!(x_plus_1_eq0.try_substitute(0, &bad_poly), None);
        let sub0_bad = x_plus_1_eq0.subst_zero(&bad_poly);
        assert!(!sub0_bad.all_rats_wf());
        let sub_var_bad = x_plus_1_eq0.substitute(&|v| if v == 0 { bad_poly.clone() } else { Poly::Var(v) });
        assert!(!sub_var_bad.all_rats_wf());

        let zero_x_plus_1_eq0 = QFPolyFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Mul(Box::new(Poly::Const(ExactRat::zero())), Box::new(Poly::Var(0))).add(Poly::Const(ExactRat::one())),
            Poly::Const(ExactRat::zero()),
        ));
        let sub0_zero_bad = zero_x_plus_1_eq0.subst_zero(&bad_poly);
        assert!(!sub0_zero_bad.all_rats_wf());

        let bad_qf = QFPolyFormula::Conj(
            Box::new(QFPolyFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                bad_poly.clone(),
                Poly::Const(ExactRat::zero()),
            ))),
            Box::new(QFPolyFormula::falsum()),
        );
        assert!(!bad_qf.all_rats_wf());
        assert_eq!(bad_qf.to_qf_linear(), None);
        assert_eq!(bad_qf.to_bool_nra_1d(), None);
        assert_eq!(bad_qf.try_eval_const(), None);
        assert!(bad_qf.try_symbolic_elim_nra_1().is_err());
        assert!(!bad_qf.symbolic_elim_nra_1().all_rats_wf());
        assert!(!bad_qf.symbolic_elim_nra_many(2).all_rats_wf());

        let bad_pure = PureNRA::Ex(Box::new(PureNRA::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Mul(Box::new(bad_poly.clone()), Box::new(Poly::Var(0))),
            Poly::Const(ExactRat::zero()),
        ))));
        assert_eq!(try_elim_pure_nra(&bad_pure), None);
        assert!(!elim_pure_nra(&bad_pure).all_rats_wf());

        let pp_bad = ParamPoly::from_coeffs(vec![Poly::Const(ExactRat::one()), bad_poly.clone()]);
        assert!(!pp_bad.all_rats_wf());
        assert!(!pp_bad.normalize_numeric_content().all_rats_wf());
        assert!(!pp_bad.to_poly_var0().unwrap().all_rats_wf());
        assert!(!pp_bad.smul(&Poly::Const(ExactRat::zero())).all_rats_wf());
        assert!(!pp_bad.mul(&ParamPoly::zero()).all_rats_wf());
        assert!(!ParamPoly::zero().mul(&pp_bad).all_rats_wf());
        assert!(!pp_bad.deriv().all_rats_wf());
        assert!(!pp_bad.drop_last().all_rats_wf());
        assert!(!pp_bad.sub(&pp_bad).all_rats_wf());
        let (rem, _) = pp_bad.signed_pseudo_rem(&pp_bad);
        assert!(!rem.all_rats_wf());

        let bad_iv = Interval {
            left: ExactRat::zero(),
            left_open: false,
            right: RightBound::Finite(bad.clone()),
            right_open: false,
        };
        let bad_horizon_f = CoreFormula::Once(
            bad_iv,
            Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::Const(ExactRat::zero()),
                Poly::Const(ExactRat::zero()),
            ))),
        );
        assert_eq!(
            bad_horizon_f.horizon(),
            HorizonPair {
                past: None,
                future: None,
            }
        );

        // poly_or_all / poly_and_all never erase malformed items via short-circuiting.
        let bad_atom = ArithAtom::new(CmpOp::Eq, bad_poly.clone(), Poly::Const(ExactRat::zero()));
        let bad_atom_qf = QFPolyFormula::Atom(bad_atom.clone());
        let or_bad_first = crv_core::poly_or_all([bad_atom_qf.clone(), QFPolyFormula::verum()]);
        let or_bad_second = crv_core::poly_or_all([QFPolyFormula::verum(), bad_atom_qf.clone()]);
        let and_bad_first = crv_core::poly_and_all([bad_atom_qf.clone(), QFPolyFormula::falsum()]);
        let and_bad_second = crv_core::poly_and_all([QFPolyFormula::falsum(), bad_atom_qf.clone()]);
        assert!(!or_bad_first.all_rats_wf());
        assert!(!or_bad_second.all_rats_wf());
        assert!(!and_bad_first.all_rats_wf());
        assert!(!and_bad_second.all_rats_wf());

        // Poly / ArithAtom / QFPolyFormula try_eval_rat & eval_rat never panic and return None
        // on malformed constants or malformed env values.
        let bad_add = Poly::Add(Box::new(bad_poly.clone()), Box::new(Poly::Const(ExactRat::one())));
        let bad_sub = Poly::Sub(Box::new(bad_poly.clone()), Box::new(bad_poly.clone()));
        let bad_mul = Poly::Mul(Box::new(Poly::Const(ExactRat::zero())), Box::new(bad_poly.clone()));
        for bp in [&bad_poly, &bad_add, &bad_sub, &bad_mul] {
            assert_eq!(bp.try_eval_rat(&[]), None);
            assert_eq!(bp.eval_rat(&[]), None);
        }
        let well_poly = Poly::Const(ExactRat::one()).add(Poly::Var(0));
        let bad_env = [bad.clone()];
        assert_eq!(well_poly.try_eval_rat(&bad_env), None);
        assert_eq!(well_poly.eval_rat(&bad_env), None);

        let bad_atom_self = ArithAtom::new(CmpOp::Eq, bad_poly.clone(), bad_poly.clone());
        let well_atom = ArithAtom::new(CmpOp::Eq, Poly::Const(ExactRat::zero()), Poly::Const(ExactRat::zero()));
        assert_eq!(bad_atom.try_eval_rat(&[]), None);
        assert_eq!(bad_atom.eval_rat(&[]), None);
        assert_eq!(bad_atom_self.try_eval_rat(&[]), None);
        assert_eq!(bad_atom_self.eval_rat(&[]), None);
        assert_eq!(well_atom.try_eval_rat(&bad_env), None);
        assert_eq!(well_atom.eval_rat(&bad_env), None);

        let neg_bad_qf = QFPolyFormula::Neg(Box::new(bad_atom_qf.clone()));
        let well_qf = QFPolyFormula::Atom(well_atom);
        for bqf in [&bad_atom_qf, &neg_bad_qf, &or_bad_second, &and_bad_first] {
            assert_eq!(bqf.try_eval_rat(&[]), None);
            assert_eq!(bqf.eval_rat(&[]), None);
        }
        assert_eq!(well_qf.try_eval_rat(&bad_env), None);
        assert_eq!(well_qf.eval_rat(&bad_env), None);
    }
}

fn collect_poly_consts(p: &Poly) -> Vec<ExactRat> {
    let mut out = Vec::new();
    let mut stack = vec![p];
    while let Some(node) = stack.pop() {
        match node {
            Poly::Const(q) => out.push(q.clone()),
            Poly::Var(_) => {}
            Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                stack.push(b);
                stack.push(a);
            }
        }
    }
    out
}

#[test]
fn param_poly_preserves_all_malformed_rationals_across_deriv_and_ops() {
    let bad_1_0 = ExactRat::Small { num: 1, den: 0 };
    let bad_1_neg2 = ExactRat::Small { num: 1, den: -2 };
    let bad_0_0 = ExactRat::Big(BigRat(BigRational::new_raw(BigInt::from(0), BigInt::from(0))));

    // deriv([1/0, 1/-2]) must keep BOTH 1/-2 AND 1/0 (not drop c0 = 1/0!).
    let pp = ParamPoly::from_coeffs(vec![
        Poly::Const(bad_1_0.clone()),
        Poly::Const(bad_1_neg2.clone()),
    ]);
    assert_eq!(pp.try_deriv(), None);
    let d = pp.deriv();
    assert!(!d.all_rats_wf());
    let d_consts: Vec<ExactRat> = d.coeffs.iter().flat_map(collect_poly_consts).collect();
    assert!(
        d_consts.iter().any(|c| c == &bad_1_0),
        "deriv must preserve c0=1/0, got {:?}",
        d.coeffs
    );
    assert!(
        d_consts.iter().any(|c| c == &bad_1_neg2),
        "deriv must preserve c1=1/-2, got {:?}",
        d.coeffs
    );

    // Well-formed ParamPoly works with try_deriv.
    let wf_pp = ParamPoly::from_coeffs(vec![
        Poly::Const(ExactRat::from_i64(5)),
        Poly::Const(ExactRat::from_i64(3)),
        Poly::Const(ExactRat::from_i64(2)),
    ]);
    assert!(wf_pp.try_deriv().is_some());

    // drop_last([1/0, 1/-2]) preserves both 1/0 and 1/-2.
    let dl = pp.drop_last();
    assert!(!dl.all_rats_wf());
    let dl_consts: Vec<ExactRat> = dl.coeffs.iter().flat_map(collect_poly_consts).collect();
    assert!(dl_consts.iter().any(|c| c == &bad_1_0));
    assert!(dl_consts.iter().any(|c| c == &bad_1_neg2));

    // Binary ops preserve malformed rationals from BOTH operands.
    let lhs_bad = ParamPoly::from_coeffs(vec![Poly::Const(bad_1_0.clone()), Poly::Const(ExactRat::one())]);
    let rhs_bad = ParamPoly::from_coeffs(vec![Poly::Const(bad_0_0.clone()), Poly::Const(ExactRat::from_i64(2))]);
    for res in [
        lhs_bad.add(&rhs_bad),
        lhs_bad.sub(&rhs_bad),
        lhs_bad.mul(&rhs_bad),
        lhs_bad.pseudo_step(&rhs_bad),
        lhs_bad.signed_pseudo_rem(&rhs_bad).0,
    ] {
        assert!(!res.all_rats_wf());
        let consts: Vec<ExactRat> = res.coeffs.iter().flat_map(collect_poly_consts).collect();
        assert!(consts.iter().any(|c| c == &bad_1_0));
        assert!(consts.iter().any(|c| c == &bad_0_0));
    }

    // smul preserves both self malformed and scalar malformed, even with zero.
    let zero_pp = ParamPoly::zero();
    assert!(!zero_pp.smul(&Poly::Const(bad_1_neg2.clone())).all_rats_wf());
    let smul_both = lhs_bad.smul(&Poly::Const(bad_0_0.clone()));
    let smul_consts: Vec<ExactRat> = smul_both.coeffs.iter().flat_map(collect_poly_consts).collect();
    assert!(smul_consts.iter().any(|c| c == &bad_1_0));
    assert!(smul_consts.iter().any(|c| c == &bad_0_0));
    assert!(!lhs_bad.smul(&Poly::Const(ExactRat::zero())).all_rats_wf());
    assert!(!lhs_bad.mul(&zero_pp).all_rats_wf());
    assert!(!zero_pp.mul(&rhs_bad).all_rats_wf());
}

#[test]
fn nra_deep_ast_32768_on_2mib_stack() {
    use crv_core::nra_compiler::{NraExecutableQuery, nra_query_is_wf};

    let handle = std::thread::Builder::new()
        .name("nra_deep_32768".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            const DEPTH: usize = 32_768;
            let trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();

            // 1. Direct QFPolyFormula
            let mut qf = QFPolyFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::Const(ExactRat::zero()),
                Poly::Const(ExactRat::zero()),
            ));
            for _ in 0..DEPTH {
                qf = QFPolyFormula::Neg(Box::new(qf));
            }
            let qf_cloned = qf.clone();
            assert!(qf_cloned.all_rats_wf());
            assert_eq!(qf_cloned.eval_rat(&[]), Some(true));
            drop(qf_cloned);
            drop(qf);

            // 2. Direct NraExecutableQuery
            let mut neq = NraExecutableQuery::PureQF(QFPolyFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::Const(ExactRat::zero()),
                Poly::Const(ExactRat::zero()),
            )));
            for _ in 0..DEPTH {
                neq = NraExecutableQuery::Neg(Box::new(neq));
            }
            let neq_cloned = neq.clone();
            assert!(nra_query_is_wf(&neq_cloned));
            drop(neq_cloned);
            drop(neq);

            // 3. Full CoreFormula -> compile_nra -> try_eval_nra_plan -> drop
            let mut cf = CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::Const(ExactRat::zero()),
                Poly::Const(ExactRat::zero()),
            ));
            for _ in 0..DEPTH {
                cf = CoreFormula::Neg(Box::new(cf));
            }
            let cf_cloned = cf.clone();
            let plan = compile_nra(&cf_cloned).expect("compile_nra 32768");
            let plan_cloned = plan.clone();
            assert!(nra_query_is_wf(plan_cloned.body()));
            assert_eq!(try_eval_nra_plan(&plan_cloned, &trace, 0, &[]), Ok(true));

            // Round-13 Minor #1: iterative `core::fmt::Debug` for QFPolyFormula, BoolNRA, NraExecutableQuery
            // on 2 MiB stack + shallow derived-format checks.
            let zero_rat = ExactRat::zero();
            let zero_atom = ArithAtom::new(
                CmpOp::Eq,
                Poly::Const(zero_rat.clone()),
                Poly::Const(zero_rat.clone()),
            );
            let shallow_qfp = QFPolyFormula::Disj(
                Box::new(QFPolyFormula::Atom(zero_atom.clone())),
                Box::new(QFPolyFormula::Neg(Box::new(QFPolyFormula::Atom(zero_atom.clone())))),
            );
            assert_eq!(
                format!("{shallow_qfp:?}"),
                format!("Disj(Atom({zero_atom:?}), Neg(Atom({zero_atom:?})))")
            );
            let mut deep_qfp = QFPolyFormula::Atom(zero_atom.clone());
            for _ in 0..DEPTH {
                deep_qfp = QFPolyFormula::Neg(Box::new(deep_qfp));
            }
            let s_deep_qfp = format!("{deep_qfp:?}");
            assert!(s_deep_qfp.starts_with("Neg(Neg("));
            drop(deep_qfp);

            let zero_iv = Interval::closed(zero_rat.clone(), zero_rat);
            let shallow_neq = NraExecutableQuery::Prev(
                zero_iv.clone(),
                Box::new(NraExecutableQuery::PureQF(QFPolyFormula::Atom(zero_atom.clone()))),
            );
            assert_eq!(
                format!("{shallow_neq:?}"),
                format!("Prev({zero_iv:?}, PureQF({:?}))", QFPolyFormula::Atom(ArithAtom::new(CmpOp::Eq, Poly::Const(ExactRat::zero()), Poly::Const(ExactRat::zero()))))
            );
            let mut deep_neq = NraExecutableQuery::PureQF(QFPolyFormula::Atom(zero_atom.clone()));
            for _ in 0..DEPTH {
                deep_neq = NraExecutableQuery::Neg(Box::new(deep_neq));
            }
            let s_deep_neq = format!("{deep_neq:?}");
            assert!(s_deep_neq.starts_with("Neg(Neg("));
            drop(deep_neq);

            let shallow_pnra = PureNRA::Neg(Box::new(PureNRA::Atom(zero_atom.clone())));
            assert_eq!(format!("{shallow_pnra:?}"), format!("Neg(Atom({zero_atom:?}))"));
            let mut deep_pnra = PureNRA::Atom(zero_atom);
            for _ in 0..DEPTH {
                deep_pnra = PureNRA::Neg(Box::new(deep_pnra));
            }
            let s_deep_pnra = format!("{deep_pnra:?}");
            assert!(s_deep_pnra.starts_with("Neg(Neg("));
            drop(deep_pnra);

            let p_sq = UniPolyRat::from_coeffs(vec![ExactRat::zero(), ExactRat::zero(), ExactRat::one()]);
            let shallow_bnra = BoolNRA::Neg(Box::new(BoolNRA::Atom {
                poly: p_sq.clone(),
                op: CmpOp::Eq,
            }));
            assert_eq!(
                format!("{shallow_bnra:?}"),
                format!("Neg(Atom {{ poly: {p_sq:?}, op: Eq }})")
            );
            let mut deep_bnra = BoolNRA::Atom {
                poly: p_sq,
                op: CmpOp::Eq,
            };
            for _ in 0..DEPTH {
                deep_bnra = BoolNRA::Neg(Box::new(deep_bnra));
            }
            let s_deep_bnra = format!("{deep_bnra:?}");
            assert!(s_deep_bnra.starts_with("Neg(Neg("));
            drop(deep_bnra);

            drop(plan_cloned);
            drop(plan);

            // 4. Non-PureQF fallback under Neg^32768: ∃z. z^2 + 1 = 0 (false)
            let mut cf_ex = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0).mul(Poly::var(0)).add(Poly::constant(ExactRat::one())),
                Poly::constant(ExactRat::zero()),
            ))));
            for _ in 0..DEPTH {
                cf_ex = CoreFormula::Neg(Box::new(cf_ex));
            }
            let plan_ex = compile_nra(&cf_ex).expect("compile_nra ExR 32768");
            assert_eq!(try_eval_nra_plan(&plan_ex, &trace, 0, &[]), Ok(false));
            drop(plan_ex);
            drop(cf_ex);

            // 5. BoolNRA Neg^32768(x^2 == 0) via compile_nra(&ExR(...)) and direct BoolNRA methods
            let mut cf_inner_neg = CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0).mul(Poly::var(0)),
                Poly::constant(ExactRat::zero()),
            ));
            for _ in 0..DEPTH {
                cf_inner_neg = CoreFormula::Neg(Box::new(cf_inner_neg));
            }
            let ex_inner_neg = CoreFormula::ExR(Box::new(cf_inner_neg));
            let plan_inner_neg = compile_nra(&ex_inner_neg).expect("compile_nra ExR(Neg^32768)");
            assert_eq!(try_eval_nra_plan(&plan_inner_neg, &trace, 0, &[]), Ok(true));
            drop(plan_inner_neg);
            drop(ex_inner_neg);

            let mut bnra = BoolNRA::Atom {
                poly: UniPolyRat::from_coeffs(vec![ExactRat::zero(), ExactRat::zero(), ExactRat::one()]),
                op: CmpOp::Eq,
            };
            for _ in 0..DEPTH {
                bnra = BoolNRA::Neg(Box::new(bnra));
            }
            let bnra_cloned = bnra.clone();
            assert!(bnra_cloned.is_wf());
            assert_eq!(bnra_cloned, bnra);
            assert_eq!(bnra_cloned.eval_rat(&ExactRat::zero()), Some(true));
            assert_eq!(
                bnra_cloned.eval_algebraic(&AlgebraicRoot::Exact(ExactRat::zero())),
                Some(true)
            );
            assert_eq!(bnra_cloned.polys_of().len(), 1);
            assert_eq!(bnra_cloned.to_bool_lra(), None);
            assert_eq!(nra_decide_1(&bnra_cloned), Ok(true));
            drop(bnra_cloned);
            drop(bnra);

            // 6. Right-nested Disj^32768(x*y == 0) inside ExR via compile_nra, symbolic_elim_nra_1, & rqc_collapse_core
            let false_lit_cf = CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::constant(ExactRat::zero()),
                Poly::constant(ExactRat::one()),
            ));
            let xy_eq_0_cf = CoreFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0).mul(Poly::var(1)),
                Poly::constant(ExactRat::zero()),
            ));
            let mut disj_cf = xy_eq_0_cf;
            for _ in 0..DEPTH {
                disj_cf = CoreFormula::Disj(Box::new(false_lit_cf.clone()), Box::new(disj_cf));
            }
            let ex_disj_cf = CoreFormula::ExR(Box::new(disj_cf));
            let plan_disj = compile_nra(&ex_disj_cf).expect("compile_nra ExR(Disj^32768)");
            assert_eq!(
                try_eval_nra_plan(&plan_disj, &trace, 0, &[ExactRat::one()]),
                Ok(true)
            );
            let collapsed_disj = rqc_collapse_core(&ex_disj_cf).expect("rqc_collapse_core ExR(Disj^32768)");
            assert_eq!(
                eval_collapsed_core(&collapsed_disj, &trace, 0, &[ExactRat::one()]),
                Ok(true)
            );
            drop(collapsed_disj);
            drop(plan_disj);
            drop(ex_disj_cf);

            let false_lit_qf = QFPolyFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::constant(ExactRat::zero()),
                Poly::constant(ExactRat::one()),
            ));
            let mut disj_qf = QFPolyFormula::Atom(ArithAtom::new(
                CmpOp::Eq,
                Poly::var(0).mul(Poly::var(1)),
                Poly::constant(ExactRat::zero()),
            ));
            for _ in 0..DEPTH {
                disj_qf = QFPolyFormula::Disj(Box::new(false_lit_qf.clone()), Box::new(disj_qf));
            }
            let elim_disj_qf = disj_qf.symbolic_elim_nra_1();
            assert_eq!(elim_disj_qf.eval_rat(&[ExactRat::one()]), Some(true));
            drop(elim_disj_qf);
            drop(disj_qf);

            drop(cf_cloned);
            drop(cf);
        })
        .expect("spawn nra_deep_32768 thread");
    handle.join().expect("nra_deep_32768 thread panicked");
}

fn raw_exact_rat_eq(a: &ExactRat, b: &ExactRat) -> bool {
    match (a, b) {
        (ExactRat::Small { num: n1, den: d1 }, ExactRat::Small { num: n2, den: d2 }) => {
            n1 == n2 && d1 == d2
        }
        (ExactRat::Big(x), ExactRat::Big(y)) => {
            x.0.numer() == y.0.numer() && x.0.denom() == y.0.denom()
        }
        _ => false,
    }
}

fn assert_preserves_all_raw_bad(coeffs: &[ExactRat], expected: &[&ExactRat], ctx: &str) {
    for &b in expected {
        assert!(
            coeffs.iter().any(|c| raw_exact_rat_eq(c, b)),
            "{ctx}: missing malformed coeff {b:?} in {coeffs:?}"
        );
    }
}

#[test]
fn uni_poly_rat_poison_from_slices_preserves_all_malformed_coeffs() {
    let bad_1_0 = ExactRat::Small { num: 1, den: 0 };
    let bad_1_neg2 = ExactRat::Small { num: 1, den: -2 };
    let bad_big_0_0 = ExactRat::Big(BigRat(BigRational::new_raw(BigInt::from(0), BigInt::from(0))));
    let bad_big_1_neg3 = ExactRat::Big(BigRat(BigRational::new_raw(BigInt::from(1), BigInt::from(-3))));

    let p_both = UniPolyRat::from_coeffs(vec![bad_1_0.clone(), bad_1_neg2.clone()]);
    let p_tail_only = UniPolyRat::from_coeffs(vec![ExactRat::one(), bad_1_neg2.clone()]);
    let p_big = UniPolyRat::from_coeffs(vec![bad_big_0_0.clone(), bad_big_1_neg3.clone()]);
    let wf_z1 = UniPolyRat::from_coeffs(vec![ExactRat::one(), ExactRat::one()]);
    let zero_p = UniPolyRat::zero();

    // 1. Unary & scalar ops on [1/0, 1/-2] must preserve BOTH 1/0 and 1/-2.
    let expected_both = [&bad_1_0, &bad_1_neg2];
    assert_preserves_all_raw_bad(&p_both.normalize_positive_scale().coeffs, &expected_both, "normalize_positive_scale");
    assert_preserves_all_raw_bad(&p_both.monic().coeffs, &expected_both, "monic");
    assert_preserves_all_raw_bad(&p_both.neg().coeffs, &expected_both, "neg");
    assert_preserves_all_raw_bad(&p_both.add(&zero_p).coeffs, &expected_both, "add(zero)");
    assert_preserves_all_raw_bad(&zero_p.add(&p_both).coeffs, &expected_both, "zero.add");
    assert_preserves_all_raw_bad(&p_both.sub(&zero_p).coeffs, &expected_both, "sub(zero)");
    assert_preserves_all_raw_bad(&p_both.sub(&p_both).coeffs, &expected_both, "sub(self)");
    assert_preserves_all_raw_bad(&p_both.smul(&ExactRat::zero()).coeffs, &expected_both, "smul(0)");
    assert_preserves_all_raw_bad(&wf_z1.smul(&bad_1_neg2).coeffs, &[&bad_1_neg2], "wf.smul(bad)");
    assert_preserves_all_raw_bad(&p_both.mul_monomial(3).coeffs, &expected_both, "mul_monomial(3)");
    assert_preserves_all_raw_bad(&p_both.mul(&zero_p).coeffs, &expected_both, "mul(zero)");
    assert_preserves_all_raw_bad(&zero_p.mul(&p_both).coeffs, &expected_both, "zero.mul");
    assert_preserves_all_raw_bad(&p_both.mul(&wf_z1).coeffs, &expected_both, "mul(wf)");
    assert_preserves_all_raw_bad(&p_both.deriv().coeffs, &expected_both, "deriv");
    assert_preserves_all_raw_bad(&p_both.compose_linear(&ExactRat::one(), &ExactRat::from_i64(2)).coeffs, &expected_both, "compose_linear");
    assert_preserves_all_raw_bad(
        &wf_z1.compose_linear(&bad_1_0, &bad_1_neg2).coeffs,
        &expected_both,
        "wf.compose_linear(bad, bad)",
    );

    let (q1, r1) = p_both.div_rem(&wf_z1);
    assert_preserves_all_raw_bad(&q1.coeffs, &expected_both, "div_rem.q");
    assert_preserves_all_raw_bad(&r1.coeffs, &expected_both, "div_rem.r");
    let (q2, r2) = wf_z1.div_rem(&p_both);
    assert_preserves_all_raw_bad(&q2.coeffs, &expected_both, "wf.div_rem(bad).q");
    assert_preserves_all_raw_bad(&r2.coeffs, &expected_both, "wf.div_rem(bad).r");

    assert_preserves_all_raw_bad(&p_both.div_linear_factor(&ExactRat::one()).coeffs, &expected_both, "div_linear_factor");
    assert_preserves_all_raw_bad(&wf_z1.div_linear_factor(&bad_1_neg2).coeffs, &[&bad_1_neg2], "wf.div_linear_factor(bad)");
    assert_preserves_all_raw_bad(&p_both.signed_pseudo_rem(&wf_z1).0.coeffs, &expected_both, "signed_pseudo_rem");
    assert_preserves_all_raw_bad(&p_both.sturm_neg_rem(&wf_z1).coeffs, &expected_both, "sturm_neg_rem");
    assert_preserves_all_raw_bad(&p_both.gcd(&wf_z1).coeffs, &expected_both, "gcd");
    assert_preserves_all_raw_bad(&p_both.square_free_part().coeffs, &expected_both, "square_free_part");
    let chain = p_both.sturm_chain();
    assert!(!chain.is_empty());
    assert_preserves_all_raw_bad(&chain[0].coeffs, &expected_both, "sturm_chain[0]");

    // 2. Normal leading / constant coeff + malformed second coeff [1, 1/-2]
    assert_preserves_all_raw_bad(&p_tail_only.deriv().coeffs, &[&bad_1_neg2], "[1,1/-2].deriv");
    assert_preserves_all_raw_bad(&p_tail_only.add(&zero_p).coeffs, &[&bad_1_neg2], "[1,1/-2].add(0)");
    assert_preserves_all_raw_bad(&p_tail_only.normalize_positive_scale().coeffs, &[&bad_1_neg2], "[1,1/-2].scale");
    assert_preserves_all_raw_bad(&p_tail_only.mul(&wf_z1).coeffs, &[&bad_1_neg2], "[1,1/-2].mul");
    assert_preserves_all_raw_bad(&p_tail_only.smul(&ExactRat::zero()).coeffs, &[&bad_1_neg2], "[1,1/-2].smul(0)");
    let (qt, rt) = p_tail_only.div_rem(&wf_z1);
    assert_preserves_all_raw_bad(&qt.coeffs, &[&bad_1_neg2], "[1,1/-2].div_rem.q");
    assert_preserves_all_raw_bad(&rt.coeffs, &[&bad_1_neg2], "[1,1/-2].div_rem.r");
    assert_preserves_all_raw_bad(&p_tail_only.gcd(&wf_z1).coeffs, &[&bad_1_neg2], "[1,1/-2].gcd");
    let chain_t = p_tail_only.sturm_chain();
    assert_preserves_all_raw_bad(&chain_t[0].coeffs, &[&bad_1_neg2], "[1,1/-2].sturm_chain[0]");

    // 3. Combining two distinct malformed polynomials preserves ALL malformed coeffs from both sides!
    let expected_all4 = [&bad_1_0, &bad_1_neg2, &bad_big_0_0, &bad_big_1_neg3];
    assert_preserves_all_raw_bad(&p_both.add(&p_big).coeffs, &expected_all4, "both+big.add");
    assert_preserves_all_raw_bad(&p_both.mul(&p_big).coeffs, &expected_all4, "both*big.mul");
    assert_preserves_all_raw_bad(&p_both.gcd(&p_big).coeffs, &expected_all4, "gcd(both, big)");
}

#[test]
fn nra_strict_env_bounds_reject_short_env_without_zero_ext() {
    let zero = ExactRat::zero();
    let one = ExactRat::one();
    let trace = IndexedTrace::try_new(vec![zero.clone()], vec![Snapshot::new()], 0).unwrap();

    // 1. QFPolyFormula short env rejection including 0 * Var(1) & dead branches
    let qfp_true = QFPolyFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Const(zero.clone()),
        Poly::Const(zero.clone()),
    ));
    let qfp_zero_v1 = QFPolyFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Mul(Box::new(Poly::Const(zero.clone())), Box::new(Poly::Var(1))),
        Poly::Const(zero.clone()),
    ));
    let qfp_disj = QFPolyFormula::Disj(Box::new(qfp_true), Box::new(qfp_zero_v1.clone()));
    assert_eq!(qfp_zero_v1.try_eval_rat(&[]), None);
    assert_eq!(qfp_zero_v1.eval_rat(&[]), None);
    assert_eq!(qfp_disj.try_eval_rat(&[]), None);
    assert_eq!(qfp_disj.try_eval_rat(std::slice::from_ref(&zero)), None);
    assert_eq!(qfp_disj.try_eval_rat(&[zero.clone(), one.clone()]), Some(true));

    // 2. compile_nra & try_eval_nra_plan reject short env across Disj tautology, Prev at i=0, ExR outer var, Tp(1)
    let cf_true = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Const(zero.clone()),
        Poly::Const(zero.clone()),
    ));
    let cf_v1 = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Var(1),
        Poly::Const(zero.clone()),
    ));
    let cf_zero_v1 = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Mul(Box::new(Poly::Const(zero.clone())), Box::new(Poly::Var(1))),
        Poly::Const(zero.clone()),
    ));

    let cf_disj_taut = CoreFormula::Disj(Box::new(cf_true.clone()), Box::new(cf_v1.clone()));
    let plan_taut = compile_nra(&cf_disj_taut).unwrap();
    assert_eq!(try_eval_nra_plan(&plan_taut, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_nra_plan(&plan_taut, &trace, 0, &[zero.clone(), one.clone()]), Ok(true));

    let zero_iv = Interval::closed(zero.clone(), zero.clone());
    let cf_prev_dead = CoreFormula::Prev(zero_iv, Box::new(cf_v1));
    let plan_prev = compile_nra(&cf_prev_dead).unwrap();
    assert_eq!(try_eval_nra_plan(&plan_prev, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_nra_plan(&plan_prev, &trace, 0, &[zero.clone(), zero.clone()]), Ok(false));

    let cf_ex_taut = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Atom(ArithAtom::new(
            CmpOp::Eq,
            Poly::Var(0).mul(Poly::Var(0)),
            Poly::Const(zero.clone()),
        ))),
        Box::new(cf_zero_v1),
    )));
    let plan_ex_taut = compile_nra(&cf_ex_taut).unwrap();
    assert_eq!(try_eval_nra_plan(&plan_ex_taut, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_nra_plan(&plan_ex_taut, &trace, 0, std::slice::from_ref(&one)), Ok(true));

    // 3. eval_core_no_ex_r, eval_core_no_ex_r_window_local, & eval_collapsed_core reject short env & Tp(1)
    assert_eq!(eval_core_no_ex_r(&cf_disj_taut, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(
        eval_core_no_ex_r_window_local(&cf_prev_dead, &trace, 0, &[]),
        Err(NraEvalError::MalformedEnv)
    );
    let cert_disj = rqc_collapse_core(&cf_disj_taut).unwrap();
    assert_eq!(eval_collapsed_core(&cert_disj, &trace, 0, &[]), Err(RqcCollapseError::MalformedEnv));
    assert_eq!(
        eval_collapsed_core(&cert_disj, &trace, 0, &[zero.clone(), one.clone()]),
        Ok(true)
    );

    let cf_tp1 = CoreFormula::Tp(1);
    let plan_tp1 = compile_nra(&cf_tp1).unwrap();
    assert_eq!(try_eval_nra_plan(&plan_tp1, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_nra_plan(&plan_tp1, &trace, 0, &[zero.clone(), zero.clone()]), Ok(true));

    // 4. Round-14 Minor m5 & m6 regressions (NRA compile & collapse):
    // (0*x_0 = 0) \/ (0 = 0) and (0*x_0 < 0) /\ (0 < 0) preserve min_env_len == 1.
    let atom_0_x0_eq = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Mul(Box::new(Poly::Const(zero.clone())), Box::new(Poly::Var(0))),
        Poly::Const(zero.clone()),
    ));
    let atom_0_lt = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Lt,
        Poly::Const(zero.clone()),
        Poly::Const(zero.clone()),
    ));
    let atom_0_x0_lt = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Lt,
        Poly::Mul(Box::new(Poly::Const(zero.clone())), Box::new(Poly::Var(0))),
        Poly::Const(zero.clone()),
    ));
    let nra_disj_m5 = CoreFormula::Disj(Box::new(atom_0_x0_eq), Box::new(cf_true));
    let nra_conj_m5 = CoreFormula::Conj(Box::new(atom_0_x0_lt), Box::new(atom_0_lt));
    let plan_nra_disj = compile_nra(&nra_disj_m5).unwrap();
    let plan_nra_conj = compile_nra(&nra_conj_m5).unwrap();
    assert_eq!(plan_nra_disj.body().min_env_len(), 1);
    assert_eq!(plan_nra_conj.body().min_env_len(), 1);
    assert_eq!(try_eval_nra_plan(&plan_nra_disj, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_nra_plan(&plan_nra_conj, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_nra_plan(&plan_nra_disj, &trace, 0, std::slice::from_ref(&one)), Ok(true));
    assert_eq!(try_eval_nra_plan(&plan_nra_conj, &trace, 0, std::slice::from_ref(&one)), Ok(false));

    // Collapsed AND compiled ExR(0*Var(1) = 0) & ExR(Var(1) - Var(1) = 0) reject env = [].
    let exr_zero_mul = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Mul(Box::new(Poly::Const(zero.clone())), Box::new(Poly::Var(1))),
        Poly::Const(zero.clone()),
    ))));
    let exr_cancel = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Sub(Box::new(Poly::Var(1)), Box::new(Poly::Var(1))),
        Poly::Const(zero.clone()),
    ))));
    let plan_exr_zero = compile_nra(&exr_zero_mul).unwrap();
    let plan_exr_cancel = compile_nra(&exr_cancel).unwrap();
    assert_eq!(plan_exr_zero.body().min_env_len(), 1);
    assert_eq!(plan_exr_cancel.body().min_env_len(), 1);
    assert_eq!(try_eval_nra_plan(&plan_exr_zero, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_nra_plan(&plan_exr_cancel, &trace, 0, &[]), Err(NraEvalError::MalformedEnv));
    assert_eq!(try_eval_nra_plan(&plan_exr_zero, &trace, 0, std::slice::from_ref(&one)), Ok(true));
    assert_eq!(try_eval_nra_plan(&plan_exr_cancel, &trace, 0, std::slice::from_ref(&one)), Ok(true));

    let cert_exr_zero = rqc_collapse_core(&exr_zero_mul).unwrap();
    let cert_exr_cancel = rqc_collapse_core(&exr_cancel).unwrap();
    assert_eq!(cert_exr_zero.min_env_len(), 1);
    assert_eq!(cert_exr_cancel.min_env_len(), 1);
    assert_eq!(cert_exr_zero.try_formula().unwrap().min_env_len(), 1);
    assert_eq!(cert_exr_cancel.try_formula().unwrap().min_env_len(), 1);
    assert_eq!(eval_collapsed_core(&cert_exr_zero, &trace, 0, &[]), Err(RqcCollapseError::MalformedEnv));
    assert_eq!(eval_collapsed_core(&cert_exr_cancel, &trace, 0, &[]), Err(RqcCollapseError::MalformedEnv));
    assert_eq!(eval_collapsed_core(&cert_exr_zero, &trace, 0, std::slice::from_ref(&one)), Ok(true));
    assert_eq!(eval_collapsed_core(&cert_exr_cancel, &trace, 0, &[one]), Ok(true));

    // m6: u128 depth arithmetic at Var(usize::MAX) through compile_nra & rqc_collapse_core
    let cf_var_max = CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Var(usize::MAX),
        Poly::Const(zero.clone()),
    ));
    assert_eq!(cf_var_max.min_env_len_at(usize::MAX), 1);
    assert_eq!(CoreFormula::Tp(usize::MAX).min_env_len_at(usize::MAX), 1);
    let cf_ex_zero_max = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
        CmpOp::Eq,
        Poly::Mul(Box::new(Poly::Const(zero.clone())), Box::new(Poly::Var(usize::MAX))),
        Poly::Const(zero),
    ))));
    let plan_ex_zero_max = compile_nra(&cf_ex_zero_max).unwrap();
    assert_eq!(plan_ex_zero_max.body().min_env_len(), cf_ex_zero_max.min_env_len());
    assert_eq!(plan_ex_zero_max.body().min_env_len(), usize::MAX);
    let cert_ex_zero_max = rqc_collapse_core(&cf_ex_zero_max).unwrap();
    assert_eq!(cert_ex_zero_max.min_env_len(), usize::MAX);
}

#[test]
fn hormander_2500_degree_on_2mib_stack_and_multi_poly_parity() {
    fn poly_pow_sq(base: Poly, exp: usize) -> Poly {
        let mut acc = Poly::Const(ExactRat::one());
        let mut cur = base;
        let mut e = exp;
        while e > 0 {
            if e & 1 == 1 {
                acc = Poly::Mul(Box::new(acc), Box::new(cur.clone()));
            }
            e >>= 1;
            if e > 0 {
                cur = Poly::Mul(Box::new(cur.clone()), Box::new(cur));
            }
        }
        acc
    }

    let handle = std::thread::Builder::new()
        .name("hormander_2500_2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 1. Single-polynomial 1D Hormander table at degrees 2500 and 2501 on 2 MiB stack.
            let mut c2500 = vec![ExactRat::zero(); 2501];
            c2500[2500] = ExactRat::one();
            let p2500 = UniPolyRat::from_coeffs(c2500);
            let t2500 = hormander_table_1d(&[p2500]).expect("degree 2500 hormander table");
            assert_eq!(
                t2500,
                vec![vec![Sign3::Pos], vec![Sign3::Zero], vec![Sign3::Pos]]
            );

            let mut c2501 = vec![ExactRat::zero(); 2502];
            c2501[2501] = ExactRat::one();
            let p2501 = UniPolyRat::from_coeffs(c2501);
            let t2501 = hormander_table_1d(&[p2501]).expect("degree 2501 hormander table");
            assert_eq!(
                t2501,
                vec![vec![Sign3::Neg], vec![Sign3::Zero], vec![Sign3::Pos]]
            );

            // Also verify 4096/4097 on 2 MiB stack in integration tests (Minor 10 O(d) frame footprint).
            let mut c4096 = vec![ExactRat::zero(); 4097];
            c4096[4096] = ExactRat::one();
            let t4096 = hormander_table_1d(&[UniPolyRat::from_coeffs(c4096)])
                .expect("degree 4096 hormander table");
            assert_eq!(
                t4096,
                vec![vec![Sign3::Pos], vec![Sign3::Zero], vec![Sign3::Pos]]
            );

            let mut c4097 = vec![ExactRat::zero(); 4098];
            c4097[4097] = ExactRat::one();
            let t4097 = hormander_table_1d(&[UniPolyRat::from_coeffs(c4097)])
                .expect("degree 4097 hormander table");
            assert_eq!(
                t4097,
                vec![vec![Sign3::Neg], vec![Sign3::Zero], vec![Sign3::Pos]]
            );

            // 2. Multi-polynomial 1D table parity across degrees 1..=64 against Sturm root samples.
            for deg in 1usize..=64 {
                let mut c_even = vec![ExactRat::zero(); deg + 1];
                c_even[0] = ExactRat::from_i64(-1);
                c_even[deg] = ExactRat::one();
                let p_main = UniPolyRat::from_coeffs(c_even);
                let p_lin = UniPolyRat::from_coeffs(vec![ExactRat::from_i64(-1), ExactRat::from_i64(2)]);
                let polys = vec![p_main.clone(), p_lin.clone()];
                let tbl = hormander_table_1d(&polys).expect("multi-poly hormander table");

                let mut roots = try_isolate_ordered_real_roots(&p_main).unwrap();
                roots.extend(try_isolate_ordered_real_roots(&p_lin).unwrap());
                roots.sort_by(AlgebraicRoot::cmp_roots);
                roots.dedup_by(|a, b| a.cmp_roots(b) == std::cmp::Ordering::Equal);
                let mut expected_rows = Vec::with_capacity(2 * roots.len() + 1);
                let left_pt = roots[0].lower_bound_rat().sub(&ExactRat::one());
                expected_rows.push(
                    polys
                        .iter()
                        .map(|p| Sign3::try_from_rat(&p.eval_rat(&left_pt)).unwrap())
                        .collect::<Vec<_>>(),
                );
                for (ri, r) in roots.iter().enumerate() {
                    expected_rows.push(
                        polys
                            .iter()
                            .map(|p| r.sign_at_root(p).unwrap())
                            .collect::<Vec<_>>(),
                    );
                    let next_pt = if ri + 1 < roots.len() {
                        r.upper_bound_rat().midpoint(roots[ri + 1].lower_bound_rat())
                    } else {
                        r.upper_bound_rat().add(&ExactRat::one())
                    };
                    expected_rows.push(
                        polys
                            .iter()
                            .map(|p| Sign3::try_from_rat(&p.eval_rat(&next_pt)).unwrap())
                            .collect::<Vec<_>>(),
                    );
                }
                // Auxiliary sample points (e.g. roots of derivatives) preserve exact sign tuple
                // invariance; collapsing consecutive duplicate sign rows matches Sturm cells 1-to-1.
                assert!(tbl.len() >= expected_rows.len());
                let mut collapsed = tbl;
                collapsed.dedup();
                assert_eq!(collapsed, expected_rows, "parity mismatch at degree {deg}");
            }

            // 3. Parametric elimination `∃z. y * z^d ± 1 > 0` for d = 2500 & 2501 on 2 MiB stack.
            let trace = IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
            let y_times_z2500 = Poly::Mul(
                Box::new(Poly::Var(1)),
                Box::new(poly_pow_sq(Poly::Var(0), 2500)),
            );
            let f_plus_2500 = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Gt,
                Poly::Add(Box::new(y_times_z2500.clone()), Box::new(Poly::Const(ExactRat::one()))),
                Poly::Const(ExactRat::zero()),
            ))));
            let plan_plus_2500 = compile_nra(&f_plus_2500).expect("compile degree-2500 param ExR");

            let f_minus_2500 = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Gt,
                Poly::Sub(Box::new(y_times_z2500), Box::new(Poly::Const(ExactRat::one()))),
                Poly::Const(ExactRat::zero()),
            ))));
            let plan_minus_2500 = compile_nra(&f_minus_2500).expect("compile degree-2500 minus ExR");
            let f_minus_2 = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Gt,
                Poly::Sub(
                    Box::new(Poly::Mul(Box::new(Poly::Var(1)), Box::new(poly_pow_sq(Poly::Var(0), 2)))),
                    Box::new(Poly::Const(ExactRat::one())),
                ),
                Poly::Const(ExactRat::zero()),
            ))));
            let plan_minus_2 = compile_nra(&f_minus_2).unwrap();

            let f_minus_2501 = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Gt,
                Poly::Sub(
                    Box::new(Poly::Mul(
                        Box::new(Poly::Var(1)),
                        Box::new(poly_pow_sq(Poly::Var(0), 2501)),
                    )),
                    Box::new(Poly::Const(ExactRat::one())),
                ),
                Poly::Const(ExactRat::zero()),
            ))));
            let plan_minus_2501 = compile_nra(&f_minus_2501).expect("compile degree-2501 param ExR");
            let f_minus_1 = CoreFormula::ExR(Box::new(CoreFormula::Atom(ArithAtom::new(
                CmpOp::Gt,
                Poly::Sub(
                    Box::new(Poly::Mul(Box::new(Poly::Var(1)), Box::new(Poly::Var(0)))),
                    Box::new(Poly::Const(ExactRat::one())),
                ),
                Poly::Const(ExactRat::zero()),
            ))));
            let plan_minus_1 = compile_nra(&f_minus_1).unwrap();

            for y in [-2i64, 0, 2] {
                let env = [ExactRat::from_i64(y)];
                assert_eq!(try_eval_nra_plan(&plan_plus_2500, &trace, 0, &env), Ok(true));
                assert_eq!(
                    try_eval_nra_plan(&plan_minus_2500, &trace, 0, &env),
                    try_eval_nra_plan(&plan_minus_2, &trace, 0, &env)
                );
                assert_eq!(
                    try_eval_nra_plan(&plan_minus_2500, &trace, 0, &env),
                    Ok(y > 0)
                );
                assert_eq!(
                    try_eval_nra_plan(&plan_minus_2501, &trace, 0, &env),
                    try_eval_nra_plan(&plan_minus_1, &trace, 0, &env)
                );
                assert_eq!(
                    try_eval_nra_plan(&plan_minus_2501, &trace, 0, &env),
                    Ok(y != 0)
                );
            }
        })
        .expect("spawn hormander_2500_2mib thread");
    handle.join().expect("hormander_2500_2mib thread panicked");
}
