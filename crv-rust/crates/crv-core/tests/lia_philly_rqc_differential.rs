#![forbid(unsafe_code)]

use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::int_num::ExactInt;
use crv_core::interval::Interval;
use crv_core::lia_compiler::{
    IntArithAtom, IntFormula, IntIndexedTrace, IntPoly, IntSnapshot, LiaCompileError, compile_lia,
    try_eval_lia_plan,
};
use crv_core::lia_rqc_philly::{
    LiaPhillyRqcError, compile_lia_philly_rqc, has_no_bound_ex_z_tp, is_linear_in_ex_z,
    is_no_ex_z, rqc_collapse_lia_philly, try_eval_lia_philly_plan,
};
use crv_core::num::ExactRat;
use crv_core::rqc::CmpOp;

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

    fn gen_int(&mut self, lo: i64, hi: i64) -> ExactInt {
        ExactInt::from_i64(self.gen_range(lo, hi))
    }

    fn gen_nonzero_i64(&mut self, max_abs: i64) -> i64 {
        loop {
            let x = self.gen_range(-max_abs, max_abs);
            if x != 0 {
                return x;
            }
        }
    }

    fn gen_cmp_op(&mut self) -> CmpOp {
        match self.next_u32() % 6 {
            0 => CmpOp::Eq,
            1 => CmpOp::Ne,
            2 => CmpOp::Lt,
            3 => CmpOp::Le,
            4 => CmpOp::Gt,
            _ => CmpOp::Ge,
        }
    }

    fn gen_interval(&mut self) -> Interval {
        let lo = self.gen_range(0, 2);
        let span = self.gen_range(0, 3);
        let left = ExactRat::from_i64(lo);
        let right = ExactRat::from_i64(lo + span);
        if span == 0 {
            Interval::closed_point(left)
        } else {
            Interval {
                left,
                right: crv_core::interval::RightBound::Finite(right),
                left_open: (self.next_u32() % 2) == 1,
                right_open: (self.next_u32() % 2) == 1,
            }
        }
    }
}

fn ci(n: i128) -> IntPoly {
    IntPoly::Const(ExactInt::from_i128(n))
}

fn v(idx: usize) -> IntPoly {
    IntPoly::Var(idx)
}

fn cmp(op: CmpOp, lhs: IntPoly, rhs: IntPoly) -> IntFormula {
    IntFormula::Atom(IntArithAtom::cmp(op, lhs, rhs))
}

fn congr(expr: IntPoly, modulus: usize, rem: i128) -> IntFormula {
    IntFormula::Atom(IntArithAtom::congr(expr, modulus, ExactInt::from_i128(rem)))
}

fn rel(name: &str, args: Vec<usize>) -> IntFormula {
    IntFormula::Rel {
        rel: name.to_string(),
        args,
    }
}

fn truth(b: bool) -> IntFormula {
    if b {
        cmp(CmpOp::Eq, ci(0), ci(0))
    } else {
        cmp(CmpOp::Eq, ci(0), ci(1))
    }
}

fn ex_z(body: IntFormula) -> IntFormula {
    IntFormula::ExZ(Box::new(body))
}

fn adom(body: IntFormula) -> IntFormula {
    IntFormula::ExAdom(Box::new(body))
}

fn conj(p: IntFormula, q: IntFormula) -> IntFormula {
    IntFormula::Conj(Box::new(p), Box::new(q))
}

fn disj(p: IntFormula, q: IntFormula) -> IntFormula {
    IntFormula::Disj(Box::new(p), Box::new(q))
}

fn neg(p: IntFormula) -> IntFormula {
    IntFormula::Neg(Box::new(p))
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

fn int_poly_eval_const(p: &IntPoly) -> Option<ExactInt> {
    match p {
        IntPoly::Const(c) => Some(c.clone()),
        IntPoly::Var(_) => None,
        IntPoly::Add(a, b) => Some(int_poly_eval_const(a)?.add(&int_poly_eval_const(b)?)),
        IntPoly::Sub(a, b) => Some(int_poly_eval_const(a)?.sub(&int_poly_eval_const(b)?)),
        IntPoly::Mul(a, b) => Some(int_poly_eval_const(a)?.mul(&int_poly_eval_const(b)?)),
    }
}

fn int_poly_smt(p: &IntPoly, env_terms: &[String]) -> String {
    if let Some(val) = int_poly_eval_const(p) {
        return val.to_smtlib_int();
    }
    match p {
        IntPoly::Const(c) => c.to_smtlib_int(),
        IntPoly::Var(idx) => env_terms
            .get(*idx)
            .cloned()
            .expect("missing env binding in test SMT encoder"),
        IntPoly::Add(a, b) => format!(
            "(+ {} {})",
            int_poly_smt(a, env_terms),
            int_poly_smt(b, env_terms)
        ),
        IntPoly::Sub(a, b) => format!(
            "(- {} {})",
            int_poly_smt(a, env_terms),
            int_poly_smt(b, env_terms)
        ),
        IntPoly::Mul(a, b) => {
            if let Some(ca) = int_poly_eval_const(a) {
                format!("(* {} {})", ca.to_smtlib_int(), int_poly_smt(b, env_terms))
            } else if let Some(cb) = int_poly_eval_const(b) {
                format!("(* {} {})", int_poly_smt(a, env_terms), cb.to_smtlib_int())
            } else {
                format!(
                    "(* {} {})",
                    int_poly_smt(a, env_terms),
                    int_poly_smt(b, env_terms)
                )
            }
        }
    }
}

fn or_smt(parts: Vec<String>) -> String {
    if parts.is_empty() {
        "false".to_string()
    } else if parts.len() == 1 {
        parts.into_iter().next().unwrap()
    } else {
        format!("(or {})", parts.join(" "))
    }
}

fn and_smt(parts: Vec<String>) -> String {
    if parts.is_empty() {
        "true".to_string()
    } else if parts.len() == 1 {
        parts.into_iter().next().unwrap()
    } else {
        format!("(and {})", parts.join(" "))
    }
}

fn int_formula_smt(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    anchor: usize,
    env_terms: &[String],
    adom_vals: &[ExactInt],
    next_qvar: &mut usize,
) -> String {
    match f {
        IntFormula::Atom(IntArithAtom::Cmp { op, lhs, rhs }) => cmp_op_smt(
            *op,
            &int_poly_smt(lhs, env_terms),
            &int_poly_smt(rhs, env_terms),
        ),
        IntFormula::Atom(IntArithAtom::Congr { expr, modulus, rem }) => {
            format!(
                "(= (mod {} {modulus}) (mod {} {modulus}))",
                int_poly_smt(expr, env_terms),
                rem.to_smtlib_int()
            )
        }
        IntFormula::Rel { rel: name, args } => {
            let tuples = trace.snapshots()[anchor].tuples_for(name);
            let mut branches = Vec::new();
            for tup in tuples {
                if tup.len() != args.len() {
                    continue;
                }
                let eqs: Vec<String> = args
                    .iter()
                    .zip(tup.iter())
                    .map(|(&idx, val)| {
                        let lhs = env_terms
                            .get(idx)
                            .cloned()
                            .expect("missing env binding in Rel SMT encoder");
                        format!("(= {lhs} {})", val.to_smtlib_int())
                    })
                    .collect();
                branches.push(and_smt(eqs));
            }
            or_smt(branches)
        }
        IntFormula::Tp(idx) => {
            let lhs = env_terms
                .get(*idx)
                .cloned()
                .expect("missing env binding in Tp SMT encoder");
            let tp = ExactInt::from_i128((trace.base_idx() as i128) + (anchor as i128));
            format!("(= {lhs} {})", tp.to_smtlib_int())
        }
        IntFormula::Neg(p) => format!(
            "(not {})",
            int_formula_smt(p, trace, anchor, env_terms, adom_vals, next_qvar)
        ),
        IntFormula::Conj(p, q) => and_smt(vec![
            int_formula_smt(p, trace, anchor, env_terms, adom_vals, next_qvar),
            int_formula_smt(q, trace, anchor, env_terms, adom_vals, next_qvar),
        ]),
        IntFormula::Disj(p, q) => or_smt(vec![
            int_formula_smt(p, trace, anchor, env_terms, adom_vals, next_qvar),
            int_formula_smt(q, trace, anchor, env_terms, adom_vals, next_qvar),
        ]),
        IntFormula::Prev(iv, p) => {
            if anchor > 0 {
                let dt = trace.ts()[anchor].sub(&trace.ts()[anchor - 1]);
                if iv.contains(&dt) {
                    int_formula_smt(p, trace, anchor - 1, env_terms, adom_vals, next_qvar)
                } else {
                    "false".to_string()
                }
            } else {
                "false".to_string()
            }
        }
        IntFormula::Next(iv, p) => {
            if anchor + 1 < trace.ts().len() {
                let dt = trace.ts()[anchor + 1].sub(&trace.ts()[anchor]);
                if iv.contains(&dt) {
                    int_formula_smt(p, trace, anchor + 1, env_terms, adom_vals, next_qvar)
                } else {
                    "false".to_string()
                }
            } else {
                "false".to_string()
            }
        }
        IntFormula::Once(iv, p) => {
            let mut branches = Vec::new();
            for j in 0..=anchor {
                let dt = trace.ts()[anchor].sub(&trace.ts()[j]);
                if iv.contains(&dt) {
                    branches.push(int_formula_smt(
                        p, trace, j, env_terms, adom_vals, next_qvar,
                    ));
                }
            }
            or_smt(branches)
        }
        IntFormula::Eventually(iv, p) => {
            let mut branches = Vec::new();
            for j in anchor..trace.ts().len() {
                let dt = trace.ts()[j].sub(&trace.ts()[anchor]);
                if iv.contains(&dt) {
                    branches.push(int_formula_smt(
                        p, trace, j, env_terms, adom_vals, next_qvar,
                    ));
                }
            }
            or_smt(branches)
        }
        IntFormula::Since(iv, p, q) => {
            let mut branches = Vec::new();
            for j in 0..=anchor {
                let dt = trace.ts()[anchor].sub(&trace.ts()[j]);
                if iv.contains(&dt) {
                    let mut parts = Vec::new();
                    parts.push(int_formula_smt(
                        q, trace, j, env_terms, adom_vals, next_qvar,
                    ));
                    for k in (j + 1)..=anchor {
                        parts.push(int_formula_smt(
                            p, trace, k, env_terms, adom_vals, next_qvar,
                        ));
                    }
                    branches.push(and_smt(parts));
                }
            }
            or_smt(branches)
        }
        IntFormula::Until(iv, p, q) => {
            let mut branches = Vec::new();
            for j in anchor..trace.ts().len() {
                let dt = trace.ts()[j].sub(&trace.ts()[anchor]);
                if iv.contains(&dt) {
                    let mut parts = Vec::new();
                    parts.push(int_formula_smt(
                        q, trace, j, env_terms, adom_vals, next_qvar,
                    ));
                    for k in anchor..j {
                        parts.push(int_formula_smt(
                            p, trace, k, env_terms, adom_vals, next_qvar,
                        ));
                    }
                    branches.push(and_smt(parts));
                }
            }
            or_smt(branches)
        }
        IntFormula::ExAdom(p) => {
            let mut branches = Vec::new();
            for d in adom_vals {
                let mut inner_env = Vec::with_capacity(env_terms.len() + 1);
                inner_env.push(d.to_smtlib_int());
                inner_env.extend(env_terms.iter().cloned());
                branches.push(int_formula_smt(
                    p, trace, anchor, &inner_env, adom_vals, next_qvar,
                ));
            }
            or_smt(branches)
        }
        IntFormula::ExZ(p) => {
            let qid = *next_qvar;
            *next_qvar += 1;
            let qname = format!("z_{qid}");
            let mut inner_env = Vec::with_capacity(env_terms.len() + 1);
            inner_env.push(qname.clone());
            inner_env.extend(env_terms.iter().cloned());
            let body = int_formula_smt(p, trace, anchor, &inner_env, adom_vals, next_qvar);
            format!("(exists (({qname} Int)) {body})")
        }
    }
}

fn int_to_smt_query(
    f: &IntFormula,
    trace: &IntIndexedTrace,
    anchor: usize,
    env: &[ExactInt],
) -> String {
    let env_terms: Vec<String> = env.iter().map(ExactInt::to_smtlib_int).collect();
    let adom_vals = trace.active_domain_values();
    let mut next_qvar = 0usize;
    int_formula_smt(f, trace, anchor, &env_terms, &adom_vals, &mut next_qvar)
}

fn run_z3_lia_batch(assertions: &[String]) -> Vec<Option<bool>> {
    let mut script = String::from("(set-logic LIA)\n");
    for a in assertions {
        script.push_str("(push 1)\n(assert ");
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
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| match line.trim() {
            "sat" => Some(true),
            "unsat" => Some(false),
            _ => None,
        })
        .collect()
}

fn make_int_trace(
    rng: &mut Lcg,
    len: usize,
    base_idx: usize,
    include_event_tp: bool,
) -> IntIndexedTrace {
    let mut ts = Vec::with_capacity(len);
    let mut cur = ExactRat::zero();
    for i in 0..len {
        if i > 0 {
            let step = rng.gen_range(0, 2) as i128;
            cur = cur.add(&ExactRat::from_i128(step));
        }
        ts.push(cur.clone());
    }
    let mut snapshots = Vec::with_capacity(len);
    for i in 0..len {
        let mut s = IntSnapshot::new();
        let n_r = rng.gen_range(0, 3) as usize;
        let r_tups: Vec<Vec<ExactInt>> = (0..n_r).map(|_| vec![rng.gen_int(-6, 6)]).collect();
        s.insert("R", r_tups);

        let n_p = rng.gen_range(0, 3) as usize;
        let p_tups: Vec<Vec<ExactInt>> = (0..n_p)
            .map(|_| vec![rng.gen_int(-5, 5), rng.gen_int(-5, 5)])
            .collect();
        s.insert("P", p_tups);

        let n_g = rng.gen_range(1, 2) as usize;
        let g_tups: Vec<Vec<ExactInt>> = (0..n_g).map(|_| vec![rng.gen_int(-4, 4)]).collect();
        s.insert("G", g_tups);

        if include_event_tp {
            let tp = ExactInt::from_i128((base_idx as i128) + (i as i128));
            s.insert("TS", vec![vec![tp]]);
        }
        snapshots.push(s);
    }
    IntIndexedTrace::from_parts(ts, snapshots, base_idx).unwrap()
}

struct DiffCase {
    label: String,
    sep_tp: bool,
    formula: IntFormula,
    trace: IntIndexedTrace,
    anchor: usize,
    env: Vec<ExactInt>,
}

#[test]
fn tri_party_differential_250_plus_cases_philly_vs_compile_lia_vs_z3() {
    let mut rng = Lcg(0xB1A5_2026_1210_9901);
    let mut cases: Vec<DiffCase> = Vec::new();

    // Family A (48 cases): Single ExZ + two-sided temporal operators + Rel + congruences + free env var.
    for idx in 0..48 {
        let len = rng.gen_range(3, 5) as usize;
        let base_idx = rng.gen_range(0, 12) as usize;
        let trace = make_int_trace(&mut rng, len, base_idx, false);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let env = vec![rng.gen_int(-6, 6)];

        let c1 = rng.gen_nonzero_i64(3) as i128;
        let c2 = rng.gen_range(-3, 3) as i128;
        let b1 = rng.gen_range(-6, 6) as i128;
        let c3 = rng.gen_nonzero_i64(3) as i128;
        let b2 = rng.gen_range(-6, 6) as i128;
        let op1 = rng.gen_cmp_op();
        let op2 = rng.gen_cmp_op();
        let m1 = [1usize, 2, 3, 4][idx % 4];
        let r1 = rng.gen_range(-4, 4) as i128;
        let iv1 = rng.gen_interval();
        let iv2 = rng.gen_interval();

        let lin1 = cmp(op1, ci(c1).mul(v(0)).add(ci(c2).mul(v(1))), ci(b1));
        let lin2 = cmp(op2, ci(c3).mul(v(0)), v(1).add(ci(b2)));
        let c_atom = congr(ci(c1).mul(v(0)).add(ci(b1)), m1, r1);
        let r_atom = rel("R", vec![0]);

        let body = match idx % 4 {
            0 => conj(
                IntFormula::Once(iv1, Box::new(r_atom)),
                conj(
                    conj(lin1, c_atom),
                    IntFormula::Eventually(iv2, Box::new(lin2)),
                ),
            ),
            1 => IntFormula::Since(
                iv1,
                Box::new(lin1),
                Box::new(conj(r_atom, conj(lin2, c_atom))),
            ),
            2 => IntFormula::Until(
                iv1,
                Box::new(disj(lin1, c_atom)),
                Box::new(disj(r_atom, neg(lin2))),
            ),
            _ => disj(
                IntFormula::Prev(iv1, Box::new(conj(r_atom, lin1))),
                IntFormula::Next(iv2, Box::new(conj(lin2, c_atom))),
            ),
        };
        cases.push(DiffCase {
            label: format!("family_a_{idx}"),
            sep_tp: false,
            formula: ex_z(body),
            trace,
            anchor,
            env,
        });
    }

    // Family B (44 cases): 2-level nested ExZ + ExAdom + non-convex Disj/Neg + outer congruences.
    for idx in 0..44 {
        let len = rng.gen_range(3, 5) as usize;
        let base_idx = rng.gen_range(2, 20) as usize;
        let trace = make_int_trace(&mut rng, len, base_idx, false);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let env = vec![rng.gen_int(-5, 5)];

        let c_in = if idx % 2 == 0 { 1 } else { -1 };
        let c_out = if idx % 3 == 0 { 1 } else { -1 };
        let shift = rng.gen_range(-4, 4) as i128;
        let op_a = rng.gen_cmp_op();
        let op_b = rng.gen_cmp_op();
        let m = if idx % 3 == 0 { 2 } else { 3 };
        let rem = rng.gen_range(-3, 3) as i128;
        let iv = rng.gen_interval();

        // Inside inner ExZ: 0=z_inner, 1=y(adom), 2=x(outer ExZ), 3=env[0].
        let inner = ex_z(IntFormula::Once(
            iv.clone(),
            Box::new(cmp(
                op_a,
                ci(c_in).mul(v(0)).sub(ci(c_out).mul(v(2))),
                v(1).add(ci(shift)),
            )),
        ));
        let guarded = adom(conj(
            rel("G", vec![0]),
            conj(
                inner,
                disj(cmp(op_b, v(1), v(2)), neg(cmp(CmpOp::Eq, v(1), v(0)))),
            ),
        ));
        let outer = ex_z(conj(
            congr(v(0), m, rem),
            if idx % 2 == 0 {
                conj(guarded, rel("R", vec![0]))
            } else {
                IntFormula::Eventually(iv, Box::new(guarded))
            },
        ));
        cases.push(DiffCase {
            label: format!("family_b_{idx}"),
            sep_tp: false,
            formula: outer,
            trace,
            anchor,
            env,
        });
    }

    // Family C (40 cases): 3-level nested ExZ with linear combinations and temporal operators.
    for idx in 0..40 {
        let len = rng.gen_range(2, 4) as usize;
        let trace = make_int_trace(&mut rng, len, 0, false);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let env = vec![rng.gen_int(-4, 4)];

        let k1 = if idx % 2 == 0 { 1 } else { -1 };
        let k2 = if idx % 3 == 0 { 1 } else { -1 };
        let k3 = rng.gen_nonzero_i64(2) as i128;
        let off = rng.gen_range(-3, 3) as i128;
        let op1 = rng.gen_cmp_op();
        let op2 = rng.gen_cmp_op();
        let iv = rng.gen_interval();

        // Deepest ExZ vars: 0=w, 1=z, 2=x, 3=env[0].
        let inner = ex_z(cmp(op1, ci(k1).mul(v(0)).add(ci(k2).mul(v(1))), ci(off)));
        // Mid ExZ vars: 0=z, 1=x, 2=env[0].
        let leaf2 = cmp(op2, v(0), v(1).add(ci(off)));
        let mid = ex_z(conj(inner, leaf2));
        // Top ExZ vars: 0=x, 1=env[0].
        let top_guard = cmp(op2, ci(k3).mul(v(0)), v(1));
        let top = match idx % 3 {
            0 => ex_z(conj(
                top_guard,
                IntFormula::Since(iv, Box::new(truth(true)), Box::new(mid)),
            )),
            1 => ex_z(conj(
                top_guard,
                IntFormula::Until(iv, Box::new(truth(true)), Box::new(mid)),
            )),
            _ => IntFormula::Once(iv, Box::new(ex_z(conj(top_guard, mid)))),
        };
        cases.push(DiffCase {
            label: format!("family_c_{idx}"),
            sep_tp: false,
            formula: top,
            trace,
            anchor,
            env,
        });
    }

    // Family D (44 cases): Rel coupling + LCM scaling + congruences (mod 4 / mod 6).
    for idx in 0..44 {
        let len = rng.gen_range(2, 4) as usize;
        let trace = make_int_trace(&mut rng, len, 5, false);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let off = rng.gen_range(-4, 4) as i128;
        let op = rng.gen_cmp_op();
        let iv = rng.gen_interval();

        let formula = match idx % 4 {
            0 => ex_z(ex_z(conj(
                rel("P", vec![1, 0]),
                cmp(op, ci(2).mul(v(1)).add(ci(3).mul(v(0))), ci(off)),
            ))),
            1 => ex_z(conj(
                rel("P", vec![0, 0]),
                IntFormula::Once(iv, Box::new(rel("R", vec![0]))),
            )),
            2 => ex_z(IntFormula::Until(
                iv,
                Box::new(neg(rel("R", vec![0]))),
                Box::new(conj(
                    cmp(op, ci(3).mul(v(0)), ci(off)),
                    congr(ci(2).mul(v(0)), 4, off),
                )),
            )),
            _ => ex_z(adom(conj(
                rel("P", vec![1, 0]),
                conj(
                    cmp(op, ci(2).mul(v(1)), v(0).add(ci(off))),
                    congr(ci(3).mul(v(1)), 6, off),
                ),
            ))),
        };
        cases.push(DiffCase {
            label: format!("family_d_{idx}"),
            sep_tp: false,
            formula,
            trace,
            anchor,
            env: vec![],
        });
    }

    // Family E (44 cases): sep_tp = true with LiaEventTimesInSnapshot + Tp inside/outside ExZ.
    for idx in 0..44 {
        let len = rng.gen_range(3, 5) as usize;
        let base_idx = rng.gen_range(10, 25) as usize;
        let trace = make_int_trace(&mut rng, len, base_idx, true);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let op = rng.gen_cmp_op();
        let bound_val = (base_idx as i128) + (anchor as i128);
        let iv = rng.gen_interval();

        let f = if idx % 2 == 0 {
            ex_z(conj(
                IntFormula::Tp(0),
                IntFormula::Once(
                    iv,
                    Box::new(conj(
                        cmp(op, v(0), ci(bound_val)),
                        congr(v(0), 2, bound_val),
                    )),
                ),
            ))
        } else {
            ex_z(conj(
                rel("R", vec![0]),
                IntFormula::Eventually(
                    iv,
                    Box::new(conj(
                        IntFormula::Tp(0),
                        cmp(op, ci(2).mul(v(0)), ci(2 * bound_val)),
                    )),
                ),
            ))
        };
        cases.push(DiffCase {
            label: format!("family_e_sep_tp_{idx}"),
            sep_tp: true,
            formula: f,
            trace,
            anchor,
            env: vec![],
        });
    }

    // Family F (32 cases): Empty snapshots, single-point traces, parity UNSAT/SAT, canceled 0*z, neg rem.
    for idx in 0..32 {
        let len = if idx % 3 == 0 { 1 } else { 3 };
        let snaps = (0..len).map(|_| IntSnapshot::new()).collect();
        let ts = (0..len).map(|k| ExactRat::from_i64(k as i64)).collect();
        let empty_trace = IntIndexedTrace::from_parts(ts, snaps, 7).unwrap();
        let anchor = len - 1;
        let b = rng.gen_range(-4, 4) as i128;
        let (f, env) = match idx % 4 {
            // Unsatisfiable odd/even parity: 2z = 2b + 1
            0 => (
                ex_z(cmp(CmpOp::Eq, ci(2).mul(v(0)), ci(2 * b + 1))),
                vec![],
            ),
            // Parity inequality + congruence with negative remainder
            1 => (
                ex_z(conj(
                    cmp(CmpOp::Ne, ci(2).mul(v(0)), ci(5)),
                    congr(ci(3).mul(v(0)), 4, -5),
                )),
                vec![],
            ),
            // Canceled free variable: (v1 - v1) * 7 + z == b + 2 (`v1` cancels syntactically in body while min_env_len stays 1)
            2 => (
                ex_z(cmp(
                    CmpOp::Eq,
                    v(1).sub(v(1)).mul(ci(7)).add(v(0)),
                    ci(b + 2),
                )),
                vec![ExactInt::from_i128(b)],
            ),
            // Empty ExAdom false combined with congruent ExZ
            _ => (
                disj(
                    adom(rel("R", vec![0])),
                    ex_z(conj(
                        cmp(CmpOp::Ge, v(0), ci(b)),
                        congr(ci(2).mul(v(0)), 6, -2),
                    )),
                ),
                vec![],
            ),
        };
        cases.push(DiffCase {
            label: format!("family_f_degen_{idx}"),
            sep_tp: false,
            formula: f,
            trace: empty_trace,
            anchor,
            env,
        });
    }

    assert!(
        cases.len() >= 220,
        "expected >= 220 tri-party differential cases, got {}",
        cases.len()
    );

    let mut smt_queries = Vec::with_capacity(cases.len());
    let mut philly_results = Vec::with_capacity(cases.len());
    let mut lia_results = Vec::with_capacity(cases.len());

    for case in &cases {
        let collapsed = rqc_collapse_lia_philly(case.sep_tp, &case.formula).unwrap_or_else(|e| {
            panic!("collapse failed on {}: {e:?}", case.label);
        });
        assert!(
            is_no_ex_z(&collapsed),
            "collapsed formula still had ExZ on {}",
            case.label
        );
        assert!(
            collapsed.min_env_len() <= case.formula.min_env_len(),
            "collapsed min_env_len exceeded source on {}",
            case.label
        );

        let philly_plan =
            compile_lia_philly_rqc(case.sep_tp, &case.formula).unwrap_or_else(|e| {
                panic!("compile_lia_philly_rqc failed on {}: {e:?}", case.label);
            });
        assert!(philly_plan.is_wf(), "plan not wf on {}", case.label);
        assert_eq!(
            philly_plan.min_env_len(),
            case.formula.min_env_len(),
            "plan min_env_len mismatch on {}",
            case.label
        );
        let philly_ans = try_eval_lia_philly_plan(
            &philly_plan,
            &case.trace,
            case.anchor,
            &case.env,
        )
        .unwrap_or_else(|e| {
            panic!("try_eval_lia_philly_plan failed on {}: {e:?}", case.label);
        });

        let lia_plan = compile_lia(&case.formula).unwrap_or_else(|e| {
            panic!("compile_lia failed on {}: {e:?}", case.label);
        });
        assert_eq!(philly_plan.past(), lia_plan.past());
        assert_eq!(philly_plan.future(), lia_plan.future());
        let lia_ans = try_eval_lia_plan(&lia_plan, &case.trace, case.anchor, &case.env)
            .unwrap_or_else(|e| panic!("try_eval_lia_plan failed on {}: {e:?}", case.label));

        assert_eq!(
            philly_ans, lia_ans,
            "Philly LIA ({philly_ans}) vs compile_lia ({lia_ans}) mismatch on {}",
            case.label
        );

        philly_results.push(philly_ans);
        lia_results.push(lia_ans);
        smt_queries.push(int_to_smt_query(
            &case.formula,
            &case.trace,
            case.anchor,
            &case.env,
        ));
    }

    let z3_results = run_z3_lia_batch(&smt_queries);
    assert_eq!(z3_results.len(), cases.len());
    for (idx, case) in cases.iter().enumerate() {
        assert_eq!(
            z3_results[idx],
            Some(philly_results[idx]),
            "3-way mismatch on {} (philly={}, compile_lia={}, z3={:?})",
            case.label,
            philly_results[idx],
            lia_results[idx],
            z3_results[idx]
        );
    }
}

#[test]
fn philly_prop_1_32_multi_mod_joint_period_lcm_gt_max_c_and_budget() {
    // 1. Joint period M = lcm({L} U {q * m_k}) strictly exceeds max(c) and naive lcm(m_k):
    // 3z == 3 (mod 4) AND 2z == 2 (mod 6) => L = lcm(3, 2) = 6,
    // scaled congruences: (w + 0) == 6 (mod 8) and (w + 0) == 6 (mod 18), w == 0 (mod 6),
    // M = lcm(6, 8, 18) = 72 >> max(c) = 3 and >> max(m) = 6 and >> lcm(4, 6) = 12.
    let mut s0 = IntSnapshot::new();
    s0.insert(
        "R",
        vec![
            vec![ExactInt::from_i128(5)],  // 15 == 3 (mod 4) [3=3], 10 == 2 (mod 6) [4!=2] -> false
            vec![ExactInt::from_i128(13)], // 39 == 3 (mod 4), 26 == 2 (mod 6) -> true!
            vec![ExactInt::from_i128(25)], // 75 == 3 (mod 4), 50 == 2 (mod 6) -> true!
        ],
    );
    s0.insert("A", vec![vec![ExactInt::from_i128(4)]]);

    let mut s1 = IntSnapshot::new();
    s1.insert(
        "R",
        vec![
            vec![ExactInt::from_i128(3)],  // 9 != 3 (mod 4)
            vec![ExactInt::from_i128(11)], // 33 == 1 (mod 4)
        ],
    );
    s1.insert("A", vec![vec![ExactInt::from_i128(9)]]);

    let tr = IntIndexedTrace::from_parts(
        vec![ExactRat::from_i64(0), ExactRat::from_i64(1)],
        vec![s0, s1],
        0,
    )
    .unwrap();

    // Policy 1: ∃z. (3z ≡ 3 (mod 4)) ∧ (2z ≡ 2 (mod 6)) ∧ R(z) ∧ ∃_{adom} y. (A(y) ∧ z > 3*y - 5)
    let policy_rel_adom = ex_z(conj(
        conj(
            congr(ci(3).mul(v(0)), 4, 3),
            congr(ci(2).mul(v(0)), 6, 2),
        ),
        conj(
            rel("R", vec![0]),
            adom(conj(
                rel("A", vec![0]),
                cmp(CmpOp::Gt, v(1), ci(3).mul(v(0)).sub(ci(5))),
            )),
        ),
    ));

    // Policy 2 (pure arithmetic + cut above residue 72): 5z ≡ 5 (mod 4) ∧ 7z ≡ 7 (mod 6) ∧ z >= 70 + env[0] ∧ z <= 73 + env[0]
    let policy_pure_cut = ex_z(conj(
        conj(
            congr(ci(5).mul(v(0)), 4, 5),
            congr(ci(7).mul(v(0)), 6, 7),
        ),
        conj(
            cmp(CmpOp::Ge, v(0), ci(70).add(v(1))),
            cmp(CmpOp::Le, v(0), ci(73).add(v(1))),
        ),
    ));

    // Policy 3 (unbounded cut, true only at residue w = 6 * 1 = 6 in mod 72 when free of rel)
    let policy_pure_mod = ex_z(conj(
        conj(
            congr(ci(3).mul(v(0)), 4, 3),
            congr(ci(2).mul(v(0)), 6, 2),
        ),
        conj(
            cmp(CmpOp::Gt, v(0), v(1)),
            cmp(CmpOp::Lt, v(0), v(1).add(ci(12))),
        ),
    ));

    let envs = vec![vec![ExactInt::from_i128(0)], vec![ExactInt::from_i128(5)], vec![ExactInt::from_i128(14)]];
    let mut smt = Vec::new();
    let mut expected = Vec::new();
    for (f, has_env) in [
        (&policy_rel_adom, false),
        (&policy_pure_cut, true),
        (&policy_pure_mod, true),
    ] {
        let philly = compile_lia_philly_rqc(false, f).unwrap();
        let baseline = compile_lia(f).unwrap();
        let env_list: Vec<&[ExactInt]> = if has_env {
            envs.iter().map(|e| e.as_slice()).collect()
        } else {
            vec![&[]]
        };
        for env in env_list {
            for anchor in 0..tr.len() {
                let p_ans = try_eval_lia_philly_plan(&philly, &tr, anchor, env).unwrap();
                let b_ans = try_eval_lia_plan(&baseline, &tr, anchor, env).unwrap();
                assert_eq!(p_ans, b_ans);
                expected.push(p_ans);
                smt.push(int_to_smt_query(f, &tr, anchor, env));
            }
        }
    }
    let z3 = run_z3_lia_batch(&smt);
    assert_eq!(z3.len(), expected.len());
    for (idx, exp) in expected.iter().enumerate() {
        assert_eq!(z3[idx], Some(*exp), "joint period M=lcm mismatch idx={idx}");
    }

    // 2. Mixed 1-point equality + large non-target congruence (`coeff == 0` -> budget ignores 20_000)
    let large_free_congr = ex_z(conj(
        cmp(CmpOp::Eq, v(0), v(1).add(ci(7))),
        congr(v(1), 20_000, 3),
    ));
    let free_plan = compile_lia_philly_rqc(false, &large_free_congr).unwrap();
    let free_base = compile_lia(&large_free_congr).unwrap();
    let mut free_smt = Vec::new();
    let mut free_vals = Vec::new();
    for v1 in [3i128, 20_003, 4] {
        let env = [ExactInt::from_i128(v1)];
        let pv = try_eval_lia_philly_plan(&free_plan, &tr, 0, &env).unwrap();
        let bv = try_eval_lia_plan(&free_base, &tr, 0, &env).unwrap();
        assert_eq!(pv, bv);
        free_vals.push(pv);
        free_smt.push(int_to_smt_query(&large_free_congr, &tr, 0, &env));
    }
    let free_z3 = run_z3_lia_batch(&free_smt);
    for (idx, val) in free_vals.iter().enumerate() {
        assert_eq!(free_z3[idx], Some(*val));
    }

    // 3. Target period > MAX_LIA_ENUM_PERIOD (16_384) MUST return PeriodOverflow
    for bad in [
        ex_z(congr(v(0), 16_385, 0)),
        ex_z(congr(ci(2).mul(v(0)), 8_193, 0)),
        ex_z(conj(congr(v(0), 127, 0), congr(v(0), 131, 0))),
        ex_z(cmp(CmpOp::Eq, ci(16_385).mul(v(0)), ci(0))),
    ] {
        assert_eq!(
            rqc_collapse_lia_philly(false, &bad),
            Err(LiaPhillyRqcError::PeriodOverflow)
        );
        assert_eq!(
            compile_lia_philly_rqc(false, &bad),
            Err(LiaPhillyRqcError::PeriodOverflow)
        );
    }
}

#[test]
fn lemma_1_12_db_separation_rel_tp_and_per_snapshot_guard() {
    // 1. Direct Rel coupling + multi-binder ExZ + Tp(0)
    let mut s0 = IntSnapshot::new();
    s0.insert("R", vec![vec![ExactInt::from_i128(50)]]);
    s0.insert("P", vec![vec![ExactInt::from_i128(2), ExactInt::from_i128(6)]]);
    let mut s1 = IntSnapshot::new();
    s1.insert("R", vec![vec![ExactInt::from_i128(51)]]);
    s1.insert(
        "P",
        vec![
            vec![ExactInt::from_i128(2), ExactInt::from_i128(7)],
            vec![ExactInt::from_i128(4), ExactInt::from_i128(4)],
        ],
    );
    let tr = IntIndexedTrace::from_parts(
        vec![ExactRat::from_i64(0), ExactRat::from_i64(2)],
        vec![s0, s1],
        50,
    )
    .unwrap();

    let coupled_rel = ex_z(ex_z(conj(
        rel("P", vec![1, 0]),
        conj(
            rel("R", vec![0]),
            cmp(CmpOp::Eq, v(1).add(ci(2).mul(v(0))), ci(104)),
        ),
    )));
    let dup_rel = ex_z(conj(
        rel("P", vec![0, 0]),
        cmp(CmpOp::Gt, v(0), ci(3)),
    ));
    let tp_and_rel = ex_z(conj(IntFormula::Tp(0), rel("R", vec![0])));

    assert_eq!(
        compile_lia_philly_rqc(false, &tp_and_rel),
        Err(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain)
    );

    let p_rel = compile_lia_philly_rqc(false, &coupled_rel).unwrap();
    let b_rel = compile_lia(&coupled_rel).unwrap();
    let p_dup = compile_lia_philly_rqc(false, &dup_rel).unwrap();
    let b_dup = compile_lia(&dup_rel).unwrap();
    let p_tp = compile_lia_philly_rqc(true, &tp_and_rel).unwrap();
    let b_tp = compile_lia(&tp_and_rel).unwrap();

    let mut smt = Vec::new();
    let mut vals = Vec::new();
    for anchor in 0..2 {
        for (ph, base, f) in [
            (&p_rel, &b_rel, &coupled_rel),
            (&p_dup, &b_dup, &dup_rel),
            (&p_tp, &b_tp, &tp_and_rel),
        ] {
            let pv = try_eval_lia_philly_plan(ph, &tr, anchor, &[]).unwrap();
            let bv = try_eval_lia_plan(base, &tr, anchor, &[]).unwrap();
            assert_eq!(pv, bv);
            vals.push(pv);
            smt.push(int_to_smt_query(f, &tr, anchor, &[]));
        }
    }
    let z3 = run_z3_lia_batch(&smt);
    for (idx, v_exp) in vals.iter().enumerate() {
        assert_eq!(z3[idx], Some(*v_exp), "lemma_1_12 mismatch idx={idx}");
    }

    // 2. Union-only vs per-snapshot check at normal base_idx AND near usize::MAX
    for (union_base, valid_base) in [(50usize, 50usize), (usize::MAX - 3, usize::MAX - 2)] {
        let ua = union_base as i128;
        let ub = ua + 1;
        let uc = ua + 2;

        // Union of active_domain_values has {ua, ub, uc}, but snapshot 0 has {ub} and snapshot 1 has {ua}!
        let mut u0 = IntSnapshot::new();
        u0.insert("R", vec![vec![ExactInt::from_i128(ub)]]);
        let mut u1 = IntSnapshot::new();
        u1.insert("R", vec![vec![ExactInt::from_i128(ua)]]);
        let mut u2 = IntSnapshot::new();
        u2.insert("R", vec![vec![ExactInt::from_i128(uc)]]);
        let union_only = IntIndexedTrace::from_parts(
            vec![ExactRat::from_i64(0), ExactRat::from_i64(5), ExactRat::from_i64(10)],
            vec![u0, u1, u2],
            union_base,
        )
        .unwrap();
        assert!(union_only.active_domain_values().contains(&ExactInt::from_i128(ua)));
        assert!(union_only.active_domain_values().contains(&ExactInt::from_i128(ub)));
        assert!(union_only.active_domain_values().contains(&ExactInt::from_i128(uc)));
        for anchor in 0..3 {
            assert_eq!(
                try_eval_lia_philly_plan(&p_tp, &union_only, anchor, &[]),
                Err(LiaPhillyRqcError::TimesNotInDataDomain)
            );
        }

        // Valid per-snapshot trace at large base_idx
        let a = valid_base as i128;
        let b = a + 1;
        let mut g0 = IntSnapshot::new();
        g0.insert("TS", vec![vec![ExactInt::from_i128(a)]]);
        let mut g1 = IntSnapshot::new();
        g1.insert("R", vec![vec![ExactInt::from_i128(b)]]);
        let valid = IntIndexedTrace::from_parts(
            vec![ExactRat::from_i64(0), ExactRat::from_i64(1)],
            vec![g0, g1],
            valid_base,
        )
        .unwrap();
        let pv0 = try_eval_lia_philly_plan(&p_tp, &valid, 0, &[]).unwrap();
        let bv0 = try_eval_lia_plan(&b_tp, &valid, 0, &[]).unwrap();
        let pv1 = try_eval_lia_philly_plan(&p_tp, &valid, 1, &[]).unwrap();
        let bv1 = try_eval_lia_plan(&b_tp, &valid, 1, &[]).unwrap();
        assert_eq!((pv0, pv1), (false, true));
        assert_eq!((pv0, pv1), (bv0, bv1));
    }
}

#[test]
fn cross_adom_two_sided_temporal_empty_domain_and_error_precedence() {
    let mut s0 = IntSnapshot::new();
    s0.insert("A", vec![vec![ExactInt::from_i128(2)], vec![ExactInt::from_i128(9)]]);
    s0.insert("B", vec![vec![ExactInt::from_i128(4)]]);
    let mut s1 = IntSnapshot::new();
    s1.insert("A", vec![vec![ExactInt::from_i128(6)]]);
    s1.insert("B", vec![vec![ExactInt::from_i128(1)]]);
    let mut s2 = IntSnapshot::new();
    s2.insert("A", vec![vec![ExactInt::from_i128(8)]]);
    s2.insert("B", vec![vec![ExactInt::from_i128(5)]]);
    let tr = IntIndexedTrace::from_parts(
        vec![ExactRat::from_i64(0), ExactRat::from_i64(1), ExactRat::from_i64(2)],
        vec![s0, s1, s2],
        0,
    )
    .unwrap();

    let iv = Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(2));
    let inner_since = IntFormula::Since(
        iv.clone(),
        Box::new(neg(cmp(CmpOp::Eq, v(1), ci(0)))),
        Box::new(rel("B", vec![1])),
    );
    let ex2 = ex_z(conj(
        cmp(CmpOp::Lt, v(1), v(0)),
        conj(congr(v(0), 2, 1), inner_since),
    ));
    let ex1 = ex_z(IntFormula::Once(iv.clone(), Box::new(ex2)));
    let policy = adom(conj(
        rel("A", vec![0]),
        disj(
            ex1,
            IntFormula::Eventually(
                iv.clone(),
                Box::new(IntFormula::Next(
                    Interval::closed_point(ExactRat::from_i64(1)),
                    Box::new(cmp(CmpOp::Gt, v(0), ci(10))),
                )),
            ),
        ),
    ));

    let three_layer = ex_z(conj(
        congr(ci(2).mul(v(0)), 4, 2),
        ex_z(ex_z(IntFormula::Until(
            iv,
            Box::new(truth(true)),
            Box::new(conj(
                IntFormula::Prev(
                    Interval::closed_point(ExactRat::from_i64(1)),
                    Box::new(rel("B", vec![0])),
                ),
                disj(
                    cmp(CmpOp::Eq, v(2).add(v(1)), v(0)),
                    neg(cmp(CmpOp::Ge, v(0), ci(3))),
                ),
            )),
        ))),
    ));

    let empty_tr = IntIndexedTrace::from_parts(
        vec![ExactRat::from_i64(0), ExactRat::from_i64(1)],
        vec![IntSnapshot::new(), IntSnapshot::new()],
        0,
    )
    .unwrap();
    let empty_adom_policy = disj(
        adom(rel("A", vec![0])),
        ex_z(IntFormula::Since(
            Interval::closed(ExactRat::from_i64(0), ExactRat::from_i64(1)),
            Box::new(truth(true)),
            Box::new(conj(neg(rel("B", vec![0])), congr(v(0), 3, 2))),
        )),
    );

    let mut smt = Vec::new();
    let mut vals = Vec::new();
    for (f, t) in [
        (&policy, &tr),
        (&three_layer, &tr),
        (&empty_adom_policy, &empty_tr),
    ] {
        let ph = compile_lia_philly_rqc(false, f).unwrap();
        let base = compile_lia(f).unwrap();
        for anchor in 0..t.len() {
            let pv = try_eval_lia_philly_plan(&ph, t, anchor, &[]).unwrap();
            let bv = try_eval_lia_plan(&base, t, anchor, &[]).unwrap();
            assert_eq!(pv, bv);
            vals.push(pv);
            smt.push(int_to_smt_query(f, t, anchor, &[]));
        }
    }
    let z3 = run_z3_lia_batch(&smt);
    for (idx, exp) in vals.iter().enumerate() {
        assert_eq!(z3[idx], Some(*exp), "cross_adom/empty mismatch idx={idx}");
    }

    // Precedence checks: MalformedInterval > InvalidModulus > UnboundedHorizon / UnguardedAdom / BoundTp / NonLinear
    let neg_iv = Interval::closed(ExactRat::from_i64(-2), ExactRat::from_i64(-1));
    let mod_zero = congr(v(0), 0, 0);
    let nonlin = cmp(CmpOp::Eq, v(0).mul(v(0)), ci(0));
    let bound_tp_nonlin = ex_z(conj(IntFormula::Tp(0), nonlin));
    let all_bad = IntFormula::Prev(
        neg_iv,
        Box::new(adom(conj(mod_zero.clone(), bound_tp_nonlin.clone()))),
    );
    assert_eq!(
        compile_lia_philly_rqc(false, &all_bad),
        Err(LiaPhillyRqcError::Compile(LiaCompileError::MalformedInterval))
    );
    assert_eq!(
        compile_lia_philly_rqc(false, &conj(mod_zero, bound_tp_nonlin)),
        Err(LiaPhillyRqcError::Compile(LiaCompileError::InvalidModulus))
    );
    let non_const_zero_coeff = ex_z(cmp(
        CmpOp::Eq,
        v(1).sub(v(1)).mul(v(0)).add(v(0)),
        ci(0),
    ));
    assert!(!is_linear_in_ex_z(&non_const_zero_coeff));
    assert_eq!(
        compile_lia_philly_rqc(false, &non_const_zero_coeff),
        Err(LiaPhillyRqcError::NonLinearExZTarget)
    );
}

#[test]
fn two_mib_stack_deep_nesting_stress() {
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            let mut s = IntSnapshot::new();
            s.insert("R", vec![vec![ExactInt::from_i128(3)]]);
            let tr = IntIndexedTrace::from_parts(
                vec![ExactRat::from_i64(0), ExactRat::from_i64(1)],
                vec![s.clone(), s],
                0,
            )
            .unwrap();

            // 1. Depth 8,192 IntPoly (1 * ... * Var(0)) inside depth 8,192 Neg/Conj under ExZ
            let mut poly = v(0);
            for _ in 0..8_192 {
                poly = ci(1).mul(poly);
            }
            let mut body = cmp(CmpOp::Eq, poly, ci(3));
            for _ in 0..8_192 {
                body = neg(conj(truth(true), body));
            }
            let deep = ex_z(body);
            assert!(is_linear_in_ex_z(&deep));
            assert!(has_no_bound_ex_z_tp(&deep));
            let collapsed = rqc_collapse_lia_philly(false, &deep).unwrap();
            assert!(is_no_ex_z(&collapsed));
            let plan = compile_lia_philly_rqc(false, &deep).unwrap();
            assert!(plan.is_wf());
            assert_eq!(try_eval_lia_philly_plan(&plan, &tr, 0, &[]), Ok(true));

            // 2. Depth 8,192 Disj/Prev chain inside ExZ + ExAdom
            let mut chain = adom(conj(rel("R", vec![0]), cmp(CmpOp::Eq, v(1), v(0))));
            for _ in 0..8_192 {
                chain = disj(
                    truth(false),
                    IntFormula::Prev(Interval::closed(ExactRat::zero(), ExactRat::from_i64(1)), Box::new(chain)),
                );
            }
            let deep_temporal = ex_z(chain);
            let t_plan = compile_lia_philly_rqc(false, &deep_temporal).unwrap();
            assert_eq!(try_eval_lia_philly_plan(&t_plan, &tr, 0, &[]), Ok(false));
            assert_eq!(try_eval_lia_philly_plan(&t_plan, &tr, 1, &[]), Ok(false));
        })
        .expect("spawn 2 MiB stack thread");
    handle.join().expect("2 MiB stack thread panicked");
}

fn assert_philly_lia_z3_at_all_anchors(
    formula: &IntFormula,
    philly: &crv_core::lia_rqc_philly::LiaPhillyCollapsedPlan,
    trace: &IntIndexedTrace,
    cases: &[(&[ExactInt], &[bool])],
) {
    let baseline = compile_lia(formula).expect("compile baseline LIA plan");
    let mut queries = Vec::new();
    let mut expected = Vec::new();
    for &(env, answers) in cases {
        assert_eq!(answers.len(), trace.len());
        for (anchor, &answer) in answers.iter().enumerate() {
            assert_eq!(
                try_eval_lia_philly_plan(philly, trace, anchor, env),
                Ok(answer),
                "Philly evaluation at anchor {anchor}, env {env:?}"
            );
            assert_eq!(
                try_eval_lia_plan(&baseline, trace, anchor, env),
                Ok(answer),
                "baseline LIA evaluation at anchor {anchor}, env {env:?}"
            );
            queries.push(int_to_smt_query(formula, trace, anchor, env));
            expected.push((answer, anchor, env));
        }
    }
    let z3 = run_z3_lia_batch(&queries);
    assert_eq!(z3.len(), expected.len());
    for (actual, (answer, anchor, env)) in z3.into_iter().zip(expected) {
        assert_eq!(
            actual,
            Some(answer),
            "Z3 evaluation at anchor {anchor}, env {env:?}"
        );
    }
}

#[test]
fn joint_scaled_period_across_prev_since_and_until() {
    let marker = ExactInt::from_i64(99);
    let snapshots = [
        &["Past", "Ready"][..],
        &["Open", "Ready"],
        &["Open", "Past", "Ready"],
        &["Future", "Ready"],
        &["Open", "Past", "Ready"],
        &["Open", "Future"],
        &["Future"],
    ]
    .into_iter()
    .map(|relations| {
        let mut snapshot = IntSnapshot::new();
        for name in relations {
            snapshot.insert(*name, vec![vec![marker.clone()]]);
        }
        snapshot
    })
    .collect();
    let timestamps = [0, 1, 3, 5, 6, 8, 11].map(ExactRat::from_i64).to_vec();
    let trace = IntIndexedTrace::from_parts(timestamps, snapshots, 0).unwrap();

    // L = lcm(4, 6, 3) = 12 and M = lcm(12, 3*6, 2*9, 4*5) = 180.
    // The residues give z = 2 mod 15. The strict cuts at 17 and 47 leave z = 32
    // as the sole witness, one full scaled period from either cut.
    let prev = IntFormula::Prev(
        Interval::closed(ExactRat::from_i64(1), ExactRat::from_i64(2)),
        Box::new(conj(
            rel("Ready", vec![1]),
            cmp(CmpOp::Gt, ci(4).mul(v(0)), ci(4 * 17)),
        )),
    );
    let window = Interval::closed(ExactRat::from_i64(2), ExactRat::from_i64(3));
    let since = IntFormula::Since(
        window.clone(),
        Box::new(rel("Open", vec![1])),
        Box::new(conj(rel("Past", vec![1]), congr(ci(4).mul(v(0)), 6, 2))),
    );
    let until = IntFormula::Until(
        window,
        Box::new(cmp(CmpOp::Gt, ci(-3).mul(v(0)), ci(-3 * 47))),
        Box::new(conj(
            rel("Future", vec![1]),
            conj(congr(ci(6).mul(v(0)), 9, 3), congr(ci(-3).mul(v(0)), 5, 4)),
        )),
    );
    let formula = ex_z(conj(prev, conj(since, until)));
    let philly = compile_lia_philly_rqc(false, &formula).expect("compile joint period of 180");
    assert_philly_lia_z3_at_all_anchors(
        &formula,
        &philly,
        &trace,
        &[(&[marker], &[false, false, true, false, false, true, false])],
    );
}

#[test]
fn joint_period_budget_accepts_exact_limit_and_rejects_lcm_overflow() {
    use crv_core::lia_rqc::MAX_LIA_ENUM_PERIOD;

    assert_eq!(MAX_LIA_ENUM_PERIOD, 16_384);
    let trace =
        IntIndexedTrace::from_parts(vec![ExactRat::zero()], vec![IntSnapshot::new()], 0).unwrap();

    // L = 2 and q = 1, so M = MAX_LIA_ENUM_PERIOD. The cut is itself on the
    // congruence class, so the first strictly greater witness is at delta = +M.
    let at_limit = ex_z(conj(
        congr(ci(2).mul(v(0)), MAX_LIA_ENUM_PERIOD, 2),
        cmp(CmpOp::Gt, v(0), ci(MAX_LIA_ENUM_PERIOD as i128 + 1)),
    ));
    let philly = compile_lia_philly_rqc(false, &at_limit).expect("compile at the period budget");
    assert_philly_lia_z3_at_all_anchors(&at_limit, &philly, &trace, &[(&[], &[true])]);

    // L = 4, m = 4097, and q*m = 8194 each fit the budget, but M = 16388.
    let above_limit = ex_z(conj(
        cmp(CmpOp::Le, ci(4).mul(v(0)), ci(12)),
        congr(ci(2).mul(v(0)), MAX_LIA_ENUM_PERIOD / 4 + 1, 2),
    ));
    assert_eq!(
        rqc_collapse_lia_philly(false, &above_limit),
        Err(LiaPhillyRqcError::PeriodOverflow)
    );
    assert_eq!(
        compile_lia_philly_rqc(false, &above_limit),
        Err(LiaPhillyRqcError::PeriodOverflow)
    );
}

#[test]
fn point_window_timepoint_closure_requires_each_original_snapshot() {
    let base_idx = 40;
    let missing_index = 2;
    let timepoint = |i| ExactInt::from_i128((base_idx + i) as i128);
    let payload = ExactInt::from_i64;
    let mut snapshots: Vec<_> = [7, 8, 9, 7, 8]
        .into_iter()
        .enumerate()
        .map(|(i, value)| {
            let mut snapshot = IntSnapshot::new();
            snapshot.insert("Sample", vec![vec![payload(value), timepoint(i)]]);
            snapshot
        })
        .collect();
    snapshots[0].insert(
        "Sample",
        vec![
            vec![payload(7), timepoint(0)],
            vec![payload(9), timepoint(missing_index)],
        ],
    );
    snapshots[missing_index].insert(
        "Sample",
        vec![
            vec![payload(9), timepoint(missing_index)],
            vec![payload(7), timepoint(3)],
        ],
    );
    let timestamps = [0, 0, 2, 2, 5].map(ExactRat::from_i64).to_vec();
    let trace = IntIndexedTrace::from_parts(timestamps, snapshots, base_idx).unwrap();
    let point = Interval::closed_point(ExactRat::zero());
    let formula = ex_z(IntFormula::Once(
        point.clone(),
        Box::new(conj(IntFormula::Tp(0), rel("Sample", vec![1, 0]))),
    ));
    let philly = compile_lia_philly_rqc(true, &formula).expect("compile separated timepoint plan");
    assert_eq!(philly.past(), &ExactRat::zero());
    assert_eq!(philly.future(), &ExactRat::zero());
    let env = [payload(7)];
    assert_philly_lia_z3_at_all_anchors(
        &formula,
        &philly,
        &trace,
        &[(&env, &[true, true, false, true, false])],
    );

    let mut snapshots = trace.snapshots().to_vec();
    snapshots[missing_index].insert("Sample", vec![vec![payload(7), timepoint(3)]]);
    let missing = IntIndexedTrace::from_parts(trace.ts().to_vec(), snapshots, base_idx).unwrap();
    let active_domain = missing.active_domain_values();
    assert!((0..missing.len()).all(|i| active_domain.contains(&timepoint(i))));
    assert!(
        !missing.snapshots()[missing_index]
            .active_domain_values()
            .contains(&timepoint(missing_index))
    );
    assert!(!point.contains(&missing.ts()[missing_index].sub(&missing.ts()[0])));
    for anchor in 0..missing.len() {
        assert_eq!(
            try_eval_lia_philly_plan(&philly, &missing, anchor, &env),
            Err(LiaPhillyRqcError::TimesNotInDataDomain),
            "trace-wide separation check at anchor {anchor}"
        );
    }
    assert_eq!(
        compile_lia_philly_rqc(false, &formula),
        Err(LiaPhillyRqcError::BoundIntTpRequiresTimesInDomain)
    );
}

#[test]
fn negated_quantifiers_sample_both_cut_endpoints_at_zero_time_steps() {
    let timestamps = [0, 1, 1, 3, 4, 4, 6].map(ExactRat::from_i64).to_vec();
    let snapshots = timestamps.iter().map(|_| IntSnapshot::new()).collect();
    let trace = IntIndexedTrace::from_parts(timestamps, snapshots, 0).unwrap();
    let point = Interval::closed_point(ExactRat::zero());

    // L = lcm(3, 2) = 6 and M = lcm(6, 2*4) = 24. With env[0] = 101,
    // z = 1 mod 4 first holds strictly above 101 at 105 and strictly below
    // -99 at -103. The residue seeds are between the cuts, and the nearest
    // witnesses are at +M and -M in the respective scaled cut neighborhoods.
    let prev = IntFormula::Prev(
        point.clone(),
        Box::new(cmp(CmpOp::Gt, ci(3).mul(v(0)), ci(3).mul(v(1)))),
    );
    let next = IntFormula::Next(
        point,
        Box::new(cmp(
            CmpOp::Gt,
            ci(-2).mul(v(0)),
            ci(-2).mul(ci(2).sub(v(1))),
        )),
    );
    let eligible = conj(
        congr(ci(3).mul(v(0)), 4, 3),
        cmp(CmpOp::Eq, ci(0).mul(v(0)), v(2)),
    );
    let universal = neg(ex_z(conj(
        eligible.clone(),
        disj(prev.clone(), next.clone()),
    )));
    let existential = ex_z(neg(disj(neg(eligible), conj(neg(prev), neg(next)))));

    let zero_step = [false, true, true, false, true, true, false];
    let envs =
        [[100, 0], [101, 0], [102, 0], [101, 1]].map(|values| values.map(ExactInt::from_i64));
    for (formula, is_universal) in [(&universal, true), (&existential, false)] {
        let philly = compile_lia_philly_rqc(false, formula).expect("compile negated quantifier");
        let holds_on_step = zero_step.map(|has_step| has_step != is_universal);
        let zero_guard_false = [is_universal; 7];
        assert_philly_lia_z3_at_all_anchors(
            formula,
            &philly,
            &trace,
            &[
                (&envs[0], &holds_on_step),
                (&envs[1], &holds_on_step),
                (&envs[2], &holds_on_step),
                (&envs[3], &zero_guard_false),
            ],
        );
    }
}
