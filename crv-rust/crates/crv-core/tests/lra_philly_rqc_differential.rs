#![forbid(unsafe_code)]

use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::compiler::{compile_lra, try_eval_plan};
use crv_core::formula::{ArithAtom, CoreFormula, Poly};
use crv_core::interval::{Interval, RightBound};
use crv_core::lra_rqc_philly::{
    LraPhillyRqcError, compile_lra_philly_rqc, has_linear_ex_r_targets, has_no_bound_real_lra_tp,
    is_no_ex_r, rqc_collapse_lra_philly, try_eval_lra_philly_plan,
};
use crv_core::num::{BigRat, ExactRat};
use crv_core::rqc::CmpOp;
use crv_core::trace::{IndexedTrace, Snapshot};
use crv_core::CompileError;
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

    fn gen_nonzero_rat(&mut self, max_num: i64) -> ExactRat {
        loop {
            let r = self.gen_rat(max_num);
            if !r.is_zero() {
                return r;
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
        let lo_num = self.gen_range(0, 3);
        let span = self.gen_range(0, 4);
        let left = ExactRat::new(lo_num as i128, 2);
        let right = ExactRat::new((lo_num + span) as i128, 2);
        if span == 0 {
            Interval::closed_point(left)
        } else {
            Interval {
                left,
                right: RightBound::Finite(right),
                left_open: (self.next_u32() % 2) == 1,
                right_open: (self.next_u32() % 2) == 1,
            }
        }
    }
}

fn rat(n: i64) -> ExactRat {
    ExactRat::from_i64(n)
}

fn c(r: ExactRat) -> Poly {
    Poly::Const(r)
}

fn ci(n: i64) -> Poly {
    Poly::Const(rat(n))
}

fn v(idx: usize) -> Poly {
    Poly::Var(idx)
}

fn atom(op: CmpOp, lhs: Poly, rhs: Poly) -> CoreFormula {
    CoreFormula::Atom(ArithAtom::new(op, lhs, rhs))
}

fn rel(name: &str, args: Vec<usize>) -> CoreFormula {
    CoreFormula::Rel {
        rel: name.to_string(),
        args,
    }
}

fn truth(b: bool) -> CoreFormula {
    if b {
        atom(CmpOp::Eq, ci(0), ci(0))
    } else {
        atom(CmpOp::Eq, ci(0), ci(1))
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

fn poly_smt(p: &Poly, env_terms: &[String]) -> String {
    match p {
        Poly::Const(q) => q.to_smtlib_real(),
        Poly::Var(idx) => env_terms
            .get(*idx)
            .cloned()
            .unwrap_or_else(|| "0.0".to_string()),
        Poly::Add(a, b) => format!("(+ {} {})", poly_smt(a, env_terms), poly_smt(b, env_terms)),
        Poly::Sub(a, b) => format!("(- {} {})", poly_smt(a, env_terms), poly_smt(b, env_terms)),
        Poly::Mul(a, b) => format!("(* {} {})", poly_smt(a, env_terms), poly_smt(b, env_terms)),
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

fn core_formula_smt(
    f: &CoreFormula,
    trace: &IndexedTrace,
    anchor: usize,
    env_terms: &[String],
    adom_vals: &[ExactRat],
    next_qvar: &mut usize,
) -> String {
    match f {
        CoreFormula::Atom(a) => {
            cmp_op_smt(a.op, &poly_smt(&a.lhs, env_terms), &poly_smt(&a.rhs, env_terms))
        }
        CoreFormula::Rel { rel: name, args } => {
            let tuples = trace.snapshots()[anchor].tuples_for(name);
            let mut disj = Vec::new();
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
                            .unwrap_or_else(|| "0.0".to_string());
                        format!("(= {lhs} {})", val.to_smtlib_real())
                    })
                    .collect();
                disj.push(and_smt(eqs));
            }
            or_smt(disj)
        }
        CoreFormula::Tp(idx) => {
            let lhs = env_terms
                .get(*idx)
                .cloned()
                .unwrap_or_else(|| "0.0".to_string());
            let tp = ExactRat::from_i128((trace.base_idx() + anchor) as i128);
            format!("(= {lhs} {})", tp.to_smtlib_real())
        }
        CoreFormula::Neg(p) => {
            format!(
                "(not {})",
                core_formula_smt(p, trace, anchor, env_terms, adom_vals, next_qvar)
            )
        }
        CoreFormula::Conj(p, q) => and_smt(vec![
            core_formula_smt(p, trace, anchor, env_terms, adom_vals, next_qvar),
            core_formula_smt(q, trace, anchor, env_terms, adom_vals, next_qvar),
        ]),
        CoreFormula::Disj(p, q) => or_smt(vec![
            core_formula_smt(p, trace, anchor, env_terms, adom_vals, next_qvar),
            core_formula_smt(q, trace, anchor, env_terms, adom_vals, next_qvar),
        ]),
        CoreFormula::Prev(iv, p) => {
            if anchor > 0 {
                let dt = trace.ts()[anchor].sub(&trace.ts()[anchor - 1]);
                if iv.contains(&dt) {
                    core_formula_smt(p, trace, anchor - 1, env_terms, adom_vals, next_qvar)
                } else {
                    "false".to_string()
                }
            } else {
                "false".to_string()
            }
        }
        CoreFormula::Next(iv, p) => {
            if anchor + 1 < trace.ts().len() {
                let dt = trace.ts()[anchor + 1].sub(&trace.ts()[anchor]);
                if iv.contains(&dt) {
                    core_formula_smt(p, trace, anchor + 1, env_terms, adom_vals, next_qvar)
                } else {
                    "false".to_string()
                }
            } else {
                "false".to_string()
            }
        }
        CoreFormula::Once(iv, p) => {
            let mut disj = Vec::new();
            for j in 0..=anchor {
                let dt = trace.ts()[anchor].sub(&trace.ts()[j]);
                if iv.contains(&dt) {
                    disj.push(core_formula_smt(
                        p, trace, j, env_terms, adom_vals, next_qvar,
                    ));
                }
            }
            or_smt(disj)
        }
        CoreFormula::Eventually(iv, p) => {
            let mut disj = Vec::new();
            for j in anchor..trace.ts().len() {
                let dt = trace.ts()[j].sub(&trace.ts()[anchor]);
                if iv.contains(&dt) {
                    disj.push(core_formula_smt(
                        p, trace, j, env_terms, adom_vals, next_qvar,
                    ));
                }
            }
            or_smt(disj)
        }
        CoreFormula::Since(iv, p, q) => {
            let mut disj = Vec::new();
            for j in 0..=anchor {
                let dt = trace.ts()[anchor].sub(&trace.ts()[j]);
                if iv.contains(&dt) {
                    let mut branch = Vec::new();
                    branch.push(core_formula_smt(
                        q, trace, j, env_terms, adom_vals, next_qvar,
                    ));
                    for k in (j + 1)..=anchor {
                        branch.push(core_formula_smt(
                            p, trace, k, env_terms, adom_vals, next_qvar,
                        ));
                    }
                    disj.push(and_smt(branch));
                }
            }
            or_smt(disj)
        }
        CoreFormula::Until(iv, p, q) => {
            let mut disj = Vec::new();
            for j in anchor..trace.ts().len() {
                let dt = trace.ts()[j].sub(&trace.ts()[anchor]);
                if iv.contains(&dt) {
                    let mut branch = Vec::new();
                    branch.push(core_formula_smt(
                        q, trace, j, env_terms, adom_vals, next_qvar,
                    ));
                    for k in anchor..j {
                        branch.push(core_formula_smt(
                            p, trace, k, env_terms, adom_vals, next_qvar,
                        ));
                    }
                    disj.push(and_smt(branch));
                }
            }
            or_smt(disj)
        }
        CoreFormula::ExAdom(p) => {
            let mut disj = Vec::new();
            for d in adom_vals {
                let mut inner_env = Vec::with_capacity(env_terms.len() + 1);
                inner_env.push(d.to_smtlib_real());
                inner_env.extend(env_terms.iter().cloned());
                disj.push(core_formula_smt(
                    p, trace, anchor, &inner_env, adom_vals, next_qvar,
                ));
            }
            or_smt(disj)
        }
        CoreFormula::ExR(p) => {
            let qid = *next_qvar;
            *next_qvar += 1;
            let qname = format!("z_{qid}");
            let mut inner_env = Vec::with_capacity(env_terms.len() + 1);
            inner_env.push(qname.clone());
            inner_env.extend(env_terms.iter().cloned());
            let body = core_formula_smt(p, trace, anchor, &inner_env, adom_vals, next_qvar);
            format!("(exists (({qname} Real)) {body})")
        }
    }
}

fn core_to_smt_query(
    f: &CoreFormula,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> String {
    let env_terms: Vec<String> = env.iter().map(ExactRat::to_smtlib_real).collect();
    let adom_vals = trace.active_domain_values();
    let mut next_qvar = 0usize;
    core_formula_smt(f, trace, anchor, &env_terms, &adom_vals, &mut next_qvar)
}

fn run_z3_batch(assertions: &[String]) -> Vec<Option<bool>> {
    let mut script = String::from("(set-logic LRA)\n");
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

fn make_trace(rng: &mut Lcg, len: usize, base_idx: usize, include_event_tp: bool) -> IndexedTrace {
    let mut ts = Vec::with_capacity(len);
    let mut cur = ExactRat::zero();
    for i in 0..len {
        if i > 0 {
            let step = rng.gen_range(0, 3) as i128;
            cur = cur.add(&ExactRat::new(step, 2));
        }
        ts.push(cur.clone());
    }
    let mut snapshots = Vec::with_capacity(len);
    for i in 0..len {
        let mut s = Snapshot::new();
        let n_r = rng.gen_range(0, 3) as usize;
        let r_tups: Vec<Vec<ExactRat>> = (0..n_r).map(|_| vec![rng.gen_rat(5)]).collect();
        s.insert("R", r_tups);

        let n_p = rng.gen_range(0, 3) as usize;
        let p_tups: Vec<Vec<ExactRat>> = (0..n_p)
            .map(|_| vec![rng.gen_rat(5), rng.gen_rat(5)])
            .collect();
        s.insert("P", p_tups);

        let n_g = rng.gen_range(1, 2) as usize;
        let g_tups: Vec<Vec<ExactRat>> = (0..n_g).map(|_| vec![rng.gen_rat(4)]).collect();
        s.insert("G", g_tups);

        if include_event_tp {
            let tp = ExactRat::from_i128((base_idx + i) as i128);
            s.insert("TS", vec![vec![tp]]);
        }
        snapshots.push(s);
    }
    IndexedTrace::from_parts(ts, snapshots, base_idx).unwrap()
}

#[derive(Clone)]
struct DiffCase {
    label: String,
    sep_tp: bool,
    formula: CoreFormula,
    trace: IndexedTrace,
    anchor: usize,
    env: Vec<ExactRat>,
}

#[test]
fn tri_party_differential_240_plus_cases_philly_vs_compile_lra_vs_z3() {
    let mut rng = Lcg(0xA11C_E5ED_2026_1210);
    let mut cases: Vec<DiffCase> = Vec::new();

    // Family A (44 cases): Single ExR with two-sided temporal operators + Rel coupling + free env var.
    for idx in 0..44 {
        let len = rng.gen_range(3, 5) as usize;
        let base_idx = rng.gen_range(0, 12) as usize;
        let trace = make_trace(&mut rng, len, base_idx, false);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let env = vec![rng.gen_rat(5)];

        let c1 = rng.gen_nonzero_rat(4);
        let c2 = rng.gen_rat(4);
        let b1 = rng.gen_rat(5);
        let c3 = rng.gen_nonzero_rat(3);
        let b2 = rng.gen_rat(5);
        let op1 = rng.gen_cmp_op();
        let op2 = rng.gen_cmp_op();
        let iv1 = rng.gen_interval();
        let iv2 = rng.gen_interval();

        let lin1 = atom(op1, c(c1).mul(v(0)).add(c(c2).mul(v(1))), c(b1));
        let lin2 = atom(op2, c(c3).mul(v(0)), v(1).add(c(b2)));
        let r_atom = rel("R", vec![0]);

        let body = match idx % 4 {
            0 => CoreFormula::Conj(
                Box::new(CoreFormula::Once(iv1, Box::new(r_atom))),
                Box::new(CoreFormula::Conj(Box::new(lin1), Box::new(CoreFormula::Eventually(iv2, Box::new(lin2))))),
            ),
            1 => CoreFormula::Since(iv1, Box::new(lin1), Box::new(CoreFormula::Conj(Box::new(r_atom), Box::new(lin2)))),
            2 => CoreFormula::Until(iv1, Box::new(lin1), Box::new(CoreFormula::Disj(Box::new(r_atom), Box::new(CoreFormula::Neg(Box::new(lin2)))))),
            _ => CoreFormula::Disj(
                Box::new(CoreFormula::Prev(iv1, Box::new(CoreFormula::Conj(Box::new(r_atom), Box::new(lin1))))),
                Box::new(CoreFormula::Next(iv2, Box::new(lin2))),
            ),
        };
        cases.push(DiffCase {
            label: format!("family_a_{idx}"),
            sep_tp: false,
            formula: CoreFormula::ExR(Box::new(body)),
            trace,
            anchor,
            env,
        });
    }

    // Family B (44 cases): 2-level nested ExR + ExAdom + non-convex Disj/Neg + mixed intervals.
    for idx in 0..44 {
        let len = rng.gen_range(3, 5) as usize;
        let base_idx = rng.gen_range(2, 20) as usize;
        let trace = make_trace(&mut rng, len, base_idx, false);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let env = vec![rng.gen_rat(4)];

        let c_inner = rng.gen_nonzero_rat(3);
        let c_outer = rng.gen_nonzero_rat(3);
        let shift = rng.gen_rat(4);
        let op_a = rng.gen_cmp_op();
        let op_b = rng.gen_cmp_op();
        let iv = rng.gen_interval();

        // Outer ExR binds Var(0) inside outer body; ExAdom binds y, inner ExR binds z:
        // Vars at inner ExR body: 0 -> z, 1 -> y (adom), 2 -> x (outer ExR), 3 -> e0 (free).
        let inner = CoreFormula::ExR(Box::new(CoreFormula::Conj(
            Box::new(CoreFormula::Once(
                iv.clone(),
                Box::new(atom(
                    op_a,
                    c(c_inner).mul(v(0)).sub(c(c_outer).mul(v(2))),
                    v(1).add(c(shift.clone())),
                )),
            )),
            Box::new(CoreFormula::Disj(
                Box::new(atom(op_b, v(0), v(3))),
                Box::new(CoreFormula::Neg(Box::new(atom(CmpOp::Eq, v(0), v(1))))),
            )),
        )));
        let guarded = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
            Box::new(rel("G", vec![0])),
            Box::new(inner),
        )));
        let outer = CoreFormula::ExR(Box::new(if idx % 2 == 0 {
            CoreFormula::Conj(Box::new(guarded), Box::new(rel("R", vec![0])))
        } else {
            CoreFormula::Eventually(iv, Box::new(guarded))
        }));
        cases.push(DiffCase {
            label: format!("family_b_{idx}"),
            sep_tp: false,
            formula: outer,
            trace,
            anchor,
            env,
        });
    }

    // Family C (40 cases): 3-level nested ExR with constant-coeff linear constraints & temporal wraps.
    for idx in 0..40 {
        let len = rng.gen_range(2, 4) as usize;
        let trace = make_trace(&mut rng, len, 0, false);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let env = vec![rng.gen_rat(3)];
        let k1 = rng.gen_nonzero_rat(3);
        let k2 = rng.gen_nonzero_rat(3);
        let k3 = rng.gen_nonzero_rat(3);
        let off = rng.gen_rat(4);
        let op1 = rng.gen_cmp_op();
        let op2 = rng.gen_cmp_op();
        let iv = rng.gen_interval();

        // Vars inside deepest ExR: 0=w, 1=z, 2=x, 3=e0
        let leaf1 = atom(op1, c(k1).mul(v(0)).add(c(k2).mul(v(1))), v(2).add(c(off)));
        let leaf2 = atom(op2, c(k3).mul(v(1)), v(3));
        let inner = CoreFormula::ExR(Box::new(CoreFormula::Conj(
            Box::new(leaf1),
            Box::new(CoreFormula::Once(iv.clone(), Box::new(leaf2))),
        )));
        let mid = CoreFormula::ExR(Box::new(CoreFormula::Disj(
            Box::new(inner),
            Box::new(CoreFormula::Neg(Box::new(atom(CmpOp::Eq, v(0), v(1))))),
        )));
        let top = if idx % 2 == 0 {
            CoreFormula::ExR(Box::new(CoreFormula::Since(iv, Box::new(truth(true)), Box::new(mid))))
        } else {
            CoreFormula::Until(iv, Box::new(truth(true)), Box::new(CoreFormula::ExR(Box::new(mid))))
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

    // Family D (40 cases): Rel coupling (unary, binary across two ExR binders, duplicate targets, Neg).
    for idx in 0..40 {
        let len = rng.gen_range(2, 4) as usize;
        let trace = make_trace(&mut rng, len, 5, false);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let off = rng.gen_rat(3);
        let op = rng.gen_cmp_op();
        let iv = rng.gen_interval();

        let formula = match idx % 4 {
            // Binary Rel coupling across 2 ExR binders: ∃x. ∃z. P(x, z) ∧ (x + z op off)
            0 => CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
                Box::new(rel("P", vec![1, 0])),
                Box::new(atom(op, v(1).add(v(0)), c(off))),
            ))))),
            // Duplicate target occurrence: ∃z. P(z, z) ∧ Once(R(z))
            1 => CoreFormula::ExR(Box::new(CoreFormula::Conj(
                Box::new(rel("P", vec![0, 0])),
                Box::new(CoreFormula::Once(iv, Box::new(rel("R", vec![0])))),
            ))),
            // Negated Rel under Until & ExR
            2 => CoreFormula::ExR(Box::new(CoreFormula::Until(
                iv,
                Box::new(CoreFormula::Neg(Box::new(rel("R", vec![0])))),
                Box::new(atom(op, v(0), c(off))),
            ))),
            // ExR wrapping Rel + ExAdom + linear shift
            _ => CoreFormula::ExR(Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                Box::new(rel("P", vec![1, 0])),
                Box::new(atom(op, ci(2).mul(v(1)), v(0).add(c(off)))),
            ))))),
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

    // Family E (40 cases): sep_tp = true with LraEventTimesInSnapshot + Tp inside/outside ExR.
    for idx in 0..40 {
        let len = rng.gen_range(3, 5) as usize;
        let base_idx = rng.gen_range(10, 25) as usize;
        let trace = make_trace(&mut rng, len, base_idx, true);
        let anchor = rng.gen_range(0, (len - 1) as i64) as usize;
        let op = rng.gen_cmp_op();
        let bound_val = ExactRat::from_i128((base_idx + anchor) as i128);
        let iv = rng.gen_interval();

        let f = if idx % 2 == 0 {
            CoreFormula::ExR(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Tp(0)),
                Box::new(CoreFormula::Once(
                    iv,
                    Box::new(atom(op, v(0), c(bound_val))),
                )),
            )))
        } else {
            CoreFormula::ExR(Box::new(CoreFormula::Conj(
                Box::new(rel("R", vec![0])),
                Box::new(CoreFormula::Eventually(
                    iv,
                    Box::new(CoreFormula::Conj(
                        Box::new(CoreFormula::Tp(0)),
                        Box::new(atom(op, v(0), c(bound_val))),
                    )),
                )),
            )))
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

    // Family F (32 cases): Empty domain, single-point trace, open-gap after/exact/negInf boundaries.
    for idx in 0..32 {
        let len = if idx % 3 == 0 { 1 } else { 3 };
        let snaps = (0..len).map(|_| Snapshot::new()).collect();
        let ts = (0..len).map(|k| ExactRat::from_i64(k as i64)).collect();
        let empty_trace = IndexedTrace::from_parts(ts, snaps, 7).unwrap();
        let anchor = len - 1;
        let b1 = rng.gen_rat(4);
        let b2 = b1.add(&ExactRat::new(1, 2));
        let f = match idx % 4 {
            // Unsatisfiable tight interval: z > b1 && z < b1
            0 => CoreFormula::ExR(Box::new(CoreFormula::Conj(
                Box::new(atom(CmpOp::Gt, v(0), c(b1.clone()))),
                Box::new(atom(CmpOp::Lt, v(0), c(b1))),
            ))),
            // Strict open cell: z > b1 && z < b2 (after virtual point!)
            1 => CoreFormula::ExR(Box::new(CoreFormula::Conj(
                Box::new(atom(CmpOp::Gt, v(0), c(b1))),
                Box::new(atom(CmpOp::Lt, v(0), c(b2))),
            ))),
            // NegInf witness over empty snapshot relation
            2 => CoreFormula::ExR(Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Neg(Box::new(rel("R", vec![0])))),
                Box::new(atom(CmpOp::Lt, v(0), c(b1))),
            ))),
            // Empty ExAdom false check combined with ExR
            _ => CoreFormula::Disj(
                Box::new(CoreFormula::ExAdom(Box::new(rel("R", vec![0])))),
                Box::new(CoreFormula::ExR(Box::new(atom(CmpOp::Eq, ci(2).mul(v(0)), c(b2))))),
            ),
        };
        cases.push(DiffCase {
            label: format!("family_f_degen_{idx}"),
            sep_tp: false,
            formula: f,
            trace: empty_trace,
            anchor,
            env: vec![],
        });
    }

    assert!(
        cases.len() >= 220,
        "expected >= 220 tri-party differential cases, got {}",
        cases.len()
    );

    let mut smt_queries = Vec::with_capacity(cases.len());
    let mut philly_results = Vec::with_capacity(cases.len());
    let mut lra_results = Vec::with_capacity(cases.len());

    for case in &cases {
        let collapsed = rqc_collapse_lra_philly(case.sep_tp, &case.formula).unwrap_or_else(|e| {
            panic!("collapse failed on {}: {e:?}", case.label);
        });
        assert!(
            is_no_ex_r(&collapsed),
            "collapsed formula still had ExR on {}",
            case.label
        );
        let philly_plan =
            compile_lra_philly_rqc(case.sep_tp, &case.formula).unwrap_or_else(|e| {
                panic!("compile_lra_philly_rqc failed on {}: {e:?}", case.label);
            });
        assert!(philly_plan.is_wf(), "plan not wf on {}", case.label);
        let philly_ans = try_eval_lra_philly_plan(
            &philly_plan,
            &case.trace,
            case.anchor,
            &case.env,
        )
        .unwrap_or_else(|e| {
            panic!("try_eval_lra_philly_plan failed on {}: {e:?}", case.label);
        });

        let lra_plan = compile_lra(&case.formula).unwrap_or_else(|e| {
            panic!("compile_lra failed on {}: {e:?}", case.label);
        });
        let lra_ans = try_eval_plan(&lra_plan, &case.trace, case.anchor, &case.env)
            .unwrap_or_else(|e| panic!("try_eval_plan failed on {}: {e:?}", case.label));

        assert_eq!(
            philly_ans, lra_ans,
            "Philly RQC ({philly_ans}) vs compile_lra ({lra_ans}) mismatch on {}",
            case.label
        );

        philly_results.push(philly_ans);
        lra_results.push(lra_ans);
        smt_queries.push(core_to_smt_query(
            &case.formula,
            &case.trace,
            case.anchor,
            &case.env,
        ));
    }

    let z3_results = run_z3_batch(&smt_queries);
    assert_eq!(z3_results.len(), cases.len());
    for (idx, case) in cases.iter().enumerate() {
        assert_eq!(
            z3_results[idx],
            Some(philly_results[idx]),
            "3-way mismatch on {} (philly={}, compile_lra={}, z3={:?})",
            case.label,
            philly_results[idx],
            lra_results[idx],
            z3_results[idx]
        );
    }
}

#[test]
fn lemma_1_12_db_separation_rel_and_tp_specialization() {
    // 1. Direct Rel coupling with linear combinations & multiple ExR binders.
    let mut s0 = Snapshot::new();
    s0.insert("R", vec![vec![rat(3)], vec![rat(5)]]);
    s0.insert("P", vec![vec![rat(2), rat(6)]]);
    s0.insert("TS", vec![vec![rat(50)]]);
    let mut s1 = Snapshot::new();
    s1.insert("R", vec![vec![rat(7)]]);
    s1.insert("P", vec![vec![rat(2), rat(7)], vec![rat(4), rat(4)]]);
    s1.insert("TS", vec![vec![rat(51)]]);
    let tr = IndexedTrace::from_parts(vec![rat(0), rat(2)], vec![s0.clone(), s1.clone()], 50).unwrap();

    // ∃z1. ∃z2. P(z1, z2) ∧ (z1 + 2*z2 = 14) -> sat at i=0 via (2,6) (2+12=14), unsat at i=1 ((2,7)=>16, (4,4)=>12)
    let coupled_rel = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(rel("P", vec![1, 0])),
        Box::new(atom(CmpOp::Eq, v(1).add(ci(2).mul(v(0))), ci(14))),
    )))));
    let plan_rel = compile_lra_philly_rqc(false, &coupled_rel).unwrap();
    let lra_rel = compile_lra(&coupled_rel).unwrap();

    // ∃z. Tp(z) ∧ R(z) -> sep_tp=false rejected; sep_tp=true succeeds.
    // On tr (base_idx=50): i=0 tp=50 not in R ({3,5}); let's also build tr_hit with 51 in R at i=1.
    let mut s1_hit = s1.clone();
    s1_hit.insert("R", vec![vec![rat(51)]]);
    let tr_hit = IndexedTrace::from_parts(vec![rat(0), rat(2)], vec![s0, s1_hit], 50).unwrap();

    let tp_and_rel = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Tp(0)),
        Box::new(rel("R", vec![0])),
    )));
    assert_eq!(
        compile_lra_philly_rqc(false, &tp_and_rel),
        Err(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain)
    );
    let plan_tp = compile_lra_philly_rqc(true, &tp_and_rel).unwrap();
    let lra_tp = compile_lra(&tp_and_rel).unwrap();

    let mut smt = Vec::new();
    let mut expected = Vec::new();
    for anchor in 0..2 {
        let p0 = try_eval_lra_philly_plan(&plan_rel, &tr, anchor, &[]).unwrap();
        let l0 = try_eval_plan(&lra_rel, &tr, anchor, &[]).unwrap();
        assert_eq!(p0, l0);
        expected.push(p0);
        smt.push(core_to_smt_query(&coupled_rel, &tr, anchor, &[]));

        let p1 = try_eval_lra_philly_plan(&plan_tp, &tr_hit, anchor, &[]).unwrap();
        let l1 = try_eval_plan(&lra_tp, &tr_hit, anchor, &[]).unwrap();
        assert_eq!(p1, l1);
        expected.push(p1);
        smt.push(core_to_smt_query(&tp_and_rel, &tr_hit, anchor, &[]));
    }
    let z3 = run_z3_batch(&smt);
    for (idx, exp) in expected.iter().enumerate() {
        assert_eq!(z3[idx], Some(*exp), "mismatch at idx={idx}");
    }

    // 2. Compare sep_tp=false vs sep_tp=true on free Tp(1) under ExR when LraEventTimesInSnapshot holds.
    let free_tp_policy = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Tp(1)),
        Box::new(atom(CmpOp::Gt, v(0), v(1))),
    )));
    let plan_free_false = compile_lra_philly_rqc(false, &free_tp_policy).unwrap();
    let plan_free_true = compile_lra_philly_rqc(true, &free_tp_policy).unwrap();
    assert_eq!(
        try_eval_lra_philly_plan(&plan_free_false, &tr_hit, 1, &[rat(51)]),
        try_eval_lra_philly_plan(&plan_free_true, &tr_hit, 1, &[rat(51)])
    );
    assert_eq!(
        try_eval_lra_philly_plan(&plan_free_true, &tr_hit, 1, &[rat(51)]),
        Ok(true)
    );

    // 3. Union-only dataDomain counterexample: active_domain_values() has {50, 51, 52},
    // snapshot 0 only has {51}, snapshot 1 only has {50}, snapshot 2 has {52} (so anchor=2 has its own tp=52
    // inside its [0,0] local window, yet union-only fails per-snapshot check at snapshots 0 and 1).
    let mut u0 = Snapshot::new();
    u0.insert("R", vec![vec![rat(51)]]);
    let mut u1 = Snapshot::new();
    u1.insert("R", vec![vec![rat(50)]]);
    let mut u2 = Snapshot::new();
    u2.insert("R", vec![vec![rat(52)]]);
    let union_only =
        IndexedTrace::from_parts(vec![rat(0), rat(5), rat(10)], vec![u0, u1, u2], 50).unwrap();
    assert!(union_only.active_domain_values().contains(&rat(50)));
    assert!(union_only.active_domain_values().contains(&rat(51)));
    assert!(union_only.active_domain_values().contains(&rat(52)));
    for anchor in 0..3 {
        assert_eq!(
            try_eval_lra_philly_plan(&plan_tp, &union_only, anchor, &[]),
            Err(LraPhillyRqcError::TimesNotInDataDomain)
        );
    }
}

#[test]
fn cross_adom_two_sided_temporal_and_non_convex_nesting() {
    let mut s0 = Snapshot::new();
    s0.insert("A", vec![vec![rat(2)], vec![rat(9)]]);
    s0.insert("B", vec![vec![rat(4)]]);
    let mut s1 = Snapshot::new();
    s1.insert("A", vec![vec![rat(6)]]);
    s1.insert("B", vec![vec![rat(1)]]);
    let mut s2 = Snapshot::new();
    s2.insert("A", vec![vec![rat(8)]]);
    s2.insert("B", vec![vec![rat(5)]]);
    let tr = IndexedTrace::from_parts(vec![rat(0), rat(1), rat(2)], vec![s0, s1, s2], 0).unwrap();

    let iv = Interval::closed(rat(0), rat(2));
    // ∃_{adom} y. A(y) ∧ (∃ z1. Once_[0,2](∃ z2. z1 < z2 ∧ z2 < y ∧ Since_[0,2](¬(z1 = 0), B(z1))))
    let inner_since = CoreFormula::Since(
        iv.clone(),
        Box::new(CoreFormula::Neg(Box::new(atom(CmpOp::Eq, v(1), ci(0))))),
        Box::new(rel("B", vec![1])),
    );
    let ex2 = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(CoreFormula::Conj(
            Box::new(atom(CmpOp::Lt, v(1), v(0))),
            Box::new(atom(CmpOp::Lt, v(0), v(2))),
        )),
        Box::new(inner_since),
    )));
    let ex1 = CoreFormula::ExR(Box::new(CoreFormula::Once(iv.clone(), Box::new(ex2))));
    let policy = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(rel("A", vec![0])),
        Box::new(CoreFormula::Disj(
            Box::new(ex1),
            Box::new(CoreFormula::Eventually(
                iv.clone(),
                Box::new(CoreFormula::Next(
                    Interval::closed_point(rat(1)),
                    Box::new(atom(CmpOp::Gt, v(0), ci(10))),
                )),
            )),
        )),
    )));

    // 3-layer ExR around Prev/Until/Disj
    let three_layer = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(CoreFormula::ExR(
        Box::new(CoreFormula::Until(
            iv,
            Box::new(truth(true)),
            Box::new(CoreFormula::Conj(
                Box::new(CoreFormula::Prev(
                    Interval::closed_point(rat(1)),
                    Box::new(rel("B", vec![0])),
                )),
                Box::new(CoreFormula::Disj(
                    Box::new(atom(CmpOp::Eq, v(2).add(v(1)), ci(2).mul(v(0)))),
                    Box::new(CoreFormula::Neg(Box::new(atom(CmpOp::Ge, v(0), ci(3))))),
                )),
            )),
        )),
    )))));

    let p1 = compile_lra_philly_rqc(false, &policy).unwrap();
    let l1 = compile_lra(&policy).unwrap();
    let p2 = compile_lra_philly_rqc(false, &three_layer).unwrap();
    let l2 = compile_lra(&three_layer).unwrap();

    let mut smt = Vec::new();
    let mut vals = Vec::new();
    for anchor in 0..3 {
        let rp1 = try_eval_lra_philly_plan(&p1, &tr, anchor, &[]).unwrap();
        let rl1 = try_eval_plan(&l1, &tr, anchor, &[]).unwrap();
        assert_eq!(rp1, rl1);
        vals.push(rp1);
        smt.push(core_to_smt_query(&policy, &tr, anchor, &[]));

        let rp2 = try_eval_lra_philly_plan(&p2, &tr, anchor, &[]).unwrap();
        let rl2 = try_eval_plan(&l2, &tr, anchor, &[]).unwrap();
        assert_eq!(rp2, rl2);
        vals.push(rp2);
        smt.push(core_to_smt_query(&three_layer, &tr, anchor, &[]));
    }
    let z3 = run_z3_batch(&smt);
    for (idx, v_exp) in vals.iter().enumerate() {
        assert_eq!(z3[idx], Some(*v_exp), "cross_adom mismatch idx={idx}");
    }
}

#[test]
fn degenerate_empty_domain_tight_virtual_boundaries_and_rejections() {
    // 1. Empty snapshots across 2 timestamps + critical virtual-point witnesses + 0*z cancellation
    let tr_empty = IndexedTrace::from_parts(
        vec![rat(0), rat(1)],
        vec![Snapshot::new(), Snapshot::new()],
        0,
    )
    .unwrap();
    let neg_slope_gap = CoreFormula::ExR(Box::new(CoreFormula::Conj(
        Box::new(atom(
            CmpOp::Lt,
            c(ExactRat::from_i64(-3)).mul(v(0)),
            ci(5).mul(v(1)).sub(ci(1)),
        )),
        Box::new(atom(
            CmpOp::Lt,
            v(0),
            v(1).add(c(ExactRat::new(1, 3))),
        )),
    )));
    let cancel_zero = CoreFormula::ExR(Box::new(atom(
        CmpOp::Eq,
        v(1).sub(v(1)).mul(ci(7)).add(v(0)),
        ci(4),
    )));
    let empty_adom_neg = CoreFormula::Disj(
        Box::new(CoreFormula::ExAdom(Box::new(rel("R", vec![0])))),
        Box::new(CoreFormula::ExR(Box::new(CoreFormula::Neg(Box::new(rel(
            "R",
            vec![0],
        )))))),
    );

    let env = vec![ExactRat::new(2, 5)];
    let mut smt = Vec::new();
    let mut rust_vals = Vec::new();
    for (f, e) in [
        (&neg_slope_gap, env.as_slice()),
        (&cancel_zero, env.as_slice()),
        (&empty_adom_neg, &[][..]),
    ] {
        let pp = compile_lra_philly_rqc(false, f).unwrap();
        let lp = compile_lra(f).unwrap();
        for anchor in 0..2 {
            let pv = try_eval_lra_philly_plan(&pp, &tr_empty, anchor, e).unwrap();
            let lv = try_eval_plan(&lp, &tr_empty, anchor, e).unwrap();
            assert_eq!(pv, lv);
            rust_vals.push(pv);
            smt.push(core_to_smt_query(f, &tr_empty, anchor, e));
        }
    }
    let z3 = run_z3_batch(&smt);
    for (idx, val) in rust_vals.iter().enumerate() {
        assert_eq!(z3[idx], Some(*val));
    }

    // 2. Nonlinear target & cross-term rejections (including where compile_lra accepts under ExAdom)
    let param_cross = CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
        Box::new(rel("R", vec![0])),
        Box::new(CoreFormula::ExR(Box::new(atom(
            CmpOp::Gt,
            v(1).mul(v(0)),
            ci(1),
        )))),
    )));
    assert!(compile_lra(&param_cross).is_ok());
    assert!(!has_linear_ex_r_targets(&param_cross));
    assert_eq!(
        rqc_collapse_lra_philly(false, &param_cross),
        Err(LraPhillyRqcError::NonLinearExRTarget)
    );
    assert_eq!(
        compile_lra_philly_rqc(false, &param_cross),
        Err(LraPhillyRqcError::NonLinearExRTarget)
    );

    let quad = CoreFormula::ExR(Box::new(atom(CmpOp::Eq, v(0).mul(v(0)), ci(2))));
    let prod_two_exr = CoreFormula::ExR(Box::new(CoreFormula::ExR(Box::new(atom(
        CmpOp::Lt,
        v(1).add(ci(1)).mul(v(0)),
        ci(3),
    )))));
    for bad in [&quad, &prod_two_exr] {
        assert!(!has_linear_ex_r_targets(bad));
        assert_eq!(
            compile_lra_philly_rqc(false, bad),
            Err(LraPhillyRqcError::NonLinearExRTarget)
        );
    }

    // 3. Malformed rationals (Small den=0 and BigRational raw den=0), malformed interval, precedence
    let small_bad = ExactRat::Small { num: 1, den: 0 };
    let big_bad = ExactRat::Big(BigRat(BigRational::new_raw(
        BigInt::from(1),
        BigInt::from(0),
    )));
    for bad_rat in [small_bad, big_bad] {
        let bad_f = CoreFormula::ExR(Box::new(CoreFormula::Conj(
            Box::new(atom(CmpOp::Eq, v(1).mul(v(0)), ci(0))),
            Box::new(atom(CmpOp::Eq, c(bad_rat), ci(0))),
        )));
        assert!(!has_linear_ex_r_targets(&bad_f));
        assert_eq!(
            compile_lra_philly_rqc(false, &bad_f),
            Err(LraPhillyRqcError::Compile(CompileError::MalformedInterval))
        );
    }

    let neg_iv = Interval::closed(rat(3), rat(1));
    let bad_iv_f = CoreFormula::Once(neg_iv, Box::new(quad.clone()));
    assert_eq!(
        compile_lra_philly_rqc(false, &bad_iv_f),
        Err(LraPhillyRqcError::Compile(CompileError::MalformedInterval))
    );

    let tp_bound = CoreFormula::ExR(Box::new(CoreFormula::Tp(0)));
    assert!(!has_no_bound_real_lra_tp(&tp_bound));
    assert_eq!(
        compile_lra_philly_rqc(false, &tp_bound),
        Err(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain)
    );
    assert!(compile_lra_philly_rqc(true, &tp_bound).is_ok());

    let unguarded = CoreFormula::ExAdom(Box::new(atom(CmpOp::Eq, v(0), ci(0))));
    assert_eq!(
        compile_lra_philly_rqc(false, &unguarded),
        Err(LraPhillyRqcError::Compile(CompileError::UnguardedAdom))
    );
}

#[test]
fn two_mib_stack_deep_nesting_and_multi_template_stress() {
    let handle = std::thread::Builder::new()
        .stack_size(2 * 1024 * 1024)
        .spawn(|| {
            // 1. Deep Neg/Conj/Prev chain + deep Poly under ExR
            let mut s = Snapshot::new();
            s.insert("R", vec![vec![rat(1)]]);
            let tr = IndexedTrace::from_parts(vec![rat(0), rat(1)], vec![s.clone(), s], 0).unwrap();

            let mut p = v(0);
            for _ in 0..8192 {
                p = p.add(ci(0));
            }
            let mut f = atom(CmpOp::Eq, p, ci(5));
            for _ in 0..8192 {
                f = CoreFormula::Neg(Box::new(CoreFormula::Conj(
                    Box::new(truth(true)),
                    Box::new(f),
                )));
            }
            let deep = CoreFormula::ExR(Box::new(f));
            assert!(has_linear_ex_r_targets(&deep));
            assert!(has_no_bound_real_lra_tp(&deep));
            let collapsed = rqc_collapse_lra_philly(false, &deep).unwrap();
            assert!(is_no_ex_r(&collapsed));
            let plan = compile_lra_philly_rqc(false, &deep).unwrap();
            assert_eq!(try_eval_lra_philly_plan(&plan, &tr, 0, &[]), Ok(true));

            // 2. Multi-template stress inside ExAdom + Once + Until + two nested ExRs (12 templates)
            let iv = Interval::closed(rat(0), rat(2));
            let mut conjuncts = rel("R", vec![0]);
            for k in 1..=10 {
                let target_cmp = atom(
                    if k % 2 == 0 { CmpOp::Gt } else { CmpOp::Lt },
                    ci(k).mul(v(0)),
                    v(1).add(ci(k - 5)),
                );
                conjuncts = CoreFormula::Conj(
                    Box::new(conjuncts),
                    Box::new(CoreFormula::ExAdom(Box::new(CoreFormula::Conj(
                        Box::new(rel("R", vec![0])),
                        Box::new(target_cmp),
                    )))),
                );
            }
            let multi_tmpl = CoreFormula::ExR(Box::new(CoreFormula::Once(
                iv.clone(),
                Box::new(CoreFormula::Until(iv, Box::new(truth(true)), Box::new(conjuncts))),
            )));
            let m_plan = compile_lra_philly_rqc(false, &multi_tmpl).unwrap();
            let l_plan = compile_lra(&multi_tmpl).unwrap();
            let got_p = try_eval_lra_philly_plan(&m_plan, &tr, 1, &[rat(3)]).unwrap();
            let got_l = try_eval_plan(&l_plan, &tr, 1, &[rat(3)]).unwrap();
            assert_eq!(got_p, got_l);

            let smt = core_to_smt_query(&multi_tmpl, &tr, 1, &[rat(3)]);
            let z3 = run_z3_batch(&[smt]);
            assert_eq!(z3, vec![Some(got_p)]);
        })
        .expect("spawn 2 MiB thread");
    handle.join().expect("2 MiB thread panicked");
}

fn assert_philly_differential(
    formula: &CoreFormula,
    trace: &IndexedTrace,
    sep_tp: bool,
    cases: &[(&[ExactRat], &[bool])],
) -> crv_core::lra_rqc_philly::LraPhillyCollapsedPlan {
    assert!(!is_no_ex_r(formula));
    let collapsed = rqc_collapse_lra_philly(sep_tp, formula).expect("collapse source formula");
    assert!(is_no_ex_r(&collapsed));
    let philly = compile_lra_philly_rqc(sep_tp, formula).expect("compile Philly plan");
    assert!(philly.is_wf());
    let lra = compile_lra(formula).expect("compile window LRA plan");

    let mut queries = Vec::new();
    let mut expected = Vec::new();
    for &(env, anchors) in cases {
        assert_eq!(anchors.len(), trace.ts().len());
        for (anchor, &answer) in anchors.iter().enumerate() {
            assert_eq!(
                try_eval_lra_philly_plan(&philly, trace, anchor, env),
                Ok(answer),
                "Philly at anchor {anchor}, env {env:?}",
            );
            assert_eq!(
                try_eval_plan(&lra, trace, anchor, env),
                Ok(answer),
                "window LRA at anchor {anchor}, env {env:?}",
            );
            queries.push(core_to_smt_query(formula, trace, anchor, env));
            queries.push(core_to_smt_query(&collapsed, trace, anchor, env));
            expected.push((anchor, env, answer));
        }
    }

    let z3 = run_z3_batch(&queries);
    assert_eq!(z3.len(), queries.len());
    for ((anchor, env, answer), results) in expected.into_iter().zip(z3.chunks_exact(2)) {
        assert_eq!(
            results,
            [Some(answer), Some(answer)],
            "Z3 source and collapse at anchor {anchor}, env {env:?}",
        );
    }
    philly
}

#[test]
fn negative_fractional_slopes_require_after_witnesses_in_nested_windows() {
    use CoreFormula::{Conj, Disj, Eventually, ExR, Neg, Once};

    let snapshots = [
        (false, false),
        (true, false),
        (true, true),
        (false, false),
        (true, false),
        (false, false),
    ]
    .into_iter()
    .map(|(wide, blocked)| {
        let mut snapshot = Snapshot::new();
        if wide {
            snapshot.insert("Wide", vec![vec![]]);
        }
        if blocked {
            snapshot.insert("Blocked", vec![vec![]]);
        }
        snapshot
    })
    .collect();
    let trace = IndexedTrace::from_parts((0..6).map(rat).collect(), snapshots, 10).unwrap();

    // The existential can only succeed on the open cell (1, 3/2), when Wide holds.
    let open_cell = ExR(Box::new(Conj(
        Box::new(atom(
            CmpOp::Lt,
            c(ExactRat::new(-1, 2)).mul(v(0)),
            c(ExactRat::new(-1, 2)),
        )),
        Box::new(Disj(
            Box::new(atom(CmpOp::Lt, v(0), ci(1))),
            Box::new(Conj(
                Box::new(rel("Wide", vec![])),
                Box::new(atom(CmpOp::Lt, v(0), c(ExactRat::new(3, 2)))),
            )),
        )),
    )));
    // The universal forbids a counterexample in (0, 1) when Blocked holds.
    let all_real = Neg(Box::new(ExR(Box::new(Conj(
        Box::new(rel("Blocked", vec![])),
        Box::new(Conj(
            Box::new(atom(
                CmpOp::Gt,
                c(ExactRat::new(-3, 2)).mul(v(0)),
                c(ExactRat::new(-3, 2)),
            )),
            Box::new(atom(CmpOp::Lt, c(ExactRat::new(-3, 2)).mul(v(0)), ci(0))),
        )),
    )))));
    let formula = Once(
        Interval::closed_point(rat(1)),
        Box::new(Eventually(
            Interval::closed(rat(1), rat(2)),
            Box::new(Conj(Box::new(open_cell), Box::new(all_real))),
        )),
    );

    assert_philly_differential(
        &formula,
        &trace,
        false,
        &[(&[], &[false, true, false, true, true, false])],
    );
}

#[test]
fn nested_real_quantifiers_respect_parametric_tuple_boundaries() {
    use CoreFormula::{Conj, Eventually, ExR, Neg};

    let mut first = Snapshot::new();
    first.insert(
        "Key",
        vec![
            vec![rat(5), rat(4), rat(2)],
            vec![rat(4), rat(4), rat(2)],
            vec![rat(2), rat(4), rat(-1)],
        ],
    );
    first.insert(
        "Edge",
        vec![
            vec![rat(3), rat(2), rat(5)],
            vec![rat(2), rat(2), rat(4)],
            vec![rat(3), rat(-1), rat(2)],
        ],
    );
    let mut second = Snapshot::new();
    second.insert(
        "Key",
        vec![
            vec![rat(5), rat(4), rat(2)],
            vec![rat(4), rat(2), rat(2)],
            vec![rat(3), rat(4), rat(0)],
        ],
    );
    second.insert(
        "Edge",
        vec![vec![rat(3), rat(2), rat(4)], vec![rat(2), rat(2), rat(5)]],
    );
    let mut third = Snapshot::new();
    third.insert(
        "Key",
        vec![vec![rat(5), rat(3), rat(2)], vec![rat(3), rat(3), rat(0)]],
    );
    third.insert("Edge", vec![vec![rat(3), rat(0), rat(3)]]);
    let trace =
        IndexedTrace::from_parts(vec![rat(0), rat(2), rat(3)], vec![first, second, third], 19)
            .unwrap();

    // The inner witness must satisfy Edge(y,b,a) within [0,1] and
    // y=a-b, y<x, y<=a, and y>=b. The outer witness forbids that match.
    // Inside the inner binder, the indices are y, x, a, b.
    let counterexample = ExR(Box::new(Conj(
        Box::new(Eventually(
            Interval::closed(rat(0), rat(1)),
            Box::new(rel("Edge", vec![0, 3, 2])),
        )),
        Box::new(Conj(
            Box::new(atom(CmpOp::Eq, v(0), v(2).sub(v(3)))),
            Box::new(Conj(
                Box::new(atom(CmpOp::Lt, v(0), v(1))),
                Box::new(Conj(
                    Box::new(atom(CmpOp::Le, v(0), v(2))),
                    Box::new(atom(CmpOp::Ge, v(0), v(3))),
                )),
            )),
        )),
    )));
    let formula = ExR(Box::new(Conj(
        Box::new(rel("Key", vec![1, 0, 2])),
        Box::new(Conj(
            Box::new(atom(CmpOp::Gt, v(0), v(2))),
            Box::new(Neg(Box::new(counterexample))),
        )),
    )));

    assert_philly_differential(
        &formula,
        &trace,
        false,
        &[
            // At anchor 1, each candidate Edge tuple misses either a or y.
            (&[rat(5), rat(2)], &[false, true, true]),
            // At anchor 0 the counterexample hits y=b exactly. At anchor 1, x=b.
            (&[rat(4), rat(2)], &[false, false, false]),
            // At anchor 0 the matching Edge fails y≤a.
            (&[rat(2), rat(-1)], &[true, false, false]),
            // At anchor 1, y=a and Edge is visible only in the next snapshot.
            (&[rat(3), rat(0)], &[false, false, true]),
        ],
    );
}

#[test]
fn timepoint_separation_checks_each_snapshot_before_sliding_the_window() {
    use CoreFormula::{Conj, Eventually, ExR, Once, Tp};

    let times: Vec<_> = (0..6).map(rat).collect();
    let base_idx = 40;
    let timepoint = |i| ExactRat::from_i128((base_idx + i) as i128);
    let snapshots: Vec<_> = (0..times.len())
        .map(|i| {
            let mut snapshot = Snapshot::new();
            snapshot.insert("OwnTimepoint", vec![vec![timepoint(i)]]);
            snapshot.insert(
                "OtherTimepoint",
                vec![vec![timepoint((i + 1) % times.len())]],
            );
            match i {
                2 => snapshot.insert("End", vec![vec![timepoint(0)]]),
                4 => snapshot.insert("End", vec![vec![timepoint(3)]]),
                _ => {}
            }
            snapshot
        })
        .collect();
    let trace = IndexedTrace::from_parts(times.clone(), snapshots.clone(), base_idx).unwrap();
    let previous = Interval::closed_point(rat(1));
    let future = Interval::closed(rat(0), rat(1));
    let bound = ExR(Box::new(Conj(
        Box::new(Once(previous.clone(), Box::new(Tp(0)))),
        Box::new(Eventually(future.clone(), Box::new(rel("End", vec![0])))),
    )));
    let philly = assert_philly_differential(
        &bound,
        &trace,
        true,
        &[(&[], &[false, true, false, false, true, false])],
    );
    assert!(philly.sep_tp());
    assert!(philly.requires_times_in_data_domain());
    assert_eq!(philly.past(), &rat(1));
    assert_eq!(philly.future(), &rat(1));

    let without_timepoint = |missing: usize| {
        let mut deficient = snapshots.clone();
        deficient[missing].insert("OwnTimepoint", vec![]);
        IndexedTrace::from_parts(times.clone(), deficient, base_idx).unwrap()
    };
    for missing in 0..times.len() {
        let deficient = without_timepoint(missing);
        assert!(
            deficient
                .active_domain_values()
                .contains(&timepoint(missing))
        );
        let far_anchor = if missing < times.len() / 2 {
            times.len() - 1
        } else {
            0
        };
        let (window, _) = deficient.slice_trace(far_anchor, philly.past(), philly.future());
        assert!(
            !(window.base_idx()..window.base_idx() + window.ts().len())
                .contains(&(base_idx + missing))
        );
        for anchor in 0..times.len() {
            assert_eq!(
                try_eval_lra_philly_plan(&philly, &deficient, anchor, &[]),
                Err(LraPhillyRqcError::TimesNotInDataDomain),
                "missing timepoint at snapshot {missing}, evaluation anchor {anchor}",
            );
        }
    }

    // Tp(0) is free in the left branch, while the right branch introduces a real binder.
    let free = Conj(
        Box::new(Once(previous, Box::new(Tp(0)))),
        Box::new(ExR(Box::new(Conj(
            Box::new(atom(CmpOp::Eq, v(0), v(1))),
            Box::new(Eventually(future, Box::new(rel("End", vec![0])))),
        )))),
    );
    assert!(has_no_bound_real_lra_tp(&free));
    assert_philly_differential(
        &free,
        &without_timepoint(0),
        false,
        &[
            (&[timepoint(0)], &[false, true, false, false, false, false]),
            (&[timepoint(3)], &[false, false, false, false, true, false]),
        ],
    );
    assert!(!has_no_bound_real_lra_tp(&bound));
    assert_eq!(
        rqc_collapse_lra_philly(false, &bound),
        Err(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain),
    );
    assert_eq!(
        compile_lra_philly_rqc(false, &bound),
        Err(LraPhillyRqcError::BoundRealTpRequiresTimesInDomain),
    );
}

#[test]
fn zero_width_since_until_preserve_ties_and_check_error_contracts() {
    use CoreFormula::{Conj, ExAdom, ExR, Since, Until};
    use LraPhillyRqcError::{
        BinderIndexOverflow, MalformedEnv, MalformedTrace, NonLinearExRTarget,
    };

    let snapshots = [
        (&[7, 8][..], &[7][..], &[][..]),
        (&[8][..], &[7][..], &[][..]),
        (&[][..], &[7][..], &[7, 8][..]),
        (&[][..], &[][..], &[8][..]),
        (&[7][..], &[7][..], &[][..]),
        (&[][..], &[8][..], &[][..]),
        (&[][..], &[7][..], &[7][..]),
        (&[8][..], &[][..], &[8][..]),
    ]
    .into_iter()
    .map(|(start, hold, finish)| {
        let mut snapshot = Snapshot::new();
        for (name, values) in [("Start", start), ("Hold", hold), ("Finish", finish)] {
            snapshot.insert(name, values.iter().map(|&value| vec![rat(value)]).collect());
        }
        snapshot
    })
    .collect();
    let trace = IndexedTrace::from_parts(
        [0, 0, 0, 0, 1, 1, 1, 2].into_iter().map(rat).collect(),
        snapshots,
        62,
    )
    .unwrap();
    let point = Interval::closed_point(rat(0));
    let formula = ExR(Box::new(Conj(
        Box::new(atom(CmpOp::Ge, v(0), v(1))),
        Box::new(Conj(
            Box::new(Since(
                point.clone(),
                Box::new(rel("Hold", vec![0])),
                Box::new(rel("Start", vec![0])),
            )),
            Box::new(Until(
                point,
                Box::new(rel("Hold", vec![0])),
                Box::new(rel("Finish", vec![0])),
            )),
        )),
    )));
    let env = [rat(7)];
    let philly = assert_philly_differential(
        &formula,
        &trace,
        false,
        &[(&env, &[true, true, true, false, false, false, false, true])],
    );
    assert_eq!(philly.past(), &rat(0));
    assert_eq!(philly.future(), &rat(0));
    assert_eq!(philly.min_env_len(), 1);
    assert_eq!(
        try_eval_lra_philly_plan(&philly, &trace, 0, &[]),
        Err(MalformedEnv)
    );
    let bad_extra = [rat(7), ExactRat::Small { num: 1, den: 0 }];
    assert_eq!(
        try_eval_lra_philly_plan(&philly, &trace, 0, &bad_extra),
        Err(MalformedEnv)
    );
    assert_eq!(
        try_eval_lra_philly_plan(&philly, &trace, trace.ts().len(), &env),
        Err(MalformedTrace),
    );
    assert_eq!(
        try_eval_lra_philly_plan(&philly, &trace, trace.ts().len(), &bad_extra),
        Err(MalformedTrace),
    );

    let cross_term = ExR(Box::new(ExAdom(Box::new(Conj(
        Box::new(rel("Scale", vec![0, 2])),
        Box::new(atom(CmpOp::Eq, v(0).mul(v(1)), ci(1))),
    )))));
    let nonlinear_coefficient = ExR(Box::new(atom(CmpOp::Le, v(1).mul(v(2)).mul(v(0)), ci(1))));
    for formula in [&cross_term, &nonlinear_coefficient] {
        assert!(!has_linear_ex_r_targets(formula));
        assert_eq!(
            rqc_collapse_lra_philly(false, formula),
            Err(NonLinearExRTarget)
        );
        assert_eq!(
            compile_lra_philly_rqc(false, formula),
            Err(NonLinearExRTarget)
        );
    }

    // One guard can lift MAX-1. Two occurrences of the bound slot need two guards.
    let single = ExR(Box::new(rel("Wide", vec![0, usize::MAX - 1])));
    let repeated = ExR(Box::new(rel("Wide", vec![0, usize::MAX - 1, 0])));
    assert!(rqc_collapse_lra_philly(false, &single).is_ok());
    assert_eq!(
        rqc_collapse_lra_philly(false, &repeated),
        Err(BinderIndexOverflow)
    );
    assert_eq!(
        compile_lra_philly_rqc(false, &repeated),
        Err(BinderIndexOverflow)
    );

    let env_overflow = rel("Wide", vec![usize::MAX]);
    assert_eq!(
        rqc_collapse_lra_philly(false, &env_overflow),
        Ok(env_overflow.clone())
    );
    assert_eq!(
        compile_lra_philly_rqc(false, &env_overflow),
        Err(BinderIndexOverflow)
    );
}
