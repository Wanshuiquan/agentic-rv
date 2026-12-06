use std::collections::BTreeMap;
use std::io::Write;
use std::process::{Command, Stdio};

use crv_core::{CmpOp, CoreFormula, ExactRat, IndexedTrace, Interval, Poly, RightBound};
use crv_cuda::{HellyEventInput, HellyWindowQuery};
use crv_core::rqc::{LowerBound, UpperBound};
use crv_parallel::PartitionTuple;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Z3Status {
    Sat,
    Unsat,
    Unknown,
    Timeout,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct Z3Summary {
    pub total_queries: usize,
    pub matched: usize,
    pub false_positives: usize,
    pub false_negatives: usize,
    pub z3_unknown: usize,
    pub z3_timeout: usize,
}

impl Z3Summary {
    pub fn record(&mut self, got: bool, z3_res: Z3Status) {
        self.total_queries += 1;
        match z3_res {
            Z3Status::Sat => {
                if got {
                    self.matched += 1;
                } else {
                    self.false_negatives += 1;
                }
            }
            Z3Status::Unsat => {
                if !got {
                    self.matched += 1;
                } else {
                    self.false_positives += 1;
                }
            }
            Z3Status::Unknown => self.z3_unknown += 1,
            Z3Status::Timeout => self.z3_timeout += 1,
        }
    }

    pub fn merge(&mut self, other: &Z3Summary) {
        self.total_queries += other.total_queries;
        self.matched += other.matched;
        self.false_positives += other.false_positives;
        self.false_negatives += other.false_negatives;
        self.z3_unknown += other.z3_unknown;
        self.z3_timeout += other.z3_timeout;
    }

    pub fn is_clean(&self) -> bool {
        self.false_positives == 0 && self.false_negatives == 0 && self.z3_unknown == 0 && self.z3_timeout == 0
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

fn poly_to_smt(p: &Poly, env_smt: &[String]) -> String {
    match p {
        Poly::Const(q) => q.to_smtlib_real(),
        Poly::Var(v) => env_smt.get(*v).cloned().unwrap_or_else(|| "0.0".to_string()),
        Poly::Add(a, b) => format!("(+ {} {})", poly_to_smt(a, env_smt), poly_to_smt(b, env_smt)),
        Poly::Sub(a, b) => format!("(- {} {})", poly_to_smt(a, env_smt), poly_to_smt(b, env_smt)),
        Poly::Mul(a, b) => format!("(* {} {})", poly_to_smt(a, env_smt), poly_to_smt(b, env_smt)),
    }
}

fn and_smt(items: Vec<String>) -> String {
    match items.len() {
        0 => "true".to_string(),
        1 => items.into_iter().next().unwrap(),
        _ => format!("(and {})", items.join(" ")),
    }
}

fn or_smt(items: Vec<String>) -> String {
    match items.len() {
        0 => "false".to_string(),
        1 => items.into_iter().next().unwrap(),
        _ => format!("(or {})", items.join(" ")),
    }
}

/// Independent source-level translation of `(CoreFormula, unsliced IndexedTrace, i, env)`
/// into SMT-LIB2 `(set-logic LRA)`. Preserves exact `exists` scoping under negation and nesting.
fn translate_formula_smt(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env_smt: &[String],
    depth: &mut usize,
) -> String {
    match f {
        CoreFormula::Atom(a) => cmp_op_smt(
            a.op,
            &poly_to_smt(&a.lhs, env_smt),
            &poly_to_smt(&a.rhs, env_smt),
        ),
        CoreFormula::Rel { rel, args } => {
            let tuples = trace.snapshots[i].tuples_for(rel);
            let mut branches = Vec::new();
            for t in tuples {
                if t.len() == args.len() {
                    let eqs: Vec<String> = args
                        .iter()
                        .zip(t.iter())
                        .map(|(&v, val)| {
                            let var_s = env_smt.get(v).cloned().unwrap_or_else(|| "0.0".to_string());
                            format!("(= {var_s} {})", val.to_smtlib_real())
                        })
                        .collect();
                    branches.push(and_smt(eqs));
                }
            }
            or_smt(branches)
        }
        CoreFormula::Tp(v) => {
            let var_s = env_smt.get(*v).cloned().unwrap_or_else(|| "0.0".to_string());
            let global_i = trace.base_idx + i;
            format!("(= {var_s} {global_i}.0)")
        }
        CoreFormula::Neg(p) => {
            format!("(not {})", translate_formula_smt(p, trace, i, env_smt, depth))
        }
        CoreFormula::Conj(p, q) => format!(
            "(and {} {})",
            translate_formula_smt(p, trace, i, env_smt, depth),
            translate_formula_smt(q, trace, i, env_smt, depth)
        ),
        CoreFormula::Disj(p, q) => format!(
            "(or {} {})",
            translate_formula_smt(p, trace, i, env_smt, depth),
            translate_formula_smt(q, trace, i, env_smt, depth)
        ),
        CoreFormula::Prev(iv, p) => {
            if i > 0 && iv.contains(&trace.ts[i].sub(&trace.ts[i - 1])) {
                translate_formula_smt(p, trace, i - 1, env_smt, depth)
            } else {
                "false".to_string()
            }
        }
        CoreFormula::Next(iv, p) => {
            if i + 1 < trace.ts.len() && iv.contains(&trace.ts[i + 1].sub(&trace.ts[i])) {
                translate_formula_smt(p, trace, i + 1, env_smt, depth)
            } else {
                "false".to_string()
            }
        }
        CoreFormula::Once(iv, p) => {
            let mut branches = Vec::new();
            for j in 0..=i {
                if iv.contains(&trace.ts[i].sub(&trace.ts[j])) {
                    branches.push(translate_formula_smt(p, trace, j, env_smt, depth));
                }
            }
            or_smt(branches)
        }
        CoreFormula::Eventually(iv, p) => {
            let mut branches = Vec::new();
            for j in i..trace.ts.len() {
                if iv.contains(&trace.ts[j].sub(&trace.ts[i])) {
                    branches.push(translate_formula_smt(p, trace, j, env_smt, depth));
                }
            }
            or_smt(branches)
        }
        CoreFormula::Since(iv, p, q) => {
            let mut branches = Vec::new();
            for j in 0..=i {
                if iv.contains(&trace.ts[i].sub(&trace.ts[j])) {
                    let mut conj = vec![translate_formula_smt(q, trace, j, env_smt, depth)];
                    for k in (j + 1)..=i {
                        conj.push(translate_formula_smt(p, trace, k, env_smt, depth));
                    }
                    branches.push(and_smt(conj));
                }
            }
            or_smt(branches)
        }
        CoreFormula::Until(iv, p, q) => {
            let mut branches = Vec::new();
            for j in i..trace.ts.len() {
                if iv.contains(&trace.ts[j].sub(&trace.ts[i])) {
                    let mut conj = vec![translate_formula_smt(q, trace, j, env_smt, depth)];
                    for k in i..j {
                        conj.push(translate_formula_smt(p, trace, k, env_smt, depth));
                    }
                    branches.push(and_smt(conj));
                }
            }
            or_smt(branches)
        }
        CoreFormula::ExAdom(p) => {
            let vals = trace.active_domain_values();
            let mut branches = Vec::with_capacity(vals.len());
            for v in vals {
                let mut ext = Vec::with_capacity(env_smt.len() + 1);
                ext.push(v.to_smtlib_real());
                ext.extend_from_slice(env_smt);
                branches.push(translate_formula_smt(p, trace, i, &ext, depth));
            }
            or_smt(branches)
        }
        CoreFormula::ExR(p) => {
            let var = format!("z_{}", *depth);
            *depth += 1;
            let mut ext = Vec::with_capacity(env_smt.len() + 1);
            ext.push(var.clone());
            ext.extend_from_slice(env_smt);
            let inner = translate_formula_smt(p, trace, i, &ext, depth);
            format!("(exists (({var} Real)) {inner})")
        }
    }
}

#[derive(Debug, Clone)]
pub struct SmtQuery {
    pub skolem_vars: Vec<String>,
    pub assertion: String,
}

/// Skolemizes ONLY strictly consecutive positive outermost `ExR` quantifiers via `declare-const`;
/// any quantifier under `Neg`, `Disj`, `Conj`, or temporal operators stays scoped with `(exists ...)`.
pub fn core_formula_to_smt_query(
    f: &CoreFormula,
    trace: &IndexedTrace,
    i: usize,
    env: &[ExactRat],
) -> SmtQuery {
    let mut env_smt: Vec<String> = env.iter().map(ExactRat::to_smtlib_real).collect();
    let mut skolem_vars = Vec::new();
    let mut cur = f;
    let mut depth = 0usize;
    while let CoreFormula::ExR(inner) = cur {
        let var = format!("sk_{}", depth);
        depth += 1;
        let mut ext = Vec::with_capacity(env_smt.len() + 1);
        ext.push(var.clone());
        ext.extend(env_smt);
        env_smt = ext;
        skolem_vars.push(var);
        cur = inner;
    }
    let assertion = translate_formula_smt(cur, trace, i, &env_smt, &mut depth);
    SmtQuery {
        skolem_vars,
        assertion,
    }
}

pub fn run_z3_queries(queries: &[SmtQuery], timeout_ms: u32) -> Result<Vec<Z3Status>, String> {
    if queries.is_empty() {
        return Ok(Vec::new());
    }
    let mut script = format!("(set-logic LRA)\n(set-option :timeout {timeout_ms})\n");
    for q in queries {
        script.push_str("(push 1)\n");
        for v in &q.skolem_vars {
            script.push_str(&format!("(declare-const {v} Real)\n"));
        }
        script.push_str("(assert ");
        script.push_str(&q.assertion);
        script.push_str(")\n(check-sat)\n(pop 1)\n");
    }

    let mut child = Command::new("/usr/bin/z3")
        .arg("-in")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn /usr/bin/z3: {e}"))?;
    {
        let stdin = child.stdin.as_mut().ok_or("failed to open z3 stdin")?;
        stdin
            .write_all(script.as_bytes())
            .map_err(|e| format!("write to z3: {e}"))?;
    }
    let output = child
        .wait_with_output()
        .map_err(|e| format!("wait on z3: {e}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let statuses: Vec<Z3Status> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| match l {
            "sat" => Z3Status::Sat,
            "unsat" => Z3Status::Unsat,
            "unknown" => Z3Status::Unknown,
            other if other.contains("timeout") => Z3Status::Timeout,
            other if other.starts_with("(error") => Z3Status::Unknown,
            _ => Z3Status::Unknown,
        })
        .collect();
    if !output.status.success() || statuses.len() != queries.len() {
        return Err(format!(
            "z3 mismatch/error (exit={}, expected {}, got {}): stderr=`{}`",
            output.status,
            queries.len(),
            statuses.len(),
            stderr.trim()
        ));
    }
    Ok(statuses)
}

pub fn helly_query_to_smt(events: &[HellyEventInput], q: HellyWindowQuery) -> SmtQuery {
    let mut conj = Vec::new();
    if !q.query_guard_ok {
        conj.push("false".to_string());
    }
    for ev in &events[q.lo_idx..q.stop_idx] {
        if !ev.guard_ok {
            conj.push("false".to_string());
        }
        for lb in &ev.lowers {
            if let LowerBound::Finite { val, strict } = lb {
                let op = if *strict { ">" } else { ">=" };
                conj.push(format!("({op} z {})", val.to_smtlib_real()));
            }
        }
        for ub in &ev.uppers {
            if let UpperBound::Finite { val, strict } = ub {
                let op = if *strict { "<" } else { "<=" };
                conj.push(format!("({op} z {})", val.to_smtlib_real()));
            }
        }
        for ex in &ev.excluded {
            conj.push(format!("(not (= z {}))", ex.to_smtlib_real()));
        }
    }
    SmtQuery {
        skolem_vars: vec!["z".to_string()],
        assertion: and_smt(conj),
    }
}

fn interval_contains_rat(iv: &Interval, d: &ExactRat) -> bool {
    let lo_ok = if iv.left_open {
        iv.left.lt_rat(d)
    } else {
        iv.left.le_rat(d)
    };
    let hi_ok = match &iv.right {
        RightBound::Infinite => true,
        RightBound::Finite(u) => {
            if iv.right_open {
                d.lt_rat(u)
            } else {
                d.le_rat(u)
            }
        }
    };
    lo_ok && hi_ok
}

pub fn direct_since_ref(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    let n = ts.len();
    let mut out = vec![false; n];
    for i in 0..n {
        for j in 0..=i {
            let dt = ts[i].sub(&ts[j]);
            if eta[j] && interval_contains_rat(iv, &dt) && ((j + 1)..=i).all(|k| theta[k]) {
                out[i] = true;
                break;
            }
        }
    }
    out
}

pub fn direct_until_ref(ts: &[ExactRat], theta: &[bool], eta: &[bool], iv: &Interval) -> Vec<bool> {
    let n = ts.len();
    let mut out = vec![false; n];
    for i in 0..n {
        for j in i..n {
            let dt = ts[j].sub(&ts[i]);
            if eta[j] && interval_contains_rat(iv, &dt) && (i..j).all(|k| theta[k]) {
                out[i] = true;
                break;
            }
        }
    }
    out
}

pub fn direct_partitioned_ref(
    keys: &[PartitionTuple],
    ts: &[ExactRat],
    theta: &[bool],
    eta: &[bool],
    iv: &Interval,
    is_until: bool,
) -> Vec<bool> {
    let n = ts.len();
    let mut groups: BTreeMap<&PartitionTuple, Vec<usize>> = BTreeMap::new();
    for (i, k) in keys.iter().enumerate() {
        groups.entry(k).or_default().push(i);
    }
    let mut out = vec![false; n];
    for indices in groups.into_values() {
        let sub_ts: Vec<ExactRat> = indices.iter().map(|&i| ts[i].clone()).collect();
        let sub_theta: Vec<bool> = indices.iter().map(|&i| theta[i]).collect();
        let sub_eta: Vec<bool> = indices.iter().map(|&i| eta[i]).collect();
        let sub_v = if is_until {
            direct_until_ref(&sub_ts, &sub_theta, &sub_eta, iv)
        } else {
            direct_since_ref(&sub_ts, &sub_theta, &sub_eta, iv)
        };
        for (idx, val) in indices.into_iter().zip(sub_v) {
            out[idx] = val;
        }
    }
    out
}
