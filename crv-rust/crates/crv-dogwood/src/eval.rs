//! Dual-mode Dogwood evaluator (`eval_bool` vs `eval_rows`) mirroring
//! `crv-lean/CrvBlock1/DogwoodBridge.lean` and upstream `eval.rs`.

use crv_core::{ExactRat, Interval, RightBound};

use crate::value::{
    DogwoodValue, Env, Row, arith_saturate_i64, clamp_i128_to_i64, distinct_rows, drop_var,
    join_rows, lookup, overlay, project_dedup, shed, sum_clamp_i64,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arith {
    Add,
    Sub,
    Mul,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Agg {
    Sum(String),
    Count,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimeUnit {
    Seconds,
    Minutes,
    Hours,
    Days,
}

impl TimeUnit {
    pub fn factor(self) -> i64 {
        match self {
            TimeUnit::Seconds => 1,
            TimeUnit::Minutes => 60,
            TimeUnit::Hours => 3600,
            TimeUnit::Days => 86_400,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Window {
    pub amount: i64,
    pub unit: TimeUnit,
}

impl Window {
    pub fn checked_seconds(self) -> Option<i64> {
        self.amount.checked_mul(self.unit.factor())
    }

    pub fn saturating_seconds(self) -> i64 {
        self.amount.saturating_mul(self.unit.factor())
    }

    pub fn to_crv_interval(self) -> Option<Interval> {
        let secs = self.checked_seconds()?;
        if secs < 0 {
            return None;
        }
        Some(Interval {
            left: ExactRat::zero(),
            right: RightBound::Finite(ExactRat::from_i64(secs)),
            left_open: false,
            right_open: false,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Identity {
    pub namespace: Vec<String>,
    pub action: String,
    pub kind: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Predicate {
    pub identity: Identity,
    pub args: Vec<(String, Term)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Var(String),
    Lit(DogwoodValue),
    Wildcard,
    Array(Vec<Term>),
    ContextField(Vec<String>),
    ScopeField(Vec<String>),
    Arith {
        op: Arith,
        left: Box<Term>,
        right: Box<Term>,
    },
    Agg {
        kind: Agg,
        for_vars: Vec<String>,
        body: Box<DogwoodFormula>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DogwoodFormula {
    Predicate(Predicate),
    Tp(String),
    And(Box<DogwoodFormula>, Box<DogwoodFormula>),
    Or(Box<DogwoodFormula>, Box<DogwoodFormula>),
    Not(Box<DogwoodFormula>),
    Formerly(Window, Box<DogwoodFormula>),
    Previous(Window, Box<DogwoodFormula>),
    Since(Window, Box<DogwoodFormula>, Box<DogwoodFormula>),
    Exists(String, Box<DogwoodFormula>),
    Comparison { op: Cmp, left: Term, right: Term },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DogwoodEvent {
    pub ts: i64,
    pub identity: Identity,
    pub fields: Row,
    pub context_values: Vec<(Vec<String>, DogwoodValue)>,
    pub scope_values: Vec<(Vec<String>, DogwoodValue)>,
}

impl DogwoodEvent {
    pub fn new(ts: i64, identity: Identity, fields: Row) -> Self {
        Self {
            ts,
            identity,
            fields,
            context_values: Vec::new(),
            scope_values: Vec::new(),
        }
    }

    pub fn lookup_context(&self, path: &[String]) -> Option<DogwoodValue> {
        self.context_values
            .iter()
            .find(|(p, _)| p == path)
            .map(|(_, v)| v.clone())
    }

    pub fn lookup_scope(&self, path: &[String]) -> Option<DogwoodValue> {
        self.scope_values
            .iter()
            .find(|(p, _)| p == path)
            .map(|(_, v)| v.clone())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NumericAudit {
    pub interval_mul: bool,
    pub timestamp_sub: bool,
    pub i64_arithmetic: bool,
}

impl Default for NumericAudit {
    fn default() -> Self {
        Self {
            interval_mul: true,
            timestamp_sub: true,
            i64_arithmetic: true,
        }
    }
}

impl NumericAudit {
    pub fn is_non_overflowing(&self) -> bool {
        self.interval_mul && self.timestamp_sub && self.i64_arithmetic
    }
}

pub fn bare_var(t: &Term) -> Option<&str> {
    match t {
        Term::Var(name) => Some(name.as_str()),
        _ => None,
    }
}

pub fn direct_predicate(f: &DogwoodFormula) -> Option<&Predicate> {
    match f {
        DogwoodFormula::Predicate(p) => Some(p),
        _ => None,
    }
}

fn within(trace: &[DogwoodEvent], i: usize, j: usize, w: Window, audit: &mut NumericAudit) -> bool {
    let (Some(now), Some(then_ev)) = (trace.get(i), trace.get(j)) else {
        return false;
    };
    if w.checked_seconds().is_none() {
        audit.interval_mul = false;
    }
    if now.ts.checked_sub(then_ev.ts).is_none() {
        audit.timestamp_sub = false;
    }
    let delta = now.ts.saturating_sub(then_ev.ts);
    let secs = w.saturating_seconds();
    0 <= delta && delta <= secs
}

fn eval_term_val(
    trace: &[DogwoodEvent],
    current_req_idx: usize,
    _i: usize,
    env: &Env,
    t: &Term,
    audit: &mut NumericAudit,
) -> Option<DogwoodValue> {
    match t {
        Term::Var(x) => lookup(env, x).cloned(),
        Term::Lit(v) => Some(v.clone()),
        Term::Wildcard => None,
        Term::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(eval_term_val(trace, current_req_idx, _i, env, item, audit)?);
            }
            Some(DogwoodValue::Array(out))
        }
        Term::ContextField(path) => trace.get(current_req_idx)?.lookup_context(path),
        Term::ScopeField(path) => trace.get(current_req_idx)?.lookup_scope(path),
        Term::Arith { op, left, right } => {
            let a = eval_term_val(trace, current_req_idx, _i, env, left, audit)?.as_int()?;
            let b = eval_term_val(trace, current_req_idx, _i, env, right, audit)?.as_int()?;
            let exact: i128 = match op {
                Arith::Add => (a as i128) + (b as i128),
                Arith::Sub => (a as i128) - (b as i128),
                Arith::Mul => (a as i128) * (b as i128),
            };
            if i64::try_from(exact).is_err() {
                audit.i64_arithmetic = false;
            }
            let op_code = match op {
                Arith::Add => 0,
                Arith::Sub => 1,
                Arith::Mul => 2,
            };
            Some(DogwoodValue::Int(arith_saturate_i64(a, b, op_code)))
        }
        Term::Agg {
            kind,
            for_vars,
            body,
        } => {
            let sub_env = shed(env, for_vars);
            let rows = eval_rows_impl(trace, current_req_idx, _i, &sub_env, body, audit);
            let proj = project_dedup(for_vars, &rows);
            match kind {
                Agg::Count => {
                    let len_i128 = proj.len() as i128;
                    if i64::try_from(len_i128).is_err() {
                        audit.i64_arithmetic = false;
                    }
                    Some(DogwoodValue::Int(clamp_i128_to_i64(len_i128)))
                }
                Agg::Sum(col) => {
                    let (clamped, fits) = sum_clamp_i64(&proj, col);
                    if !fits {
                        audit.i64_arithmetic = false;
                    }
                    Some(DogwoodValue::Int(clamped))
                }
            }
        }
    }
}

pub fn match_pred(
    trace: &[DogwoodEvent],
    current_req_idx: usize,
    i: usize,
    env: &Env,
    pred: &Predicate,
    audit: &mut NumericAudit,
) -> Option<Row> {
    let ev = trace.get(i)?;
    if ev.identity != pred.identity {
        return None;
    }
    let mut binds: Row = Vec::new();
    for (path, term) in &pred.args {
        let value = lookup(&ev.fields, path)?;
        if value.is_null() {
            return None;
        }
        match term {
            Term::Wildcard => {}
            Term::Var(x) => {
                if let Some(old) = lookup(env, x).or_else(|| lookup(&binds, x)) {
                    if !old.dom_eq(value) {
                        return None;
                    }
                } else {
                    binds.push((x.clone(), value.clone()));
                }
            }
            other => {
                let lit = eval_term_val(trace, current_req_idx, i, env, other, audit)?;
                if !lit.dom_eq(value) {
                    return None;
                }
            }
        }
    }
    binds.sort_by(|a, b| a.0.cmp(&b.0));
    Some(binds)
}

/// Evaluation of binary comparison operators; returns `false` (even for `!=`) if either operand fails resolution.
pub fn eval_comparison(op: Cmp, a: Option<&DogwoodValue>, b: Option<&DogwoodValue>) -> bool {
    let (Some(a), Some(b)) = (a, b) else {
        return false;
    };
    match op {
        Cmp::Eq => a.dom_eq(b),
        Cmp::Ne => !a.dom_eq(b),
        Cmp::Lt | Cmp::Le | Cmp::Gt | Cmp::Ge => {
            let (Some(x), Some(y)) = (a.as_int(), b.as_int()) else {
                return false;
            };
            match op {
                Cmp::Lt => x < y,
                Cmp::Le => x <= y,
                Cmp::Gt => x > y,
                Cmp::Ge => x >= y,
                _ => false,
            }
        }
    }
}

fn eval_bool_impl(
    trace: &[DogwoodEvent],
    current_req_idx: usize,
    i: usize,
    env: &Env,
    f: &DogwoodFormula,
    audit: &mut NumericAudit,
) -> bool {
    match f {
        DogwoodFormula::Predicate(p) => match_pred(trace, current_req_idx, i, env, p, audit).is_some(),
        DogwoodFormula::Tp(x) => {
            let v = DogwoodValue::Int(i as i64);
            lookup(env, x).is_none_or(|bound| bound.dom_eq(&v))
        }
        DogwoodFormula::And(l, r) => {
            if let Some(p) = direct_predicate(l) {
                if let Some(row) = match_pred(trace, current_req_idx, i, env, p, audit) {
                    let next_env = overlay(env, &row);
                    eval_bool_impl(trace, current_req_idx, i, &next_env, r, audit)
                } else {
                    false
                }
            } else {
                eval_bool_impl(trace, current_req_idx, i, env, l, audit)
                    && eval_bool_impl(trace, current_req_idx, i, env, r, audit)
            }
        }
        DogwoodFormula::Or(l, r) => {
            eval_bool_impl(trace, current_req_idx, i, env, l, audit)
                || eval_bool_impl(trace, current_req_idx, i, env, r, audit)
        }
        DogwoodFormula::Not(inner) => {
            !eval_bool_impl(trace, current_req_idx, i, env, inner, audit)
        }
        DogwoodFormula::Formerly(w, body) => (0..=i)
            .rev()
            .any(|j| within(trace, i, j, *w, audit) && eval_bool_impl(trace, current_req_idx, j, env, body, audit)),
        DogwoodFormula::Previous(w, body) => {
            i > 0
                && within(trace, i, i - 1, *w, audit)
                && eval_bool_impl(trace, current_req_idx, i - 1, env, body, audit)
        }
        DogwoodFormula::Since(w, l, r) => (0..=i).rev().any(|j| {
            within(trace, i, j, *w, audit)
                && eval_bool_impl(trace, current_req_idx, j, env, r, audit)
                && ((j + 1)..=i).all(|k| eval_bool_impl(trace, current_req_idx, k, env, l, audit))
        }),
        DogwoodFormula::Exists(x, body) => {
            let sub_env = drop_var(env, x);
            !eval_rows_impl(trace, current_req_idx, i, &sub_env, body, audit).is_empty()
        }
        DogwoodFormula::Comparison { op, left, right } => {
            let a = eval_term_val(trace, current_req_idx, i, env, left, audit);
            let b = eval_term_val(trace, current_req_idx, i, env, right, audit);
            eval_comparison(*op, a.as_ref(), b.as_ref())
        }
    }
}

fn eval_rows_impl(
    trace: &[DogwoodEvent],
    current_req_idx: usize,
    i: usize,
    env: &Env,
    f: &DogwoodFormula,
    audit: &mut NumericAudit,
) -> Vec<Row> {
    match f {
        DogwoodFormula::Predicate(p) => match_pred(trace, current_req_idx, i, env, p, audit)
            .into_iter()
            .collect(),
        DogwoodFormula::Tp(x) => {
            let v = DogwoodValue::Int(i as i64);
            if lookup(env, x).is_none_or(|bound| bound.dom_eq(&v)) {
                vec![vec![(x.clone(), v)]]
            } else {
                vec![]
            }
        }
        DogwoodFormula::And(l, r) => {
            let left_rows = eval_rows_impl(trace, current_req_idx, i, env, l, audit);
            let mut out = Vec::new();
            for a in left_rows {
                let next_env = overlay(env, &a);
                let right_rows = eval_rows_impl(trace, current_req_idx, i, &next_env, r, audit);
                for b in right_rows {
                    if let Some(joined) = join_rows(&a, &b) {
                        out.push(joined);
                    }
                }
            }
            out
        }
        DogwoodFormula::Or(l, r) => {
            let mut combined = eval_rows_impl(trace, current_req_idx, i, env, l, audit);
            combined.extend(eval_rows_impl(trace, current_req_idx, i, env, r, audit));
            distinct_rows(combined)
        }
        DogwoodFormula::Not(inner) => {
            if eval_bool_impl(trace, current_req_idx, i, env, inner, audit) {
                vec![]
            } else {
                vec![vec![]]
            }
        }
        DogwoodFormula::Formerly(w, body) => {
            let mut out = Vec::new();
            for j in 0..=i {
                if within(trace, i, j, *w, audit) {
                    out.extend(eval_rows_impl(trace, current_req_idx, j, env, body, audit));
                }
            }
            distinct_rows(out)
        }
        DogwoodFormula::Previous(w, body) => {
            if i > 0 && within(trace, i, i - 1, *w, audit) {
                eval_rows_impl(trace, current_req_idx, i - 1, env, body, audit)
            } else {
                vec![]
            }
        }
        DogwoodFormula::Since(w, l, r) => {
            let mut out = Vec::new();
            for j in 0..=i {
                if within(trace, i, j, *w, audit) {
                    let anchors = eval_rows_impl(trace, current_req_idx, j, env, r, audit);
                    for row in anchors {
                        let next_env = overlay(env, &row);
                        if ((j + 1)..=i)
                            .all(|k| eval_bool_impl(trace, current_req_idx, k, &next_env, l, audit))
                        {
                            out.push(row);
                        }
                    }
                }
            }
            distinct_rows(out)
        }
        DogwoodFormula::Exists(x, body) => {
            let sub_env = drop_var(env, x);
            let rows = eval_rows_impl(trace, current_req_idx, i, &sub_env, body, audit);
            let stripped: Vec<Row> = rows.into_iter().map(|r| drop_var(&r, x)).collect();
            distinct_rows(stripped)
        }
        DogwoodFormula::Comparison { op, left, right } => {
            if *op == Cmp::Eq {
                let ux = bare_var(left).filter(|x| lookup(env, x).is_none());
                let uy = bare_var(right).filter(|y| lookup(env, y).is_none());
                match (ux, uy) {
                    (Some(name), None) => {
                        return eval_term_val(trace, current_req_idx, i, env, right, audit)
                            .map(|v| vec![vec![(name.to_string(), v)]])
                            .unwrap_or_default();
                    }
                    (None, Some(name)) => {
                        return eval_term_val(trace, current_req_idx, i, env, left, audit)
                            .map(|v| vec![vec![(name.to_string(), v)]])
                            .unwrap_or_default();
                    }
                    _ => {}
                }
            }
            let a = eval_term_val(trace, current_req_idx, i, env, left, audit);
            let b = eval_term_val(trace, current_req_idx, i, env, right, audit);
            if eval_comparison(*op, a.as_ref(), b.as_ref()) {
                vec![vec![]]
            } else {
                vec![]
            }
        }
    }
}

pub fn eval_bool_with_audit(
    trace: &[DogwoodEvent],
    i: usize,
    env: &Env,
    f: &DogwoodFormula,
) -> (bool, NumericAudit) {
    let mut audit = NumericAudit::default();
    let ans = eval_bool_impl(trace, i, i, env, f, &mut audit);
    (ans, audit)
}

pub fn eval_rows_with_audit(
    trace: &[DogwoodEvent],
    i: usize,
    env: &Env,
    f: &DogwoodFormula,
) -> (Vec<Row>, NumericAudit) {
    let mut audit = NumericAudit::default();
    let rows = eval_rows_impl(trace, i, i, env, f, &mut audit);
    (rows, audit)
}

pub fn eval_bool(trace: &[DogwoodEvent], i: usize, env: &Env, f: &DogwoodFormula) -> bool {
    eval_bool_with_audit(trace, i, env, f).0
}

pub fn eval_rows(trace: &[DogwoodEvent], i: usize, env: &Env, f: &DogwoodFormula) -> Vec<Row> {
    eval_rows_with_audit(trace, i, env, f).0
}
