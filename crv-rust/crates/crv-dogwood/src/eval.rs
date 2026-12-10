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

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
pub struct Predicate {
    pub identity: Identity,
    pub args: Vec<(String, Term)>,
}

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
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

// Explicit iterative Drop, Clone, Debug, PartialEq, Eq implemented below.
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

enum DropNode {
    Term(Term),
    Formula(DogwoodFormula),
}

#[inline]
fn term_is_leaf_drop(t: &Term) -> bool {
    matches!(
        t,
        Term::Var(_) | Term::Lit(_) | Term::Wildcard | Term::ContextField(_) | Term::ScopeField(_)
    )
}

#[inline]
fn formula_is_leaf_drop(f: &DogwoodFormula) -> bool {
    matches!(f, DogwoodFormula::Tp(_))
}

#[inline]
fn drain_term_drop(t: &mut Term, stack: &mut Vec<DropNode>) {
    match t {
        Term::Array(items) => {
            for item in std::mem::take(items) {
                if !term_is_leaf_drop(&item) {
                    stack.push(DropNode::Term(item));
                }
            }
        }
        Term::Arith { left, right, .. } => {
            if !term_is_leaf_drop(right) {
                stack.push(DropNode::Term(std::mem::replace(
                    right.as_mut(),
                    Term::Wildcard,
                )));
            }
            if !term_is_leaf_drop(left) {
                stack.push(DropNode::Term(std::mem::replace(
                    left.as_mut(),
                    Term::Wildcard,
                )));
            }
        }
        Term::Agg { body, .. } => {
            if !formula_is_leaf_drop(body) {
                stack.push(DropNode::Formula(std::mem::replace(
                    body.as_mut(),
                    DogwoodFormula::Tp(String::new()),
                )));
            }
        }
        Term::Var(_)
        | Term::Lit(_)
        | Term::Wildcard
        | Term::ContextField(_)
        | Term::ScopeField(_) => {}
    }
}

#[inline]
fn drain_formula_drop(f: &mut DogwoodFormula, stack: &mut Vec<DropNode>) {
    match f {
        DogwoodFormula::Predicate(p) => {
            for (_, term) in std::mem::take(&mut p.args) {
                if !term_is_leaf_drop(&term) {
                    stack.push(DropNode::Term(term));
                }
            }
        }
        DogwoodFormula::And(l, r) | DogwoodFormula::Or(l, r) | DogwoodFormula::Since(_, l, r) => {
            if !formula_is_leaf_drop(r) {
                stack.push(DropNode::Formula(std::mem::replace(
                    r.as_mut(),
                    DogwoodFormula::Tp(String::new()),
                )));
            }
            if !formula_is_leaf_drop(l) {
                stack.push(DropNode::Formula(std::mem::replace(
                    l.as_mut(),
                    DogwoodFormula::Tp(String::new()),
                )));
            }
        }
        DogwoodFormula::Not(inner)
        | DogwoodFormula::Formerly(_, inner)
        | DogwoodFormula::Previous(_, inner)
        | DogwoodFormula::Exists(_, inner) => {
            if !formula_is_leaf_drop(inner) {
                stack.push(DropNode::Formula(std::mem::replace(
                    inner.as_mut(),
                    DogwoodFormula::Tp(String::new()),
                )));
            }
        }
        DogwoodFormula::Comparison { left, right, .. } => {
            if !term_is_leaf_drop(right) {
                stack.push(DropNode::Term(std::mem::replace(right, Term::Wildcard)));
            }
            if !term_is_leaf_drop(left) {
                stack.push(DropNode::Term(std::mem::replace(left, Term::Wildcard)));
            }
        }
        DogwoodFormula::Tp(_) => {}
    }
}

fn drain_drop_stack(mut stack: Vec<DropNode>) {
    while let Some(node) = stack.pop() {
        match node {
            DropNode::Term(mut t) => drain_term_drop(&mut t, &mut stack),
            DropNode::Formula(mut f) => drain_formula_drop(&mut f, &mut stack),
        }
    }
}

impl Drop for Predicate {
    fn drop(&mut self) {
        if self.args.iter().all(|(_, t)| term_is_leaf_drop(t)) {
            return;
        }
        let mut stack = Vec::new();
        for (_, t) in std::mem::take(&mut self.args) {
            if !term_is_leaf_drop(&t) {
                stack.push(DropNode::Term(t));
            }
        }
        drain_drop_stack(stack);
    }
}

impl Drop for Term {
    fn drop(&mut self) {
        if term_is_leaf_drop(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_term_drop(self, &mut stack);
        drain_drop_stack(stack);
    }
}

impl Drop for DogwoodFormula {
    fn drop(&mut self) {
        if formula_is_leaf_drop(self) {
            return;
        }
        let mut stack = Vec::new();
        drain_formula_drop(self, &mut stack);
        drain_drop_stack(stack);
    }
}

enum CloneOp<'a> {
    EnterTerm(&'a Term),
    EnterFormula(&'a DogwoodFormula),
    BuildTermArray(usize),
    BuildTermArith(Arith),
    BuildTermAgg(Agg, Vec<String>),
    BuildPred { identity: Identity, keys: Vec<String> },
    BuildAnd,
    BuildOr,
    BuildNot,
    BuildFormerly(Window),
    BuildPrevious(Window),
    BuildSince(Window),
    BuildExists(String),
    BuildComparison(Cmp),
}

fn run_clone_ops(
    mut ops: Vec<CloneOp<'_>>,
    term_vals: &mut Vec<Term>,
    formula_vals: &mut Vec<DogwoodFormula>,
) {
    while let Some(op) = ops.pop() {
        match op {
            CloneOp::EnterTerm(t) => match t {
                Term::Var(s) => term_vals.push(Term::Var(s.clone())),
                Term::Lit(v) => term_vals.push(Term::Lit(v.clone())),
                Term::Wildcard => term_vals.push(Term::Wildcard),
                Term::ContextField(p) => term_vals.push(Term::ContextField(p.clone())),
                Term::ScopeField(p) => term_vals.push(Term::ScopeField(p.clone())),
                Term::Array(items) => {
                    ops.push(CloneOp::BuildTermArray(items.len()));
                    for it in items.iter().rev() {
                        ops.push(CloneOp::EnterTerm(it));
                    }
                }
                Term::Arith { op, left, right } => {
                    ops.push(CloneOp::BuildTermArith(*op));
                    ops.push(CloneOp::EnterTerm(right));
                    ops.push(CloneOp::EnterTerm(left));
                }
                Term::Agg {
                    kind,
                    for_vars,
                    body,
                } => {
                    ops.push(CloneOp::BuildTermAgg(kind.clone(), for_vars.clone()));
                    ops.push(CloneOp::EnterFormula(body));
                }
            },
            CloneOp::EnterFormula(f) => match f {
                DogwoodFormula::Predicate(p) => {
                    let keys: Vec<String> = p.args.iter().map(|(k, _)| k.clone()).collect();
                    ops.push(CloneOp::BuildPred {
                        identity: p.identity.clone(),
                        keys,
                    });
                    for (_, t) in p.args.iter().rev() {
                        ops.push(CloneOp::EnterTerm(t));
                    }
                }
                DogwoodFormula::Tp(s) => formula_vals.push(DogwoodFormula::Tp(s.clone())),
                DogwoodFormula::And(l, r) => {
                    ops.push(CloneOp::BuildAnd);
                    ops.push(CloneOp::EnterFormula(r));
                    ops.push(CloneOp::EnterFormula(l));
                }
                DogwoodFormula::Or(l, r) => {
                    ops.push(CloneOp::BuildOr);
                    ops.push(CloneOp::EnterFormula(r));
                    ops.push(CloneOp::EnterFormula(l));
                }
                DogwoodFormula::Not(inner) => {
                    ops.push(CloneOp::BuildNot);
                    ops.push(CloneOp::EnterFormula(inner));
                }
                DogwoodFormula::Formerly(w, body) => {
                    ops.push(CloneOp::BuildFormerly(*w));
                    ops.push(CloneOp::EnterFormula(body));
                }
                DogwoodFormula::Previous(w, body) => {
                    ops.push(CloneOp::BuildPrevious(*w));
                    ops.push(CloneOp::EnterFormula(body));
                }
                DogwoodFormula::Since(w, l, r) => {
                    ops.push(CloneOp::BuildSince(*w));
                    ops.push(CloneOp::EnterFormula(r));
                    ops.push(CloneOp::EnterFormula(l));
                }
                DogwoodFormula::Exists(x, body) => {
                    ops.push(CloneOp::BuildExists(x.clone()));
                    ops.push(CloneOp::EnterFormula(body));
                }
                DogwoodFormula::Comparison { op, left, right } => {
                    ops.push(CloneOp::BuildComparison(*op));
                    ops.push(CloneOp::EnterTerm(right));
                    ops.push(CloneOp::EnterTerm(left));
                }
            },
            CloneOp::BuildTermArray(n) => {
                let start = term_vals.len() - n;
                let items: Vec<Term> = term_vals.drain(start..).collect();
                term_vals.push(Term::Array(items));
            }
            CloneOp::BuildTermArith(op) => {
                let right = term_vals.pop().unwrap();
                let left = term_vals.pop().unwrap();
                term_vals.push(Term::Arith {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                });
            }
            CloneOp::BuildTermAgg(kind, for_vars) => {
                let body = formula_vals.pop().unwrap();
                term_vals.push(Term::Agg {
                    kind,
                    for_vars,
                    body: Box::new(body),
                });
            }
            CloneOp::BuildPred { identity, keys } => {
                let start = term_vals.len() - keys.len();
                let args: Vec<(String, Term)> =
                    keys.into_iter().zip(term_vals.drain(start..)).collect();
                formula_vals.push(DogwoodFormula::Predicate(Predicate { identity, args }));
            }
            CloneOp::BuildAnd => {
                let r = formula_vals.pop().unwrap();
                let l = formula_vals.pop().unwrap();
                formula_vals.push(DogwoodFormula::And(Box::new(l), Box::new(r)));
            }
            CloneOp::BuildOr => {
                let r = formula_vals.pop().unwrap();
                let l = formula_vals.pop().unwrap();
                formula_vals.push(DogwoodFormula::Or(Box::new(l), Box::new(r)));
            }
            CloneOp::BuildNot => {
                let inner = formula_vals.pop().unwrap();
                formula_vals.push(DogwoodFormula::Not(Box::new(inner)));
            }
            CloneOp::BuildFormerly(w) => {
                let body = formula_vals.pop().unwrap();
                formula_vals.push(DogwoodFormula::Formerly(w, Box::new(body)));
            }
            CloneOp::BuildPrevious(w) => {
                let body = formula_vals.pop().unwrap();
                formula_vals.push(DogwoodFormula::Previous(w, Box::new(body)));
            }
            CloneOp::BuildSince(w) => {
                let r = formula_vals.pop().unwrap();
                let l = formula_vals.pop().unwrap();
                formula_vals.push(DogwoodFormula::Since(w, Box::new(l), Box::new(r)));
            }
            CloneOp::BuildExists(x) => {
                let body = formula_vals.pop().unwrap();
                formula_vals.push(DogwoodFormula::Exists(x, Box::new(body)));
            }
            CloneOp::BuildComparison(op) => {
                let right = term_vals.pop().unwrap();
                let left = term_vals.pop().unwrap();
                formula_vals.push(DogwoodFormula::Comparison { op, left, right });
            }
        }
    }
}

impl Clone for Predicate {
    fn clone(&self) -> Self {
        let keys: Vec<String> = self.args.iter().map(|(k, _)| k.clone()).collect();
        let mut ops = Vec::with_capacity(self.args.len());
        for (_, t) in self.args.iter().rev() {
            ops.push(CloneOp::EnterTerm(t));
        }
        let mut term_vals = Vec::with_capacity(self.args.len());
        let mut formula_vals = Vec::new();
        run_clone_ops(ops, &mut term_vals, &mut formula_vals);
        let args = keys.into_iter().zip(term_vals).collect();
        Predicate {
            identity: self.identity.clone(),
            args,
        }
    }
}

impl Clone for Term {
    fn clone(&self) -> Self {
        let mut term_vals = Vec::new();
        let mut formula_vals = Vec::new();
        run_clone_ops(vec![CloneOp::EnterTerm(self)], &mut term_vals, &mut formula_vals);
        term_vals.pop().unwrap()
    }
}

impl Clone for DogwoodFormula {
    fn clone(&self) -> Self {
        let mut term_vals = Vec::new();
        let mut formula_vals = Vec::new();
        run_clone_ops(
            vec![CloneOp::EnterFormula(self)],
            &mut term_vals,
            &mut formula_vals,
        );
        formula_vals.pop().unwrap()
    }
}

enum DebugTok<'a> {
    Term(&'a Term),
    Formula(&'a DogwoodFormula),
    Str(&'static str),
    EscStr(&'a str),
    VecStr(&'a [String]),
    Identity(&'a Identity),
    Arith(Arith),
    Cmp(Cmp),
    Agg(&'a Agg),
    Win(Window),
}

fn fmt_debug_toks(
    mut stack: Vec<DebugTok<'_>>,
    f: &mut core::fmt::Formatter<'_>,
) -> core::fmt::Result {
    while let Some(tok) = stack.pop() {
        match tok {
            DebugTok::Str(s) => f.write_str(s)?,
            DebugTok::EscStr(s) => core::fmt::Debug::fmt(s, f)?,
            DebugTok::VecStr(v) => core::fmt::Debug::fmt(v, f)?,
            DebugTok::Identity(id) => core::fmt::Debug::fmt(id, f)?,
            DebugTok::Arith(op) => core::fmt::Debug::fmt(&op, f)?,
            DebugTok::Cmp(op) => core::fmt::Debug::fmt(&op, f)?,
            DebugTok::Agg(kind) => core::fmt::Debug::fmt(kind, f)?,
            DebugTok::Win(w) => core::fmt::Debug::fmt(&w, f)?,
            DebugTok::Term(t) => match t {
                Term::Var(s) => f.debug_tuple("Var").field(s).finish()?,
                Term::Lit(v) => f.debug_tuple("Lit").field(v).finish()?,
                Term::Wildcard => f.write_str("Wildcard")?,
                Term::ContextField(p) => f.debug_tuple("ContextField").field(p).finish()?,
                Term::ScopeField(p) => f.debug_tuple("ScopeField").field(p).finish()?,
                Term::Array(items) => {
                    f.write_str("Array([")?;
                    stack.push(DebugTok::Str("])"));
                    for (idx, it) in items.iter().enumerate().rev() {
                        stack.push(DebugTok::Term(it));
                        if idx > 0 {
                            stack.push(DebugTok::Str(", "));
                        }
                    }
                }
                Term::Arith { op, left, right } => {
                    f.write_str("Arith { op: ")?;
                    stack.push(DebugTok::Str(" }"));
                    stack.push(DebugTok::Term(right));
                    stack.push(DebugTok::Str(", right: "));
                    stack.push(DebugTok::Term(left));
                    stack.push(DebugTok::Str(", left: "));
                    stack.push(DebugTok::Arith(*op));
                }
                Term::Agg {
                    kind,
                    for_vars,
                    body,
                } => {
                    f.write_str("Agg { kind: ")?;
                    stack.push(DebugTok::Str(" }"));
                    stack.push(DebugTok::Formula(body));
                    stack.push(DebugTok::Str(", body: "));
                    stack.push(DebugTok::VecStr(for_vars));
                    stack.push(DebugTok::Str(", for_vars: "));
                    stack.push(DebugTok::Agg(kind));
                }
            },
            DebugTok::Formula(node) => match node {
                DogwoodFormula::Predicate(p) => {
                    f.write_str("Predicate(Predicate { identity: ")?;
                    stack.push(DebugTok::Str("] })"));
                    for (idx, (k, t)) in p.args.iter().enumerate().rev() {
                        stack.push(DebugTok::Str(")"));
                        stack.push(DebugTok::Term(t));
                        stack.push(DebugTok::Str(", "));
                        stack.push(DebugTok::EscStr(k));
                        stack.push(DebugTok::Str("("));
                        if idx > 0 {
                            stack.push(DebugTok::Str(", "));
                        }
                    }
                    stack.push(DebugTok::Str(", args: ["));
                    stack.push(DebugTok::Identity(&p.identity));
                }
                DogwoodFormula::Tp(s) => f.debug_tuple("Tp").field(s).finish()?,
                DogwoodFormula::And(l, r) => {
                    f.write_str("And(")?;
                    stack.push(DebugTok::Str(")"));
                    stack.push(DebugTok::Formula(r));
                    stack.push(DebugTok::Str(", "));
                    stack.push(DebugTok::Formula(l));
                }
                DogwoodFormula::Or(l, r) => {
                    f.write_str("Or(")?;
                    stack.push(DebugTok::Str(")"));
                    stack.push(DebugTok::Formula(r));
                    stack.push(DebugTok::Str(", "));
                    stack.push(DebugTok::Formula(l));
                }
                DogwoodFormula::Not(inner) => {
                    f.write_str("Not(")?;
                    stack.push(DebugTok::Str(")"));
                    stack.push(DebugTok::Formula(inner));
                }
                DogwoodFormula::Formerly(w, body) => {
                    f.write_str("Formerly(")?;
                    stack.push(DebugTok::Str(")"));
                    stack.push(DebugTok::Formula(body));
                    stack.push(DebugTok::Str(", "));
                    stack.push(DebugTok::Win(*w));
                }
                DogwoodFormula::Previous(w, body) => {
                    f.write_str("Previous(")?;
                    stack.push(DebugTok::Str(")"));
                    stack.push(DebugTok::Formula(body));
                    stack.push(DebugTok::Str(", "));
                    stack.push(DebugTok::Win(*w));
                }
                DogwoodFormula::Since(w, l, r) => {
                    f.write_str("Since(")?;
                    stack.push(DebugTok::Str(")"));
                    stack.push(DebugTok::Formula(r));
                    stack.push(DebugTok::Str(", "));
                    stack.push(DebugTok::Formula(l));
                    stack.push(DebugTok::Str(", "));
                    stack.push(DebugTok::Win(*w));
                }
                DogwoodFormula::Exists(x, body) => {
                    f.write_str("Exists(")?;
                    stack.push(DebugTok::Str(")"));
                    stack.push(DebugTok::Formula(body));
                    stack.push(DebugTok::Str(", "));
                    stack.push(DebugTok::EscStr(x));
                }
                DogwoodFormula::Comparison { op, left, right } => {
                    f.write_str("Comparison { op: ")?;
                    stack.push(DebugTok::Str(" }"));
                    stack.push(DebugTok::Term(right));
                    stack.push(DebugTok::Str(", right: "));
                    stack.push(DebugTok::Term(left));
                    stack.push(DebugTok::Str(", left: "));
                    stack.push(DebugTok::Cmp(*op));
                }
            },
        }
    }
    Ok(())
}

impl core::fmt::Debug for Predicate {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Predicate { identity: ")?;
        let mut stack = vec![DebugTok::Str("] }")];
        for (idx, (k, t)) in self.args.iter().enumerate().rev() {
            stack.push(DebugTok::Str(")"));
            stack.push(DebugTok::Term(t));
            stack.push(DebugTok::Str(", "));
            stack.push(DebugTok::EscStr(k));
            stack.push(DebugTok::Str("("));
            if idx > 0 {
                stack.push(DebugTok::Str(", "));
            }
        }
        stack.push(DebugTok::Str(", args: ["));
        stack.push(DebugTok::Identity(&self.identity));
        fmt_debug_toks(stack, f)
    }
}

impl core::fmt::Debug for Term {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_debug_toks(vec![DebugTok::Term(self)], f)
    }
}

impl core::fmt::Debug for DogwoodFormula {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        fmt_debug_toks(vec![DebugTok::Formula(self)], f)
    }
}

enum EqPair<'a> {
    Term(&'a Term, &'a Term),
    Formula(&'a DogwoodFormula, &'a DogwoodFormula),
}

fn eq_iter(mut stack: Vec<EqPair<'_>>) -> bool {
    while let Some(pair) = stack.pop() {
        match pair {
            EqPair::Term(a, b) => match (a, b) {
                (Term::Var(x), Term::Var(y)) if x == y => {}
                (Term::Lit(x), Term::Lit(y)) if x == y => {}
                (Term::Wildcard, Term::Wildcard) => {}
                (Term::ContextField(x), Term::ContextField(y)) if x == y => {}
                (Term::ScopeField(x), Term::ScopeField(y)) if x == y => {}
                (Term::Array(xs), Term::Array(ys)) if xs.len() == ys.len() => {
                    for (x, y) in xs.iter().zip(ys.iter()).rev() {
                        stack.push(EqPair::Term(x, y));
                    }
                }
                (
                    Term::Arith {
                        op: op1,
                        left: l1,
                        right: r1,
                    },
                    Term::Arith {
                        op: op2,
                        left: l2,
                        right: r2,
                    },
                ) if op1 == op2 => {
                    stack.push(EqPair::Term(r1, r2));
                    stack.push(EqPair::Term(l1, l2));
                }
                (
                    Term::Agg {
                        kind: k1,
                        for_vars: v1,
                        body: b1,
                    },
                    Term::Agg {
                        kind: k2,
                        for_vars: v2,
                        body: b2,
                    },
                ) if k1 == k2 && v1 == v2 => {
                    stack.push(EqPair::Formula(b1, b2));
                }
                _ => return false,
            },
            EqPair::Formula(a, b) => match (a, b) {
                (DogwoodFormula::Predicate(p1), DogwoodFormula::Predicate(p2))
                    if p1.identity == p2.identity && p1.args.len() == p2.args.len() =>
                {
                    for ((k1, t1), (k2, t2)) in p1.args.iter().zip(p2.args.iter()).rev() {
                        if k1 != k2 {
                            return false;
                        }
                        stack.push(EqPair::Term(t1, t2));
                    }
                }
                (DogwoodFormula::Tp(x), DogwoodFormula::Tp(y)) if x == y => {}
                (DogwoodFormula::And(l1, r1), DogwoodFormula::And(l2, r2))
                | (DogwoodFormula::Or(l1, r1), DogwoodFormula::Or(l2, r2)) => {
                    stack.push(EqPair::Formula(r1, r2));
                    stack.push(EqPair::Formula(l1, l2));
                }
                (DogwoodFormula::Not(x), DogwoodFormula::Not(y)) => {
                    stack.push(EqPair::Formula(x, y));
                }
                (DogwoodFormula::Formerly(w1, b1), DogwoodFormula::Formerly(w2, b2))
                | (DogwoodFormula::Previous(w1, b1), DogwoodFormula::Previous(w2, b2))
                    if w1 == w2 =>
                {
                    stack.push(EqPair::Formula(b1, b2));
                }
                (DogwoodFormula::Since(w1, l1, r1), DogwoodFormula::Since(w2, l2, r2))
                    if w1 == w2 =>
                {
                    stack.push(EqPair::Formula(r1, r2));
                    stack.push(EqPair::Formula(l1, l2));
                }
                (DogwoodFormula::Exists(v1, b1), DogwoodFormula::Exists(v2, b2)) if v1 == v2 => {
                    stack.push(EqPair::Formula(b1, b2));
                }
                (
                    DogwoodFormula::Comparison {
                        op: o1,
                        left: l1,
                        right: r1,
                    },
                    DogwoodFormula::Comparison {
                        op: o2,
                        left: l2,
                        right: r2,
                    },
                ) if o1 == o2 => {
                    stack.push(EqPair::Term(r1, r2));
                    stack.push(EqPair::Term(l1, l2));
                }
                _ => return false,
            },
        }
    }
    true
}

impl PartialEq for Predicate {
    fn eq(&self, other: &Self) -> bool {
        if self.identity != other.identity || self.args.len() != other.args.len() {
            return false;
        }
        let mut stack = Vec::with_capacity(self.args.len());
        for ((k1, t1), (k2, t2)) in self.args.iter().zip(other.args.iter()).rev() {
            if k1 != k2 {
                return false;
            }
            stack.push(EqPair::Term(t1, t2));
        }
        eq_iter(stack)
    }
}

impl Eq for Predicate {}

impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        eq_iter(vec![EqPair::Term(self, other)])
    }
}

impl Eq for Term {}

impl PartialEq for DogwoodFormula {
    fn eq(&self, other: &Self) -> bool {
        eq_iter(vec![EqPair::Formula(self, other)])
    }
}

impl Eq for DogwoodFormula {}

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
        if path.is_empty() {
            return None;
        }
        self.context_values
            .iter()
            .find(|(p, _)| p == path)
            .map(|(_, v)| v.clone())
    }

    pub fn lookup_scope(&self, path: &[String]) -> Option<DogwoodValue> {
        if path.is_empty() {
            return None;
        }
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

enum EnvSlot<'a> {
    Borrowed(&'a Env),
    Owned(Env),
}

impl<'a> EnvSlot<'a> {
    #[inline]
    fn as_env(&self) -> &Env {
        match self {
            EnvSlot::Borrowed(e) => e,
            EnvSlot::Owned(e) => e,
        }
    }
}

enum EvalRet {
    Bool(bool),
    Rows(Vec<Row>),
    Term(Option<DogwoodValue>),
}

enum MatchPredTarget<'a> {
    BoolOnly,
    SingleRow,
    BoolAndDirect {
        rhs: &'a DogwoodFormula,
        env_id: usize,
        current_req_idx: usize,
        i: usize,
    },
}

enum EvalFrame<'a> {
    EvalBool {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        f: &'a DogwoodFormula,
    },
    EvalRows {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        f: &'a DogwoodFormula,
    },
    EvalTerm {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        t: &'a Term,
    },
    MatchPredLoop {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        pred: &'a Predicate,
        arg_idx: usize,
        binds: Row,
        target: MatchPredTarget<'a>,
    },
    MatchPredWaitTerm {
        expected: &'a DogwoodValue,
    },
    BoolAndRight {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        rhs: &'a DogwoodFormula,
    },
    BoolOrRight {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        rhs: &'a DogwoodFormula,
    },
    BoolNot,
    BoolFormerlyLoop {
        current_req_idx: usize,
        i: usize,
        w: Window,
        body: &'a DogwoodFormula,
        env_id: usize,
        next_j: Option<usize>,
    },
    BoolFormerlyWaitBody,
    BoolSinceLoop {
        current_req_idx: usize,
        i: usize,
        w: Window,
        l: &'a DogwoodFormula,
        r: &'a DogwoodFormula,
        env_id: usize,
        next_j: Option<usize>,
    },
    BoolSinceWaitR {
        current_req_idx: usize,
        i: usize,
        l: &'a DogwoodFormula,
        env_id: usize,
        j: usize,
    },
    BoolSinceCheckKLoop {
        current_req_idx: usize,
        i: usize,
        l: &'a DogwoodFormula,
        env_id: usize,
        k: usize,
    },
    BoolSinceWaitK,
    BoolFromNonEmptyRows,
    BoolCmpWaitLeft {
        op: Cmp,
        right: &'a Term,
        current_req_idx: usize,
        i: usize,
        env_id: usize,
    },
    BoolCmpWaitRight {
        op: Cmp,
        left: Option<DogwoodValue>,
    },
    TermArrayLoop {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        items: &'a [Term],
        idx: usize,
        acc: Vec<DogwoodValue>,
    },
    TermArrayWaitItem {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        items: &'a [Term],
        idx: usize,
        acc: Vec<DogwoodValue>,
    },
    TermArithWaitLeft {
        op: Arith,
        right: &'a Term,
        current_req_idx: usize,
        i: usize,
        env_id: usize,
    },
    TermArithWaitRight {
        op: Arith,
        a: i64,
    },
    TermAggWaitRows {
        kind: &'a Agg,
        for_vars: &'a [String],
    },
    RowsAndWaitLeft {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        r: &'a DogwoodFormula,
    },
    RowsAndLoop {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        r: &'a DogwoodFormula,
        left_rows: Vec<Row>,
        idx: usize,
        acc: Vec<Row>,
    },
    RowsAndWaitRight {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        r: &'a DogwoodFormula,
        left_rows: Vec<Row>,
        idx: usize,
        acc: Vec<Row>,
    },
    RowsOrWaitLeft {
        current_req_idx: usize,
        i: usize,
        env_id: usize,
        r: &'a DogwoodFormula,
    },
    RowsOrWaitRight {
        left_rows: Vec<Row>,
    },
    RowsNotWait,
    RowsFormerlyLoop {
        current_req_idx: usize,
        i: usize,
        w: Window,
        body: &'a DogwoodFormula,
        env_id: usize,
        j: usize,
        acc: Vec<Row>,
    },
    RowsFormerlyWaitBody {
        current_req_idx: usize,
        i: usize,
        w: Window,
        body: &'a DogwoodFormula,
        env_id: usize,
        j: usize,
        acc: Vec<Row>,
    },
    RowsSinceLoop {
        current_req_idx: usize,
        i: usize,
        w: Window,
        l: &'a DogwoodFormula,
        r: &'a DogwoodFormula,
        env_id: usize,
        j: usize,
        acc: Vec<Row>,
    },
    RowsSinceWaitAnchors {
        current_req_idx: usize,
        i: usize,
        w: Window,
        l: &'a DogwoodFormula,
        r: &'a DogwoodFormula,
        env_id: usize,
        next_j: usize,
        cur_j: usize,
        acc: Vec<Row>,
    },
    RowsSinceAnchorLoop {
        current_req_idx: usize,
        i: usize,
        l: &'a DogwoodFormula,
        outer_env_id: usize,
        cur_j: usize,
        anchors: Vec<Row>,
        anchor_idx: usize,
        acc: Vec<Row>,
    },
    RowsSinceCheckKLoop {
        current_req_idx: usize,
        i: usize,
        l: &'a DogwoodFormula,
        row_env_id: usize,
        k: usize,
    },
    RowsSinceWaitK,
    RowsExistsWait {
        var: &'a str,
    },
    RowsCmpEqBindWait {
        name: &'a str,
    },
    RowsCmpWaitLeft {
        op: Cmp,
        right: &'a Term,
        current_req_idx: usize,
        i: usize,
        env_id: usize,
    },
    RowsCmpWaitRight {
        op: Cmp,
        left: Option<DogwoodValue>,
    },
}

fn match_pred_finish<'a>(
    target: MatchPredTarget<'a>,
    binds: Option<Row>,
    envs: &mut Vec<EnvSlot<'a>>,
    frames: &mut Vec<EvalFrame<'a>>,
) -> Option<EvalRet> {
    match target {
        MatchPredTarget::BoolOnly => Some(EvalRet::Bool(binds.is_some())),
        MatchPredTarget::SingleRow => Some(EvalRet::Rows(binds.into_iter().collect())),
        MatchPredTarget::BoolAndDirect {
            rhs,
            env_id,
            current_req_idx,
            i,
        } => {
            if let Some(row) = binds {
                let next_id = if row.is_empty() {
                    env_id
                } else {
                    let next_env = overlay(envs[env_id].as_env(), &row);
                    let id = envs.len();
                    envs.push(EnvSlot::Owned(next_env));
                    id
                };
                frames.push(EvalFrame::EvalBool {
                    current_req_idx,
                    i,
                    env_id: next_id,
                    f: rhs,
                });
                None
            } else {
                Some(EvalRet::Bool(false))
            }
        }
    }
}

fn eval_machine<'a>(
    trace: &'a [DogwoodEvent],
    envs: &mut Vec<EnvSlot<'a>>,
    mut frames: Vec<EvalFrame<'a>>,
    audit: &mut NumericAudit,
) -> EvalRet {
    let mut ret: Option<EvalRet> = None;
    loop {
        match ret.take() {
            None => {
                let Some(frame) = frames.pop() else {
                    unreachable!("eval_machine finished without return value");
                };
                match frame {
                    EvalFrame::EvalTerm {
                        current_req_idx,
                        i,
                        env_id,
                        t,
                    } => match t {
                        Term::Var(x) => {
                            ret = Some(EvalRet::Term(lookup(envs[env_id].as_env(), x).cloned()));
                        }
                        Term::Lit(v) => ret = Some(EvalRet::Term(Some(v.clone()))),
                        Term::Wildcard => ret = Some(EvalRet::Term(None)),
                        Term::ContextField(path) => {
                            ret = Some(EvalRet::Term(
                                trace.get(current_req_idx).and_then(|ev| ev.lookup_context(path)),
                            ));
                        }
                        Term::ScopeField(path) => {
                            ret = Some(EvalRet::Term(
                                trace.get(current_req_idx).and_then(|ev| ev.lookup_scope(path)),
                            ));
                        }
                        Term::Array(items) => {
                            frames.push(EvalFrame::TermArrayLoop {
                                current_req_idx,
                                i,
                                env_id,
                                items,
                                idx: 0,
                                acc: Vec::with_capacity(items.len()),
                            });
                        }
                        Term::Arith { op, left, right } => {
                            frames.push(EvalFrame::TermArithWaitLeft {
                                op: *op,
                                right,
                                current_req_idx,
                                i,
                                env_id,
                            });
                            frames.push(EvalFrame::EvalTerm {
                                current_req_idx,
                                i,
                                env_id,
                                t: left,
                            });
                        }
                        Term::Agg {
                            kind,
                            for_vars,
                            body,
                        } => {
                            let sub_id = if for_vars.is_empty() || envs[env_id].as_env().is_empty()
                            {
                                env_id
                            } else {
                                let sub_env = shed(envs[env_id].as_env(), for_vars);
                                let id = envs.len();
                                envs.push(EnvSlot::Owned(sub_env));
                                id
                            };
                            frames.push(EvalFrame::TermAggWaitRows { kind, for_vars });
                            frames.push(EvalFrame::EvalRows {
                                current_req_idx,
                                i,
                                env_id: sub_id,
                                f: body,
                            });
                        }
                    },
                    EvalFrame::TermArrayLoop {
                        current_req_idx,
                        i,
                        env_id,
                        items,
                        idx,
                        acc,
                    } => {
                        if idx < items.len() {
                            frames.push(EvalFrame::TermArrayWaitItem {
                                current_req_idx,
                                i,
                                env_id,
                                items,
                                idx,
                                acc,
                            });
                            frames.push(EvalFrame::EvalTerm {
                                current_req_idx,
                                i,
                                env_id,
                                t: &items[idx],
                            });
                        } else {
                            ret = Some(EvalRet::Term(Some(DogwoodValue::Array(acc))));
                        }
                    }
                    EvalFrame::MatchPredLoop {
                        current_req_idx,
                        i,
                        env_id,
                        pred,
                        mut arg_idx,
                        mut binds,
                        target,
                    } => {
                        let Some(ev) = trace.get(i) else {
                            ret = match_pred_finish(target, None, envs, &mut frames);
                            continue;
                        };
                        if ev.identity != pred.identity {
                            ret = match_pred_finish(target, None, envs, &mut frames);
                            continue;
                        }
                        enum PredStep<'b> {
                            Done,
                            Aborted,
                            NeedTerm(&'b Term, &'b DogwoodValue),
                        }
                        let mut step = PredStep::Done;
                        while arg_idx < pred.args.len() {
                            let (path, term) = &pred.args[arg_idx];
                            let Some(value) = lookup(&ev.fields, path) else {
                                step = PredStep::Aborted;
                                break;
                            };
                            if value.is_null() {
                                step = PredStep::Aborted;
                                break;
                            }
                            match term {
                                Term::Wildcard => {
                                    arg_idx += 1;
                                }
                                Term::Var(x) => {
                                    let env_ref = envs[env_id].as_env();
                                    if let Some(old) =
                                        lookup(env_ref, x).or_else(|| lookup(&binds, x))
                                    {
                                        if !old.dom_eq(value) {
                                            step = PredStep::Aborted;
                                            break;
                                        }
                                    } else {
                                        binds.push((x.clone(), value.clone()));
                                    }
                                    arg_idx += 1;
                                }
                                other => {
                                    step = PredStep::NeedTerm(other, value);
                                    break;
                                }
                            }
                        }
                        match step {
                            PredStep::NeedTerm(other, value) => {
                                frames.push(EvalFrame::MatchPredLoop {
                                    current_req_idx,
                                    i,
                                    env_id,
                                    pred,
                                    arg_idx: arg_idx + 1,
                                    binds,
                                    target,
                                });
                                frames.push(EvalFrame::MatchPredWaitTerm { expected: value });
                                frames.push(EvalFrame::EvalTerm {
                                    current_req_idx,
                                    i,
                                    env_id,
                                    t: other,
                                });
                            }
                            PredStep::Aborted => {
                                ret = match_pred_finish(target, None, envs, &mut frames);
                            }
                            PredStep::Done => {
                                binds.sort_by(|a, b| a.0.cmp(&b.0));
                                ret = match_pred_finish(target, Some(binds), envs, &mut frames);
                            }
                        }
                    }
                    EvalFrame::EvalBool {
                        current_req_idx,
                        i,
                        env_id,
                        f,
                    } => match f {
                        DogwoodFormula::Predicate(p) => {
                            frames.push(EvalFrame::MatchPredLoop {
                                current_req_idx,
                                i,
                                env_id,
                                pred: p,
                                arg_idx: 0,
                                binds: Vec::new(),
                                target: MatchPredTarget::BoolOnly,
                            });
                        }
                        DogwoodFormula::Tp(x) => {
                            let v = DogwoodValue::Int(i as i64);
                            let ans = lookup(envs[env_id].as_env(), x)
                                .is_none_or(|bound| bound.dom_eq(&v));
                            ret = Some(EvalRet::Bool(ans));
                        }
                        DogwoodFormula::And(l, r) => {
                            if let Some(p) = direct_predicate(l) {
                                frames.push(EvalFrame::MatchPredLoop {
                                    current_req_idx,
                                    i,
                                    env_id,
                                    pred: p,
                                    arg_idx: 0,
                                    binds: Vec::new(),
                                    target: MatchPredTarget::BoolAndDirect {
                                        rhs: r,
                                        env_id,
                                        current_req_idx,
                                        i,
                                    },
                                });
                            } else {
                                frames.push(EvalFrame::BoolAndRight {
                                    current_req_idx,
                                    i,
                                    env_id,
                                    rhs: r,
                                });
                                frames.push(EvalFrame::EvalBool {
                                    current_req_idx,
                                    i,
                                    env_id,
                                    f: l,
                                });
                            }
                        }
                        DogwoodFormula::Or(l, r) => {
                            frames.push(EvalFrame::BoolOrRight {
                                current_req_idx,
                                i,
                                env_id,
                                rhs: r,
                            });
                            frames.push(EvalFrame::EvalBool {
                                current_req_idx,
                                i,
                                env_id,
                                f: l,
                            });
                        }
                        DogwoodFormula::Not(inner) => {
                            frames.push(EvalFrame::BoolNot);
                            frames.push(EvalFrame::EvalBool {
                                current_req_idx,
                                i,
                                env_id,
                                f: inner,
                            });
                        }
                        DogwoodFormula::Formerly(w, body) => {
                            frames.push(EvalFrame::BoolFormerlyLoop {
                                current_req_idx,
                                i,
                                w: *w,
                                body,
                                env_id,
                                next_j: Some(i),
                            });
                        }
                        DogwoodFormula::Previous(w, body) => {
                            if i > 0 && within(trace, i, i - 1, *w, audit) {
                                frames.push(EvalFrame::EvalBool {
                                    current_req_idx,
                                    i: i - 1,
                                    env_id,
                                    f: body,
                                });
                            } else {
                                ret = Some(EvalRet::Bool(false));
                            }
                        }
                        DogwoodFormula::Since(w, l, r) => {
                            frames.push(EvalFrame::BoolSinceLoop {
                                current_req_idx,
                                i,
                                w: *w,
                                l,
                                r,
                                env_id,
                                next_j: Some(i),
                            });
                        }
                        DogwoodFormula::Exists(x, body) => {
                            let sub_id = if envs[env_id].as_env().is_empty() {
                                env_id
                            } else {
                                let sub_env = drop_var(envs[env_id].as_env(), x);
                                let id = envs.len();
                                envs.push(EnvSlot::Owned(sub_env));
                                id
                            };
                            frames.push(EvalFrame::BoolFromNonEmptyRows);
                            frames.push(EvalFrame::EvalRows {
                                current_req_idx,
                                i,
                                env_id: sub_id,
                                f: body,
                            });
                        }
                        DogwoodFormula::Comparison { op, left, right } => {
                            frames.push(EvalFrame::BoolCmpWaitLeft {
                                op: *op,
                                right,
                                current_req_idx,
                                i,
                                env_id,
                            });
                            frames.push(EvalFrame::EvalTerm {
                                current_req_idx,
                                i,
                                env_id,
                                t: left,
                            });
                        }
                    },
                    EvalFrame::BoolFormerlyLoop {
                        current_req_idx,
                        i,
                        w,
                        body,
                        env_id,
                        mut next_j,
                    } => {
                        let mut launched = false;
                        while let Some(j) = next_j {
                            next_j = j.checked_sub(1);
                            if within(trace, i, j, w, audit) {
                                frames.push(EvalFrame::BoolFormerlyLoop {
                                    current_req_idx,
                                    i,
                                    w,
                                    body,
                                    env_id,
                                    next_j,
                                });
                                frames.push(EvalFrame::BoolFormerlyWaitBody);
                                frames.push(EvalFrame::EvalBool {
                                    current_req_idx,
                                    i: j,
                                    env_id,
                                    f: body,
                                });
                                launched = true;
                                break;
                            }
                        }
                        if !launched {
                            ret = Some(EvalRet::Bool(false));
                        }
                    }
                    EvalFrame::BoolSinceLoop {
                        current_req_idx,
                        i,
                        w,
                        l,
                        r,
                        env_id,
                        mut next_j,
                    } => {
                        let mut launched = false;
                        while let Some(j) = next_j {
                            next_j = j.checked_sub(1);
                            if within(trace, i, j, w, audit) {
                                frames.push(EvalFrame::BoolSinceLoop {
                                    current_req_idx,
                                    i,
                                    w,
                                    l,
                                    r,
                                    env_id,
                                    next_j,
                                });
                                frames.push(EvalFrame::BoolSinceWaitR {
                                    current_req_idx,
                                    i,
                                    l,
                                    env_id,
                                    j,
                                });
                                frames.push(EvalFrame::EvalBool {
                                    current_req_idx,
                                    i: j,
                                    env_id,
                                    f: r,
                                });
                                launched = true;
                                break;
                            }
                        }
                        if !launched {
                            ret = Some(EvalRet::Bool(false));
                        }
                    }
                    EvalFrame::BoolSinceCheckKLoop {
                        current_req_idx,
                        i,
                        l,
                        env_id,
                        k,
                    } => {
                        if k <= i {
                            frames.push(EvalFrame::BoolSinceCheckKLoop {
                                current_req_idx,
                                i,
                                l,
                                env_id,
                                k: k + 1,
                            });
                            frames.push(EvalFrame::BoolSinceWaitK);
                            frames.push(EvalFrame::EvalBool {
                                current_req_idx,
                                i: k,
                                env_id,
                                f: l,
                            });
                        } else {
                            let _popped = frames.pop();
                            ret = Some(EvalRet::Bool(true));
                        }
                    }
                    EvalFrame::EvalRows {
                        current_req_idx,
                        i,
                        env_id,
                        f,
                    } => match f {
                        DogwoodFormula::Predicate(p) => {
                            frames.push(EvalFrame::MatchPredLoop {
                                current_req_idx,
                                i,
                                env_id,
                                pred: p,
                                arg_idx: 0,
                                binds: Vec::new(),
                                target: MatchPredTarget::SingleRow,
                            });
                        }
                        DogwoodFormula::Tp(x) => {
                            let v = DogwoodValue::Int(i as i64);
                            let rows = if lookup(envs[env_id].as_env(), x)
                                .is_none_or(|bound| bound.dom_eq(&v))
                            {
                                vec![vec![(x.clone(), v)]]
                            } else {
                                vec![]
                            };
                            ret = Some(EvalRet::Rows(rows));
                        }
                        DogwoodFormula::And(l, r) => {
                            frames.push(EvalFrame::RowsAndWaitLeft {
                                current_req_idx,
                                i,
                                env_id,
                                r,
                            });
                            frames.push(EvalFrame::EvalRows {
                                current_req_idx,
                                i,
                                env_id,
                                f: l,
                            });
                        }
                        DogwoodFormula::Or(l, r) => {
                            frames.push(EvalFrame::RowsOrWaitLeft {
                                current_req_idx,
                                i,
                                env_id,
                                r,
                            });
                            frames.push(EvalFrame::EvalRows {
                                current_req_idx,
                                i,
                                env_id,
                                f: l,
                            });
                        }
                        DogwoodFormula::Not(inner) => {
                            frames.push(EvalFrame::RowsNotWait);
                            frames.push(EvalFrame::EvalBool {
                                current_req_idx,
                                i,
                                env_id,
                                f: inner,
                            });
                        }
                        DogwoodFormula::Formerly(w, body) => {
                            frames.push(EvalFrame::RowsFormerlyLoop {
                                current_req_idx,
                                i,
                                w: *w,
                                body,
                                env_id,
                                j: 0,
                                acc: Vec::new(),
                            });
                        }
                        DogwoodFormula::Previous(w, body) => {
                            if i > 0 && within(trace, i, i - 1, *w, audit) {
                                frames.push(EvalFrame::EvalRows {
                                    current_req_idx,
                                    i: i - 1,
                                    env_id,
                                    f: body,
                                });
                            } else {
                                ret = Some(EvalRet::Rows(vec![]));
                            }
                        }
                        DogwoodFormula::Since(w, l, r) => {
                            frames.push(EvalFrame::RowsSinceLoop {
                                current_req_idx,
                                i,
                                w: *w,
                                l,
                                r,
                                env_id,
                                j: 0,
                                acc: Vec::new(),
                            });
                        }
                        DogwoodFormula::Exists(x, body) => {
                            let sub_id = if envs[env_id].as_env().is_empty() {
                                env_id
                            } else {
                                let sub_env = drop_var(envs[env_id].as_env(), x);
                                let id = envs.len();
                                envs.push(EnvSlot::Owned(sub_env));
                                id
                            };
                            frames.push(EvalFrame::RowsExistsWait { var: x });
                            frames.push(EvalFrame::EvalRows {
                                current_req_idx,
                                i,
                                env_id: sub_id,
                                f: body,
                            });
                        }
                        DogwoodFormula::Comparison { op, left, right } => {
                            if *op == Cmp::Eq {
                                let env_ref = envs[env_id].as_env();
                                let ux = bare_var(left).filter(|x| lookup(env_ref, x).is_none());
                                let uy = bare_var(right).filter(|y| lookup(env_ref, y).is_none());
                                match (ux, uy) {
                                    (Some(name), None) => {
                                        frames.push(EvalFrame::RowsCmpEqBindWait { name });
                                        frames.push(EvalFrame::EvalTerm {
                                            current_req_idx,
                                            i,
                                            env_id,
                                            t: right,
                                        });
                                        continue;
                                    }
                                    (None, Some(name)) => {
                                        frames.push(EvalFrame::RowsCmpEqBindWait { name });
                                        frames.push(EvalFrame::EvalTerm {
                                            current_req_idx,
                                            i,
                                            env_id,
                                            t: left,
                                        });
                                        continue;
                                    }
                                    _ => {}
                                }
                            }
                            frames.push(EvalFrame::RowsCmpWaitLeft {
                                op: *op,
                                right,
                                current_req_idx,
                                i,
                                env_id,
                            });
                            frames.push(EvalFrame::EvalTerm {
                                current_req_idx,
                                i,
                                env_id,
                                t: left,
                            });
                        }
                    },
                    EvalFrame::RowsAndLoop {
                        current_req_idx,
                        i,
                        env_id,
                        r,
                        left_rows,
                        idx,
                        acc,
                    } => {
                        if idx < left_rows.len() {
                            let next_id = if left_rows[idx].is_empty() {
                                env_id
                            } else {
                                let next_env = overlay(envs[env_id].as_env(), &left_rows[idx]);
                                let id = envs.len();
                                envs.push(EnvSlot::Owned(next_env));
                                id
                            };
                            frames.push(EvalFrame::RowsAndWaitRight {
                                current_req_idx,
                                i,
                                env_id,
                                r,
                                left_rows,
                                idx,
                                acc,
                            });
                            frames.push(EvalFrame::EvalRows {
                                current_req_idx,
                                i,
                                env_id: next_id,
                                f: r,
                            });
                        } else {
                            ret = Some(EvalRet::Rows(acc));
                        }
                    }
                    EvalFrame::RowsFormerlyLoop {
                        current_req_idx,
                        i,
                        w,
                        body,
                        env_id,
                        mut j,
                        acc,
                    } => {
                        let mut found = None;
                        while j <= i {
                            let cur_j = j;
                            j += 1;
                            if within(trace, i, cur_j, w, audit) {
                                found = Some(cur_j);
                                break;
                            }
                        }
                        if let Some(cur_j) = found {
                            frames.push(EvalFrame::RowsFormerlyWaitBody {
                                current_req_idx,
                                i,
                                w,
                                body,
                                env_id,
                                j,
                                acc,
                            });
                            frames.push(EvalFrame::EvalRows {
                                current_req_idx,
                                i: cur_j,
                                env_id,
                                f: body,
                            });
                        } else {
                            ret = Some(EvalRet::Rows(distinct_rows(acc)));
                        }
                    }
                    EvalFrame::RowsSinceLoop {
                        current_req_idx,
                        i,
                        w,
                        l,
                        r,
                        env_id,
                        mut j,
                        acc,
                    } => {
                        let mut found = None;
                        while j <= i {
                            let cur_j = j;
                            j += 1;
                            if within(trace, i, cur_j, w, audit) {
                                found = Some(cur_j);
                                break;
                            }
                        }
                        if let Some(cur_j) = found {
                            frames.push(EvalFrame::RowsSinceWaitAnchors {
                                current_req_idx,
                                i,
                                w,
                                l,
                                r,
                                env_id,
                                next_j: j,
                                cur_j,
                                acc,
                            });
                            frames.push(EvalFrame::EvalRows {
                                current_req_idx,
                                i: cur_j,
                                env_id,
                                f: r,
                            });
                        } else {
                            ret = Some(EvalRet::Rows(distinct_rows(acc)));
                        }
                    }
                    EvalFrame::RowsSinceAnchorLoop {
                        current_req_idx,
                        i,
                        l,
                        outer_env_id,
                        cur_j,
                        anchors,
                        anchor_idx,
                        acc,
                    } => {
                        if anchor_idx < anchors.len() {
                            let row_env_id = if anchors[anchor_idx].is_empty() {
                                outer_env_id
                            } else {
                                let next_env =
                                    overlay(envs[outer_env_id].as_env(), &anchors[anchor_idx]);
                                let id = envs.len();
                                envs.push(EnvSlot::Owned(next_env));
                                id
                            };
                            frames.push(EvalFrame::RowsSinceAnchorLoop {
                                current_req_idx,
                                i,
                                l,
                                outer_env_id,
                                cur_j,
                                anchors,
                                anchor_idx,
                                acc,
                            });
                            frames.push(EvalFrame::RowsSinceCheckKLoop {
                                current_req_idx,
                                i,
                                l,
                                row_env_id,
                                k: cur_j + 1,
                            });
                        } else {
                            // Unpack underlying RowsSinceWaitAnchors-style next step by consuming stored continuation.
                            ret = Some(EvalRet::Rows(acc));
                        }
                    }
                    EvalFrame::RowsSinceCheckKLoop {
                        current_req_idx,
                        i,
                        l,
                        row_env_id,
                        k,
                    } => {
                        if k <= i {
                            frames.push(EvalFrame::RowsSinceCheckKLoop {
                                current_req_idx,
                                i,
                                l,
                                row_env_id,
                                k: k + 1,
                            });
                            frames.push(EvalFrame::RowsSinceWaitK);
                            frames.push(EvalFrame::EvalBool {
                                current_req_idx,
                                i: k,
                                env_id: row_env_id,
                                f: l,
                            });
                        } else {
                            ret = Some(EvalRet::Bool(true));
                        }
                    }
                    _ => unreachable!("continuation frame popped with ret == None"),
                }
            }
            Some(val) => {
                let Some(cont) = frames.pop() else {
                    return val;
                };
                match (cont, val) {
                    (EvalFrame::MatchPredWaitTerm { expected }, EvalRet::Term(opt_lit)) => {
                        let matched = opt_lit.as_ref().is_some_and(|lit| lit.dom_eq(expected));
                        if matched {
                            ret = None;
                        } else {
                            let Some(EvalFrame::MatchPredLoop { target, .. }) = frames.pop()
                            else {
                                unreachable!();
                            };
                            ret = match_pred_finish(target, None, envs, &mut frames);
                        }
                    }
                    (
                        EvalFrame::BoolAndRight {
                            current_req_idx,
                            i,
                            env_id,
                            rhs,
                        },
                        EvalRet::Bool(lhs_ok),
                    ) => {
                        if lhs_ok {
                            frames.push(EvalFrame::EvalBool {
                                current_req_idx,
                                i,
                                env_id,
                                f: rhs,
                            });
                        } else {
                            ret = Some(EvalRet::Bool(false));
                        }
                    }
                    (
                        EvalFrame::BoolOrRight {
                            current_req_idx,
                            i,
                            env_id,
                            rhs,
                        },
                        EvalRet::Bool(lhs_ok),
                    ) => {
                        if lhs_ok {
                            ret = Some(EvalRet::Bool(true));
                        } else {
                            frames.push(EvalFrame::EvalBool {
                                current_req_idx,
                                i,
                                env_id,
                                f: rhs,
                            });
                        }
                    }
                    (EvalFrame::BoolNot, EvalRet::Bool(b)) => {
                        ret = Some(EvalRet::Bool(!b));
                    }
                    (EvalFrame::BoolFormerlyWaitBody, EvalRet::Bool(b)) => {
                        if b {
                            let _ = frames.pop(); // drop BoolFormerlyLoop
                            ret = Some(EvalRet::Bool(true));
                        }
                    }
                    (
                        EvalFrame::BoolSinceWaitR {
                            current_req_idx,
                            i,
                            l,
                            env_id,
                            j,
                        },
                        EvalRet::Bool(r_ok),
                    ) => {
                        if r_ok {
                            frames.push(EvalFrame::BoolSinceCheckKLoop {
                                current_req_idx,
                                i,
                                l,
                                env_id,
                                k: j + 1,
                            });
                        }
                    }
                    (EvalFrame::BoolSinceWaitK, EvalRet::Bool(k_ok)) => {
                        if !k_ok {
                            let _ = frames.pop(); // abort BoolSinceCheckKLoop, resume BoolSinceLoop
                        }
                    }
                    (EvalFrame::BoolFromNonEmptyRows, EvalRet::Rows(rows)) => {
                        ret = Some(EvalRet::Bool(!rows.is_empty()));
                    }
                    (
                        EvalFrame::BoolCmpWaitLeft {
                            op,
                            right,
                            current_req_idx,
                            i,
                            env_id,
                        },
                        EvalRet::Term(left),
                    ) => {
                        frames.push(EvalFrame::BoolCmpWaitRight { op, left });
                        frames.push(EvalFrame::EvalTerm {
                            current_req_idx,
                            i,
                            env_id,
                            t: right,
                        });
                    }
                    (EvalFrame::BoolCmpWaitRight { op, left }, EvalRet::Term(right)) => {
                        ret = Some(EvalRet::Bool(eval_comparison(
                            op,
                            left.as_ref(),
                            right.as_ref(),
                        )));
                    }
                    (
                        EvalFrame::TermArrayWaitItem {
                            current_req_idx,
                            i,
                            env_id,
                            items,
                            idx,
                            mut acc,
                        },
                        EvalRet::Term(opt_v),
                    ) => {
                        if let Some(v) = opt_v {
                            acc.push(v);
                            frames.push(EvalFrame::TermArrayLoop {
                                current_req_idx,
                                i,
                                env_id,
                                items,
                                idx: idx + 1,
                                acc,
                            });
                        } else {
                            ret = Some(EvalRet::Term(None));
                        }
                    }
                    (
                        EvalFrame::TermArithWaitLeft {
                            op,
                            right,
                            current_req_idx,
                            i,
                            env_id,
                        },
                        EvalRet::Term(opt_a),
                    ) => {
                        if let Some(a) = opt_a.and_then(|v| v.as_int()) {
                            frames.push(EvalFrame::TermArithWaitRight { op, a });
                            frames.push(EvalFrame::EvalTerm {
                                current_req_idx,
                                i,
                                env_id,
                                t: right,
                            });
                        } else {
                            ret = Some(EvalRet::Term(None));
                        }
                    }
                    (EvalFrame::TermArithWaitRight { op, a }, EvalRet::Term(opt_b)) => {
                        let Some(b) = opt_b.and_then(|v| v.as_int()) else {
                            ret = Some(EvalRet::Term(None));
                            continue;
                        };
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
                        ret = Some(EvalRet::Term(Some(DogwoodValue::Int(arith_saturate_i64(
                            a, b, op_code,
                        )))));
                    }
                    (EvalFrame::TermAggWaitRows { kind, for_vars }, EvalRet::Rows(rows)) => {
                        let proj = project_dedup(for_vars, &rows);
                        let res = match kind {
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
                        };
                        ret = Some(EvalRet::Term(res));
                    }
                    (
                        EvalFrame::RowsAndWaitLeft {
                            current_req_idx,
                            i,
                            env_id,
                            r,
                        },
                        EvalRet::Rows(left_rows),
                    ) => {
                        frames.push(EvalFrame::RowsAndLoop {
                            current_req_idx,
                            i,
                            env_id,
                            r,
                            left_rows,
                            idx: 0,
                            acc: Vec::new(),
                        });
                    }
                    (
                        EvalFrame::RowsAndWaitRight {
                            current_req_idx,
                            i,
                            env_id,
                            r,
                            left_rows,
                            idx,
                            mut acc,
                        },
                        EvalRet::Rows(right_rows),
                    ) => {
                        for b in right_rows {
                            if let Some(joined) = join_rows(&left_rows[idx], &b) {
                                acc.push(joined);
                            }
                        }
                        frames.push(EvalFrame::RowsAndLoop {
                            current_req_idx,
                            i,
                            env_id,
                            r,
                            left_rows,
                            idx: idx + 1,
                            acc,
                        });
                    }
                    (
                        EvalFrame::RowsOrWaitLeft {
                            current_req_idx,
                            i,
                            env_id,
                            r,
                        },
                        EvalRet::Rows(left_rows),
                    ) => {
                        frames.push(EvalFrame::RowsOrWaitRight { left_rows });
                        frames.push(EvalFrame::EvalRows {
                            current_req_idx,
                            i,
                            env_id,
                            f: r,
                        });
                    }
                    (EvalFrame::RowsOrWaitRight { mut left_rows }, EvalRet::Rows(right_rows)) => {
                        left_rows.extend(right_rows);
                        ret = Some(EvalRet::Rows(distinct_rows(left_rows)));
                    }
                    (EvalFrame::RowsNotWait, EvalRet::Bool(b)) => {
                        ret = Some(EvalRet::Rows(if b { vec![] } else { vec![vec![]] }));
                    }
                    (
                        EvalFrame::RowsFormerlyWaitBody {
                            current_req_idx,
                            i,
                            w,
                            body,
                            env_id,
                            j,
                            mut acc,
                        },
                        EvalRet::Rows(body_rows),
                    ) => {
                        acc.extend(body_rows);
                        frames.push(EvalFrame::RowsFormerlyLoop {
                            current_req_idx,
                            i,
                            w,
                            body,
                            env_id,
                            j,
                            acc,
                        });
                    }
                    (
                        EvalFrame::RowsSinceWaitAnchors {
                            current_req_idx,
                            i,
                            w,
                            l,
                            r,
                            env_id,
                            next_j,
                            cur_j,
                            acc,
                        },
                        EvalRet::Rows(anchors),
                    ) => {
                        frames.push(EvalFrame::RowsSinceLoop {
                            current_req_idx,
                            i,
                            w,
                            l,
                            r,
                            env_id,
                            j: next_j,
                            acc: Vec::new(), // replaced when RowsSinceAnchorLoop returns
                        });
                        frames.push(EvalFrame::RowsSinceAnchorLoop {
                            current_req_idx,
                            i,
                            l,
                            outer_env_id: env_id,
                            cur_j,
                            anchors,
                            anchor_idx: 0,
                            acc,
                        });
                    }
                    (
                        EvalFrame::RowsSinceAnchorLoop {
                            current_req_idx,
                            i,
                            l,
                            outer_env_id,
                            cur_j,
                            anchors,
                            anchor_idx,
                            mut acc,
                        },
                        EvalRet::Bool(all_ok),
                    ) => {
                        if all_ok {
                            acc.push(anchors[anchor_idx].clone());
                        }
                        frames.push(EvalFrame::RowsSinceAnchorLoop {
                            current_req_idx,
                            i,
                            l,
                            outer_env_id,
                            cur_j,
                            anchors,
                            anchor_idx: anchor_idx + 1,
                            acc,
                        });
                    }
                    (
                        EvalFrame::RowsSinceLoop {
                            current_req_idx,
                            i,
                            w,
                            l,
                            r,
                            env_id,
                            j,
                            ..
                        },
                        EvalRet::Rows(acc),
                    ) => {
                        frames.push(EvalFrame::RowsSinceLoop {
                            current_req_idx,
                            i,
                            w,
                            l,
                            r,
                            env_id,
                            j,
                            acc,
                        });
                    }
                    (EvalFrame::RowsSinceWaitK, EvalRet::Bool(k_ok)) => {
                        if !k_ok {
                            let _ = frames.pop(); // drop RowsSinceCheckKLoop
                            ret = Some(EvalRet::Bool(false));
                        }
                    }
                    (EvalFrame::RowsExistsWait { var }, EvalRet::Rows(rows)) => {
                        let stripped: Vec<Row> = rows.into_iter().map(|r| drop_var(&r, var)).collect();
                        ret = Some(EvalRet::Rows(distinct_rows(stripped)));
                    }
                    (EvalFrame::RowsCmpEqBindWait { name }, EvalRet::Term(opt_v)) => {
                        let rows = opt_v
                            .map(|v| vec![vec![(name.to_string(), v)]])
                            .unwrap_or_default();
                        ret = Some(EvalRet::Rows(rows));
                    }
                    (
                        EvalFrame::RowsCmpWaitLeft {
                            op,
                            right,
                            current_req_idx,
                            i,
                            env_id,
                        },
                        EvalRet::Term(left),
                    ) => {
                        frames.push(EvalFrame::RowsCmpWaitRight { op, left });
                        frames.push(EvalFrame::EvalTerm {
                            current_req_idx,
                            i,
                            env_id,
                            t: right,
                        });
                    }
                    (EvalFrame::RowsCmpWaitRight { op, left }, EvalRet::Term(right)) => {
                        let rows = if eval_comparison(op, left.as_ref(), right.as_ref()) {
                            vec![vec![]]
                        } else {
                            vec![]
                        };
                        ret = Some(EvalRet::Rows(rows));
                    }
                    _ => unreachable!("mismatched frame / return value in eval_machine"),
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
    let mut envs = vec![EnvSlot::Borrowed(env)];
    match eval_machine(
        trace,
        &mut envs,
        vec![EvalFrame::MatchPredLoop {
            current_req_idx,
            i,
            env_id: 0,
            pred,
            arg_idx: 0,
            binds: Vec::new(),
            target: MatchPredTarget::SingleRow,
        }],
        audit,
    ) {
        EvalRet::Rows(mut rows) => rows.pop(),
        _ => unreachable!(),
    }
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
    let mut envs = vec![EnvSlot::Borrowed(env)];
    match eval_machine(
        trace,
        &mut envs,
        vec![EvalFrame::EvalBool {
            current_req_idx,
            i,
            env_id: 0,
            f,
        }],
        audit,
    ) {
        EvalRet::Bool(b) => b,
        _ => unreachable!(),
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
    let mut envs = vec![EnvSlot::Borrowed(env)];
    match eval_machine(
        trace,
        &mut envs,
        vec![EvalFrame::EvalRows {
            current_req_idx,
            i,
            env_id: 0,
            f,
        }],
        audit,
    ) {
        EvalRet::Rows(rows) => rows,
        _ => unreachable!(),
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

enum FieldPathNode<'a> {
    Term(&'a Term),
    Formula(&'a DogwoodFormula),
}

fn validate_field_paths_iter(mut stack: Vec<FieldPathNode<'_>>) -> Result<(), String> {
    while let Some(node) = stack.pop() {
        match node {
            FieldPathNode::Term(t) => match t {
                Term::Var(_) | Term::Lit(_) | Term::Wildcard => {}
                Term::ContextField(path) => {
                    if path.is_empty() {
                        return Err(
                            "context field path must contain at least one segment".to_string()
                        );
                    }
                }
                Term::ScopeField(path) => {
                    if path.is_empty() {
                        return Err(
                            "scope field path must contain at least one segment".to_string()
                        );
                    }
                }
                Term::Array(items) => {
                    for item in items.iter().rev() {
                        stack.push(FieldPathNode::Term(item));
                    }
                }
                Term::Arith { left, right, .. } => {
                    stack.push(FieldPathNode::Term(right));
                    stack.push(FieldPathNode::Term(left));
                }
                Term::Agg { body, .. } => {
                    stack.push(FieldPathNode::Formula(body));
                }
            },
            FieldPathNode::Formula(f) => match f {
                DogwoodFormula::Predicate(p) => {
                    for (_, term) in p.args.iter().rev() {
                        stack.push(FieldPathNode::Term(term));
                    }
                }
                DogwoodFormula::Tp(_) => {}
                DogwoodFormula::And(l, r)
                | DogwoodFormula::Or(l, r)
                | DogwoodFormula::Since(_, l, r) => {
                    stack.push(FieldPathNode::Formula(r));
                    stack.push(FieldPathNode::Formula(l));
                }
                DogwoodFormula::Not(inner)
                | DogwoodFormula::Formerly(_, inner)
                | DogwoodFormula::Previous(_, inner)
                | DogwoodFormula::Exists(_, inner) => {
                    stack.push(FieldPathNode::Formula(inner));
                }
                DogwoodFormula::Comparison { left, right, .. } => {
                    stack.push(FieldPathNode::Term(right));
                    stack.push(FieldPathNode::Term(left));
                }
            },
        }
    }
    Ok(())
}

/// Validate recursively (via explicit heap work stack) that every `ContextField`
/// and `ScopeField` path inside `term` has at least one segment (`[""]` allowed, `[]` rejected).
pub fn validate_term_field_paths(term: &Term) -> Result<(), String> {
    validate_field_paths_iter(vec![FieldPathNode::Term(term)])
}

/// Validate recursively (via explicit heap work stack) that every `ContextField`
/// and `ScopeField` path inside `formula` has at least one segment (`[""]` allowed, `[]` rejected).
pub fn validate_formula_field_paths(formula: &DogwoodFormula) -> Result<(), String> {
    validate_field_paths_iter(vec![FieldPathNode::Formula(formula)])
}
