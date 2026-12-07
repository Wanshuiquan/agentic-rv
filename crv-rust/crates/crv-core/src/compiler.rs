//! Trace-independent RQC compiler (`compile_lra`) and runtime evaluator (`eval_plan`).
//!
//! Extracted 1-to-1 from `crv-lean/CrvBlock3/{SymbolicNested,CompilerChecks,
//! CompiledRuntime,ParametricAtoms,ParametricMatrix,CompilerSoundness}.lean`.

use vstd::prelude::*;

use crate::formula::{ArithAtom, CoreFormula, Poly, VarId};
use crate::interval::Interval;
use crate::num::ExactRat;
use crate::rqc::{BoolLRA, CmpOp, LinearAtom1D, RqcTierUsed, tiered_decide_1};
use crate::trace::IndexedTrace;

/// Executable constant-coefficient affine expression over `VarId` (`ConstAffineExpr`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstAffineExpr {
    Const(ExactRat),
    Var(VarId),
    Add(Box<ConstAffineExpr>, Box<ConstAffineExpr>),
    Sub(Box<ConstAffineExpr>, Box<ConstAffineExpr>),
    Smul(ExactRat, Box<ConstAffineExpr>),
}

impl ConstAffineExpr {
    fn add_s(a: Self, b: Self) -> Self {
        match (a, b) {
            (ConstAffineExpr::Const(x), ConstAffineExpr::Const(y)) => {
                ConstAffineExpr::Const(x.add(&y))
            }
            (ConstAffineExpr::Const(x), e) if x.is_zero() => e,
            (e, ConstAffineExpr::Const(y)) if y.is_zero() => e,
            (a, b) => ConstAffineExpr::Add(Box::new(a), Box::new(b)),
        }
    }

    fn sub_s(a: Self, b: Self) -> Self {
        match (a, b) {
            (ConstAffineExpr::Const(x), ConstAffineExpr::Const(y)) => {
                ConstAffineExpr::Const(x.sub(&y))
            }
            (e, ConstAffineExpr::Const(y)) if y.is_zero() => e,
            (ConstAffineExpr::Const(x), b) if x.is_zero() => {
                Self::smul_s(ExactRat::from_i64(-1), b)
            }
            (a, b) => ConstAffineExpr::Sub(Box::new(a), Box::new(b)),
        }
    }

    fn smul_s(q: ExactRat, a: Self) -> Self {
        if q.is_zero() {
            return ConstAffineExpr::Const(ExactRat::zero());
        }
        if q.eq_rat(&ExactRat::one()) {
            return a;
        }
        match a {
            ConstAffineExpr::Const(x) => ConstAffineExpr::Const(q.mul(&x)),
            ConstAffineExpr::Smul(d, inner) => Self::smul_s(q.mul(&d), *inner),
            other => ConstAffineExpr::Smul(q, Box::new(other)),
        }
    }

    /// Evaluates strictly ground expressions; returns `None` if any `Var(_)` occurs.
    pub fn try_eval_const(&self) -> Option<ExactRat> {
        match self {
            ConstAffineExpr::Const(q) => Some(q.clone()),
            ConstAffineExpr::Var(_) => None,
            ConstAffineExpr::Add(a, b) => Some(a.try_eval_const()?.add(&b.try_eval_const()?)),
            ConstAffineExpr::Sub(a, b) => Some(a.try_eval_const()?.sub(&b.try_eval_const()?)),
            ConstAffineExpr::Smul(q, a) => {
                if q.is_zero() {
                    Some(ExactRat::zero())
                } else {
                    Some(q.mul(&a.try_eval_const()?))
                }
            }
        }
    }

    pub fn from_poly(p: &Poly) -> Option<Self> {
        match p {
            Poly::Const(q) => Some(ConstAffineExpr::Const(q.clone())),
            Poly::Var(v) => Some(ConstAffineExpr::Var(*v)),
            Poly::Add(a, b) => Some(Self::add_s(Self::from_poly(a)?, Self::from_poly(b)?)),
            Poly::Sub(a, b) => Some(Self::sub_s(Self::from_poly(a)?, Self::from_poly(b)?)),
            Poly::Mul(a, b) => {
                if let Some(q) = a.poly_constant() {
                    Some(Self::smul_s(q, Self::from_poly(b)?))
                } else if let Some(q) = b.poly_constant() {
                    Some(Self::smul_s(q, Self::from_poly(a)?))
                } else {
                    None
                }
            }
        }
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> ExactRat {
        match self {
            ConstAffineExpr::Const(q) => q.clone(),
            ConstAffineExpr::Var(v) => env.get(*v).cloned().unwrap_or_else(ExactRat::zero),
            ConstAffineExpr::Add(a, b) => a.eval_rat(env).add(&b.eval_rat(env)),
            ConstAffineExpr::Sub(a, b) => a.eval_rat(env).sub(&b.eval_rat(env)),
            ConstAffineExpr::Smul(q, a) => q.mul(&a.eval_rat(env)),
        }
    }

    /// Substitute variable `0` with `z` and shift variables `k + 1 -> k` (`ConstAffineExpr.subst`).
    pub fn subst_zero(&self, z: &ConstAffineExpr) -> Self {
        match self {
            ConstAffineExpr::Const(q) => ConstAffineExpr::Const(q.clone()),
            ConstAffineExpr::Var(0) => z.clone(),
            ConstAffineExpr::Var(k) => ConstAffineExpr::Var(*k - 1),
            ConstAffineExpr::Add(a, b) => Self::add_s(a.subst_zero(z), b.subst_zero(z)),
            ConstAffineExpr::Sub(a, b) => Self::sub_s(a.subst_zero(z), b.subst_zero(z)),
            ConstAffineExpr::Smul(q, a) => Self::smul_s(q.clone(), a.subst_zero(z)),
        }
    }

    /// Split variable `0` out as `(coeff_of_0, rest_shifted_down)` (`QFLinearFormula.split`).
    pub fn split_zero(&self) -> (ExactRat, ConstAffineExpr) {
        match self {
            ConstAffineExpr::Const(q) => (ExactRat::zero(), ConstAffineExpr::Const(q.clone())),
            ConstAffineExpr::Var(0) => (ExactRat::one(), ConstAffineExpr::Const(ExactRat::zero())),
            ConstAffineExpr::Var(k) => (ExactRat::zero(), ConstAffineExpr::Var(*k - 1)),
            ConstAffineExpr::Add(a, b) => {
                let (ca, ra) = a.split_zero();
                let (cb, rb) = b.split_zero();
                (ca.add(&cb), Self::add_s(ra, rb))
            }
            ConstAffineExpr::Sub(a, b) => {
                let (ca, ra) = a.split_zero();
                let (cb, rb) = b.split_zero();
                (ca.sub(&cb), Self::sub_s(ra, rb))
            }
            ConstAffineExpr::Smul(q, a) => {
                let (c, r) = a.split_zero();
                (q.mul(&c), Self::smul_s(q.clone(), r))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstAffineAtom {
    pub op: CmpOp,
    pub lhs: ConstAffineExpr,
    pub rhs: ConstAffineExpr,
}

fn cmp_op_neg(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::Ne,
        CmpOp::Ne => CmpOp::Eq,
        CmpOp::Lt => CmpOp::Ge,
        CmpOp::Le => CmpOp::Gt,
        CmpOp::Gt => CmpOp::Le,
        CmpOp::Ge => CmpOp::Lt,
    }
}

impl ConstAffineAtom {
    pub fn from_arith_atom(a: &ArithAtom) -> Option<Self> {
        Some(Self {
            op: a.op,
            lhs: ConstAffineExpr::from_poly(&a.lhs)?,
            rhs: ConstAffineExpr::from_poly(&a.rhs)?,
        })
    }

    pub fn try_eval_const(&self) -> Option<bool> {
        Some(
            self.op
                .eval_rat(&self.lhs.try_eval_const()?, &self.rhs.try_eval_const()?),
        )
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> bool {
        self.op
            .eval_rat(&self.lhs.eval_rat(env), &self.rhs.eval_rat(env))
    }

    pub fn subst_zero(&self, z: &ConstAffineExpr) -> Self {
        Self {
            op: self.op,
            lhs: self.lhs.subst_zero(z),
            rhs: self.rhs.subst_zero(z),
        }
    }

    pub fn boundary(&self) -> Option<ConstAffineExpr> {
        let (ax, rx) = self.lhs.split_zero();
        let (ay, ry) = self.rhs.split_zero();
        let coeff = ax.sub(&ay);
        if coeff.is_zero() {
            None
        } else {
            let inv = ExactRat::one().div_checked(&coeff)?;
            Some(ConstAffineExpr::smul_s(inv, ConstAffineExpr::sub_s(ry, rx)))
        }
    }

    pub fn linearize(&self, outer_env: &[ExactRat]) -> LinearAtom1D {
        let (ax, rx) = self.lhs.split_zero();
        let (ay, ry) = self.rhs.split_zero();
        LinearAtom1D {
            a: ax.sub(&ay),
            b: ry.eval_rat(outer_env).sub(&rx.eval_rat(outer_env)),
            op: self.op,
        }
    }
}

/// Quantifier-free linear Boolean formula (`QFLinearFormula`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QFLinearFormula {
    Atom(ConstAffineAtom),
    Neg(Box<QFLinearFormula>),
    Conj(Box<QFLinearFormula>, Box<QFLinearFormula>),
    Disj(Box<QFLinearFormula>, Box<QFLinearFormula>),
}

fn qf_neg(p: QFLinearFormula) -> QFLinearFormula {
    match p.as_const_bool() {
        Some(b) => QFLinearFormula::from_bool(!b),
        None => match p {
            QFLinearFormula::Neg(inner) => *inner,
            other => QFLinearFormula::Neg(Box::new(other)),
        },
    }
}

fn qf_conj(p: QFLinearFormula, q: QFLinearFormula) -> QFLinearFormula {
    match p.as_const_bool() {
        Some(false) => return QFLinearFormula::falsum(),
        Some(true) => {
            return match q.as_const_bool() {
                Some(b) => QFLinearFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.as_const_bool() {
        Some(false) => QFLinearFormula::falsum(),
        Some(true) => p,
        None => QFLinearFormula::Conj(Box::new(p), Box::new(q)),
    }
}

fn qf_disj(p: QFLinearFormula, q: QFLinearFormula) -> QFLinearFormula {
    match p.as_const_bool() {
        Some(true) => return QFLinearFormula::verum(),
        Some(false) => {
            return match q.as_const_bool() {
                Some(b) => QFLinearFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.as_const_bool() {
        Some(true) => QFLinearFormula::verum(),
        Some(false) => p,
        None => QFLinearFormula::Disj(Box::new(p), Box::new(q)),
    }
}

fn reduce_balanced<T, F>(mut items: Vec<T>, combine: F) -> T
where
    F: Fn(T, T) -> T,
{
    while items.len() > 1 {
        let mut next = Vec::with_capacity(items.len().div_ceil(2));
        let mut it = items.into_iter();
        while let Some(a) = it.next() {
            if let Some(b) = it.next() {
                next.push(combine(a, b));
            } else {
                next.push(a);
            }
        }
        items = next;
    }
    items.pop().expect("non-empty items")
}

#[derive(Debug, Clone)]
enum LraNormNNF {
    Const(bool),
    Free(ConstAffineAtom),
    Unit {
        op: CmpOp,
        bound: ConstAffineExpr,
    },
    Conj {
        lhs: Box<LraNormNNF>,
        rhs: Box<LraNormNNF>,
        has_unit: bool,
    },
    Disj {
        lhs: Box<LraNormNNF>,
        rhs: Box<LraNormNNF>,
        has_unit: bool,
    },
}

impl LraNormNNF {
    fn has_unit(&self) -> bool {
        match self {
            LraNormNNF::Const(_) | LraNormNNF::Free(_) => false,
            LraNormNNF::Unit { .. } => true,
            LraNormNNF::Conj { has_unit, .. } | LraNormNNF::Disj { has_unit, .. } => *has_unit,
        }
    }

    fn conj(lhs: Self, rhs: Self) -> Self {
        match (lhs, rhs) {
            (LraNormNNF::Const(false), _) | (_, LraNormNNF::Const(false)) => {
                LraNormNNF::Const(false)
            }
            (LraNormNNF::Const(true), q) | (q, LraNormNNF::Const(true)) => q,
            (l, r) => {
                let has_unit = l.has_unit() || r.has_unit();
                LraNormNNF::Conj {
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    has_unit,
                }
            }
        }
    }

    fn disj(lhs: Self, rhs: Self) -> Self {
        match (lhs, rhs) {
            (LraNormNNF::Const(true), _) | (_, LraNormNNF::Const(true)) => LraNormNNF::Const(true),
            (LraNormNNF::Const(false), q) | (q, LraNormNNF::Const(false)) => q,
            (l, r) => {
                let has_unit = l.has_unit() || r.has_unit();
                LraNormNNF::Disj {
                    lhs: Box::new(l),
                    rhs: Box::new(r),
                    has_unit,
                }
            }
        }
    }

    fn norm_atom(pos: bool, a: &ConstAffineAtom) -> Self {
        let eff_op = if pos { a.op } else { cmp_op_neg(a.op) };
        let (ax, rx) = a.lhs.split_zero();
        let (ay, ry) = a.rhs.split_zero();
        let coeff = ax.sub(&ay);
        if coeff.is_zero() {
            let fa = ConstAffineAtom {
                op: eff_op,
                lhs: rx,
                rhs: ry,
            };
            if let Some(b) = fa.try_eval_const() {
                LraNormNNF::Const(b)
            } else {
                LraNormNNF::Free(fa)
            }
        } else {
            let theta = if coeff.is_positive() {
                eff_op
            } else {
                eff_op.rev()
            };
            let inv = ExactRat::one()
                .div_checked(&coeff)
                .expect("non-zero coefficient has exact reciprocal");
            let bound = ConstAffineExpr::smul_s(inv, ConstAffineExpr::sub_s(ry, rx));
            LraNormNNF::Unit { op: theta, bound }
        }
    }

    fn from_qf(f: &QFLinearFormula, pos: bool) -> Self {
        match f {
            QFLinearFormula::Atom(a) => Self::norm_atom(pos, a),
            QFLinearFormula::Neg(p) => Self::from_qf(p, !pos),
            QFLinearFormula::Conj(p, q) => {
                if pos {
                    Self::conj(Self::from_qf(p, true), Self::from_qf(q, true))
                } else {
                    Self::disj(Self::from_qf(p, false), Self::from_qf(q, false))
                }
            }
            QFLinearFormula::Disj(p, q) => {
                if pos {
                    Self::disj(Self::from_qf(p, true), Self::from_qf(q, true))
                } else {
                    Self::conj(Self::from_qf(p, false), Self::from_qf(q, false))
                }
            }
        }
    }

    fn to_free_qf(&self) -> QFLinearFormula {
        match self {
            LraNormNNF::Const(b) => QFLinearFormula::from_bool(*b),
            LraNormNNF::Free(a) => QFLinearFormula::Atom(a.clone()),
            LraNormNNF::Conj { lhs, rhs, .. } => qf_conj(lhs.to_free_qf(), rhs.to_free_qf()),
            LraNormNNF::Disj { lhs, rhs, .. } => qf_disj(lhs.to_free_qf(), rhs.to_free_qf()),
            LraNormNNF::Unit { .. } => unreachable!("to_free_qf called on Unit node"),
        }
    }

    fn collect_conj_spine(self, out: &mut Vec<LraNormNNF>) {
        match self {
            LraNormNNF::Conj { lhs, rhs, .. } => {
                lhs.collect_conj_spine(out);
                rhs.collect_conj_spine(out);
            }
            other => out.push(other),
        }
    }

    /// Collect deduplicated `(exact, after)` lower-obstacle virtual terms separately by tag.
    fn collect_candidates(
        &self,
        exact_out: &mut Vec<ConstAffineExpr>,
        after_out: &mut Vec<ConstAffineExpr>,
    ) {
        match self {
            LraNormNNF::Const(_) | LraNormNNF::Free(_) => {}
            LraNormNNF::Unit { op, bound } => match op {
                CmpOp::Eq | CmpOp::Ge => {
                    if !exact_out.contains(bound) {
                        exact_out.push(bound.clone());
                    }
                }
                CmpOp::Gt | CmpOp::Ne => {
                    if !after_out.contains(bound) {
                        after_out.push(bound.clone());
                    }
                }
                CmpOp::Lt | CmpOp::Le => {}
            },
            LraNormNNF::Conj { lhs, rhs, .. } | LraNormNNF::Disj { lhs, rhs, .. } => {
                lhs.collect_candidates(exact_out, after_out);
                rhs.collect_candidates(exact_out, after_out);
            }
        }
    }

    fn vsubst_neg_inf(&self) -> QFLinearFormula {
        match self {
            LraNormNNF::Const(b) => QFLinearFormula::from_bool(*b),
            LraNormNNF::Free(a) => QFLinearFormula::Atom(a.clone()),
            LraNormNNF::Unit { op, .. } => match op {
                CmpOp::Lt | CmpOp::Le | CmpOp::Ne => QFLinearFormula::verum(),
                CmpOp::Gt | CmpOp::Ge | CmpOp::Eq => QFLinearFormula::falsum(),
            },
            LraNormNNF::Conj { lhs, rhs, .. } => {
                let lp = lhs.vsubst_neg_inf();
                if lp.as_const_bool() == Some(false) {
                    QFLinearFormula::falsum()
                } else {
                    qf_conj(lp, rhs.vsubst_neg_inf())
                }
            }
            LraNormNNF::Disj { lhs, rhs, .. } => {
                let lp = lhs.vsubst_neg_inf();
                if lp.as_const_bool() == Some(true) {
                    QFLinearFormula::verum()
                } else {
                    qf_disj(lp, rhs.vsubst_neg_inf())
                }
            }
        }
    }

    fn vsubst_exact(&self, b: &ConstAffineExpr) -> QFLinearFormula {
        match self {
            LraNormNNF::Const(v) => QFLinearFormula::from_bool(*v),
            LraNormNNF::Free(a) => QFLinearFormula::Atom(a.clone()),
            LraNormNNF::Unit { op, bound } => {
                let a = ConstAffineAtom {
                    op: *op,
                    lhs: b.clone(),
                    rhs: bound.clone(),
                };
                if let Some(res) = a.try_eval_const() {
                    QFLinearFormula::from_bool(res)
                } else {
                    QFLinearFormula::Atom(a)
                }
            }
            LraNormNNF::Conj { lhs, rhs, .. } => {
                let lp = lhs.vsubst_exact(b);
                if lp.as_const_bool() == Some(false) {
                    QFLinearFormula::falsum()
                } else {
                    qf_conj(lp, rhs.vsubst_exact(b))
                }
            }
            LraNormNNF::Disj { lhs, rhs, .. } => {
                let lp = lhs.vsubst_exact(b);
                if lp.as_const_bool() == Some(true) {
                    QFLinearFormula::verum()
                } else {
                    qf_disj(lp, rhs.vsubst_exact(b))
                }
            }
        }
    }

    fn vsubst_after(&self, b: &ConstAffineExpr) -> QFLinearFormula {
        match self {
            LraNormNNF::Const(v) => QFLinearFormula::from_bool(*v),
            LraNormNNF::Free(a) => QFLinearFormula::Atom(a.clone()),
            LraNormNNF::Unit { op, bound } => match op {
                CmpOp::Eq => QFLinearFormula::falsum(),
                CmpOp::Ne => QFLinearFormula::verum(),
                CmpOp::Lt | CmpOp::Le => {
                    let a = ConstAffineAtom {
                        op: CmpOp::Lt,
                        lhs: b.clone(),
                        rhs: bound.clone(),
                    };
                    if let Some(res) = a.try_eval_const() {
                        QFLinearFormula::from_bool(res)
                    } else {
                        QFLinearFormula::Atom(a)
                    }
                }
                CmpOp::Gt | CmpOp::Ge => {
                    let a = ConstAffineAtom {
                        op: CmpOp::Ge,
                        lhs: b.clone(),
                        rhs: bound.clone(),
                    };
                    if let Some(res) = a.try_eval_const() {
                        QFLinearFormula::from_bool(res)
                    } else {
                        QFLinearFormula::Atom(a)
                    }
                }
            },
            LraNormNNF::Conj { lhs, rhs, .. } => {
                let lp = lhs.vsubst_after(b);
                if lp.as_const_bool() == Some(false) {
                    QFLinearFormula::falsum()
                } else {
                    qf_conj(lp, rhs.vsubst_after(b))
                }
            }
            LraNormNNF::Disj { lhs, rhs, .. } => {
                let lp = lhs.vsubst_after(b);
                if lp.as_const_bool() == Some(true) {
                    QFLinearFormula::verum()
                } else {
                    qf_disj(lp, rhs.vsubst_after(b))
                }
            }
        }
    }
}

fn elim_lra_core(core: &LraNormNNF) -> QFLinearFormula {
    if !core.has_unit() {
        return core.to_free_qf();
    }
    let mut exact_terms = Vec::new();
    let mut after_terms = Vec::new();
    core.collect_candidates(&mut exact_terms, &mut after_terms);

    let mut disjuncts = Vec::with_capacity(1 + exact_terms.len() + after_terms.len());
    let neg_inf_res = core.vsubst_neg_inf();
    match neg_inf_res.as_const_bool() {
        Some(true) => return QFLinearFormula::verum(),
        Some(false) => {}
        None => disjuncts.push(neg_inf_res),
    }
    for t in &exact_terms {
        let sub = core.vsubst_exact(t);
        match sub.as_const_bool() {
            Some(true) => return QFLinearFormula::verum(),
            Some(false) => {}
            None => disjuncts.push(sub),
        }
    }
    for t in &after_terms {
        let sub = core.vsubst_after(t);
        match sub.as_const_bool() {
            Some(true) => return QFLinearFormula::verum(),
            Some(false) => {}
            None => disjuncts.push(sub),
        }
    }
    or_all(disjuncts)
}

fn elim_lra_norm(node: LraNormNNF) -> QFLinearFormula {
    match node {
        LraNormNNF::Const(b) => QFLinearFormula::from_bool(b),
        LraNormNNF::Free(a) => QFLinearFormula::Atom(a),
        LraNormNNF::Disj { lhs, rhs, .. } => {
            let ep = elim_lra_norm(*lhs);
            if ep.as_const_bool() == Some(true) {
                return QFLinearFormula::verum();
            }
            qf_disj(ep, elim_lra_norm(*rhs))
        }
        LraNormNNF::Conj { .. } => {
            let mut factors = Vec::new();
            node.collect_conj_spine(&mut factors);
            let mut free_qfs = Vec::new();
            let mut dep_factors = Vec::new();
            for f in factors {
                if !f.has_unit() {
                    let qf = f.to_free_qf();
                    match qf.as_const_bool() {
                        Some(false) => return QFLinearFormula::falsum(),
                        Some(true) => {}
                        None => free_qfs.push(qf),
                    }
                } else {
                    dep_factors.push(f);
                }
            }
            let free_guard = and_all(free_qfs);
            if free_guard.as_const_bool() == Some(false) {
                return QFLinearFormula::falsum();
            }
            if dep_factors.is_empty() {
                return free_guard;
            }
            let dep_elim = if dep_factors.len() == 1 {
                let only = dep_factors.pop().unwrap();
                match only {
                    d @ LraNormNNF::Disj { .. } => elim_lra_norm(d),
                    other => elim_lra_core(&other),
                }
            } else {
                let core = reduce_balanced(dep_factors, LraNormNNF::conj);
                elim_lra_core(&core)
            };
            qf_conj(free_guard, dep_elim)
        }
        unit @ LraNormNNF::Unit { .. } => elim_lra_core(&unit),
    }
}

impl QFLinearFormula {
    pub fn verum() -> Self {
        QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Const(ExactRat::zero()),
            rhs: ConstAffineExpr::Const(ExactRat::zero()),
        })
    }

    pub fn falsum() -> Self {
        QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Const(ExactRat::zero()),
            rhs: ConstAffineExpr::Const(ExactRat::one()),
        })
    }

    fn from_bool(b: bool) -> Self {
        if b {
            Self::verum()
        } else {
            Self::falsum()
        }
    }

    pub fn as_const_bool(&self) -> Option<bool> {
        match self {
            QFLinearFormula::Atom(a) => a.try_eval_const(),
            QFLinearFormula::Neg(p) => Some(!p.as_const_bool()?),
            QFLinearFormula::Conj(p, q) => match p.as_const_bool() {
                Some(false) => Some(false),
                Some(true) => q.as_const_bool(),
                None => match q.as_const_bool() {
                    Some(false) => Some(false),
                    _ => None,
                },
            },
            QFLinearFormula::Disj(p, q) => match p.as_const_bool() {
                Some(true) => Some(true),
                Some(false) => q.as_const_bool(),
                None => match q.as_const_bool() {
                    Some(true) => Some(true),
                    _ => None,
                },
            },
        }
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> bool {
        match self {
            QFLinearFormula::Atom(a) => a.eval_rat(env),
            QFLinearFormula::Neg(p) => !p.eval_rat(env),
            QFLinearFormula::Conj(p, q) => p.eval_rat(env) && q.eval_rat(env),
            QFLinearFormula::Disj(p, q) => p.eval_rat(env) || q.eval_rat(env),
        }
    }

    pub fn subst_zero(&self, z: &ConstAffineExpr) -> Self {
        match self {
            QFLinearFormula::Atom(a) => {
                let s = a.subst_zero(z);
                if let Some(b) = s.try_eval_const() {
                    QFLinearFormula::from_bool(b)
                } else {
                    QFLinearFormula::Atom(s)
                }
            }
            QFLinearFormula::Neg(p) => qf_neg(p.subst_zero(z)),
            QFLinearFormula::Conj(p, q) => {
                let ps = p.subst_zero(z);
                if ps.as_const_bool() == Some(false) {
                    QFLinearFormula::falsum()
                } else {
                    qf_conj(ps, q.subst_zero(z))
                }
            }
            QFLinearFormula::Disj(p, q) => {
                let ps = p.subst_zero(z);
                if ps.as_const_bool() == Some(true) {
                    QFLinearFormula::verum()
                } else {
                    qf_disj(ps, q.subst_zero(z))
                }
            }
        }
    }

    pub fn boundaries(&self) -> Vec<ConstAffineExpr> {
        let mut out = Vec::new();
        self.collect_boundaries(&mut out);
        out
    }

    fn collect_boundaries(&self, out: &mut Vec<ConstAffineExpr>) {
        match self {
            QFLinearFormula::Atom(a) => {
                if let Some(b) = a.boundary() {
                    if !out.contains(&b) {
                        out.push(b);
                    }
                }
            }
            QFLinearFormula::Neg(p) => p.collect_boundaries(out),
            QFLinearFormula::Conj(p, q) | QFLinearFormula::Disj(p, q) => {
                p.collect_boundaries(out);
                q.collect_boundaries(out);
            }
        }
    }

    /// Symbolic quantifier elimination of variable `0` (`CRV.QFLinearFormula.symbolicElim1`)
    /// using One-Sided NNF Loos–Weispfenning Virtual Substitution (`-∞`, `exact(b)`, `after(b)`),
    /// current-binder conjunction spine factoring, and balanced boolean reduction (zero midpoints).
    pub fn symbolic_elim_1(&self) -> Self {
        elim_lra_norm(LraNormNNF::from_qf(self, true))
    }

    /// Eliminate `n` nested real existential quantifiers (`CRV.QFLinearFormula.symbolicElimMany`).
    pub fn symbolic_elim_many(&self, n: usize) -> Self {
        let mut cur = self.clone();
        for _ in 0..n {
            cur = cur.symbolic_elim_1();
        }
        cur
    }

    pub fn linearize(&self, outer_env: &[ExactRat]) -> BoolLRA {
        match self {
            QFLinearFormula::Atom(a) => BoolLRA::Atom(a.linearize(outer_env)),
            QFLinearFormula::Neg(p) => BoolLRA::Neg(Box::new(p.linearize(outer_env))),
            QFLinearFormula::Conj(p, q) => BoolLRA::Conj(
                Box::new(p.linearize(outer_env)),
                Box::new(q.linearize(outer_env)),
            ),
            QFLinearFormula::Disj(p, q) => BoolLRA::Disj(
                Box::new(p.linearize(outer_env)),
                Box::new(q.linearize(outer_env)),
            ),
        }
    }
}

pub fn or_all<I: IntoIterator<Item = QFLinearFormula>>(it: I) -> QFLinearFormula {
    let mut items = Vec::new();
    for f in it {
        match f.as_const_bool() {
            Some(true) => return QFLinearFormula::verum(),
            Some(false) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFLinearFormula::falsum()
    } else {
        reduce_balanced(items, qf_disj)
    }
}

pub fn and_all<I: IntoIterator<Item = QFLinearFormula>>(it: I) -> QFLinearFormula {
    let mut items = Vec::new();
    for f in it {
        match f.as_const_bool() {
            Some(false) => return QFLinearFormula::falsum(),
            Some(true) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFLinearFormula::verum()
    } else {
        reduce_balanced(items, qf_conj)
    }
}

/// Parametric atom linear in variable `0` after outer variables are instantiated (`ParametricAtom`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParametricAtom {
    pub slope: Option<Poly>,
    pub bound: Poly,
    pub op: CmpOp,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParamSplit {
    slope: Option<Poly>,
    intercept: Poly,
}

impl ParamSplit {
    fn decompose(p: &Poly) -> Option<Self> {
        match p {
            Poly::Var(0) => Some(ParamSplit {
                slope: Some(Poly::Const(ExactRat::one())),
                intercept: Poly::Const(ExactRat::zero()),
            }),
            Poly::Var(k) => Some(ParamSplit {
                slope: None,
                intercept: Poly::Var(*k - 1),
            }),
            Poly::Const(q) => Some(ParamSplit {
                slope: None,
                intercept: Poly::Const(q.clone()),
            }),
            Poly::Add(a, b) => {
                let sa = Self::decompose(a)?;
                let sb = Self::decompose(b)?;
                let slope = match (sa.slope, sb.slope) {
                    (None, s) | (s, None) => s,
                    (Some(p), Some(q)) => Some(Poly::Add(Box::new(p), Box::new(q))),
                };
                Some(ParamSplit {
                    slope,
                    intercept: Poly::Add(Box::new(sa.intercept), Box::new(sb.intercept)),
                })
            }
            Poly::Sub(a, b) => {
                let sa = Self::decompose(a)?;
                let sb = Self::decompose(b)?;
                let slope = match (sa.slope, sb.slope) {
                    (None, None) => None,
                    (Some(p), None) => Some(p),
                    (None, Some(q)) => Some(Poly::Sub(
                        Box::new(Poly::Const(ExactRat::zero())),
                        Box::new(q),
                    )),
                    (Some(p), Some(q)) => Some(Poly::Sub(Box::new(p), Box::new(q))),
                };
                Some(ParamSplit {
                    slope,
                    intercept: Poly::Sub(Box::new(sa.intercept), Box::new(sb.intercept)),
                })
            }
            Poly::Mul(a, b) => {
                let sa = Self::decompose(a)?;
                let sb = Self::decompose(b)?;
                match (sa.slope, sb.slope) {
                    (Some(_), Some(_)) => None,
                    (None, Some(qb)) => Some(ParamSplit {
                        slope: Some(Poly::Mul(
                            Box::new(sa.intercept.clone()),
                            Box::new(qb),
                        )),
                        intercept: Poly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                    }),
                    (None, None) => Some(ParamSplit {
                        slope: None,
                        intercept: Poly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                    }),
                    (Some(qa), None) => Some(ParamSplit {
                        slope: Some(Poly::Mul(
                            Box::new(sb.intercept.clone()),
                            Box::new(qa),
                        )),
                        intercept: Poly::Mul(Box::new(sb.intercept), Box::new(sa.intercept)),
                    }),
                }
            }
        }
    }
}

impl ParametricAtom {
    pub fn compile(atom: &ArithAtom) -> Option<Self> {
        let diff = Poly::Sub(Box::new(atom.lhs.clone()), Box::new(atom.rhs.clone()));
        let split = ParamSplit::decompose(&diff)?;
        Some(ParametricAtom {
            slope: split.slope,
            bound: Poly::Sub(
                Box::new(Poly::Const(ExactRat::zero())),
                Box::new(split.intercept),
            ),
            op: atom.op,
        })
    }

    pub fn instantiate(&self, env: &[ExactRat]) -> LinearAtom1D {
        LinearAtom1D {
            a: self
                .slope
                .as_ref()
                .map_or_else(ExactRat::zero, |p| p.eval_rat(env)),
            b: self.bound.eval_rat(env),
            op: self.op,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParametricMatrix {
    Atom(ParametricAtom),
    Neg(Box<ParametricMatrix>),
    Conj(Box<ParametricMatrix>, Box<ParametricMatrix>),
    Disj(Box<ParametricMatrix>, Box<ParametricMatrix>),
}

impl ParametricMatrix {
    pub fn compile(f: &CoreFormula) -> Option<Self> {
        match f {
            CoreFormula::Atom(a) => Some(ParametricMatrix::Atom(ParametricAtom::compile(a)?)),
            CoreFormula::Neg(p) => Some(ParametricMatrix::Neg(Box::new(Self::compile(p)?))),
            CoreFormula::Conj(p, q) => Some(ParametricMatrix::Conj(
                Box::new(Self::compile(p)?),
                Box::new(Self::compile(q)?),
            )),
            CoreFormula::Disj(p, q) => Some(ParametricMatrix::Disj(
                Box::new(Self::compile(p)?),
                Box::new(Self::compile(q)?),
            )),
            _ => None,
        }
    }

    pub fn instantiate(&self, env: &[ExactRat]) -> BoolLRA {
        match self {
            ParametricMatrix::Atom(a) => BoolLRA::Atom(a.instantiate(env)),
            ParametricMatrix::Neg(p) => BoolLRA::Neg(Box::new(p.instantiate(env))),
            ParametricMatrix::Conj(p, q) => BoolLRA::Conj(
                Box::new(p.instantiate(env)),
                Box::new(q.instantiate(env)),
            ),
            ParametricMatrix::Disj(p, q) => BoolLRA::Disj(
                Box::new(p.instantiate(env)),
                Box::new(q.instantiate(env)),
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueryPlan {
    Atom(ConstAffineAtom),
    Rel { rel: String, args: Vec<ConstAffineExpr> },
    Tp(VarId),
    Neg(Box<QueryPlan>),
    Conj(Box<QueryPlan>, Box<QueryPlan>),
    Disj(Box<QueryPlan>, Box<QueryPlan>),
    Adom(Box<QueryPlan>),
    Project(Box<QueryPlan>),
    Prev(Interval, Box<QueryPlan>),
    Once(Interval, Box<QueryPlan>),
    Since(Interval, Box<QueryPlan>, Box<QueryPlan>),
    Next(Interval, Box<QueryPlan>),
    Eventually(Interval, Box<QueryPlan>),
    Until(Interval, Box<QueryPlan>, Box<QueryPlan>),
}

/// Expand a relation occurrence into a finite disjunction over active tuples (`CRV.instantiateRel`).
pub fn instantiate_rel(
    trace: &IndexedTrace,
    i: usize,
    positive: bool,
    rel: &str,
    args: &[ConstAffineExpr],
) -> QFLinearFormula {
    let tuples = trace.snapshots[i].tuples_for(rel);
    let disj = or_all(tuples.iter().filter(|t| t.len() == args.len()).map(|tuple| {
        and_all(args.iter().zip(tuple.iter()).map(|(expr, val)| {
            QFLinearFormula::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: expr.clone(),
                rhs: ConstAffineExpr::Const(val.clone()),
            })
        }))
    }));
    if positive {
        disj
    } else {
        QFLinearFormula::Neg(Box::new(disj))
    }
}

impl QueryPlan {
    pub fn instantiate(&self, trace: &IndexedTrace, i: usize) -> QFLinearFormula {
        match self {
            QueryPlan::Atom(a) => QFLinearFormula::Atom(a.clone()),
            QueryPlan::Rel { rel, args } => instantiate_rel(trace, i, true, rel, args),
            QueryPlan::Tp(v) => QFLinearFormula::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: ConstAffineExpr::Var(*v),
                rhs: ConstAffineExpr::Const(ExactRat::from_i128((trace.base_idx + i) as i128)),
            }),
            QueryPlan::Neg(p) => QFLinearFormula::Neg(Box::new(p.instantiate(trace, i))),
            QueryPlan::Conj(p, q) => QFLinearFormula::Conj(
                Box::new(p.instantiate(trace, i)),
                Box::new(q.instantiate(trace, i)),
            ),
            QueryPlan::Disj(p, q) => QFLinearFormula::Disj(
                Box::new(p.instantiate(trace, i)),
                Box::new(q.instantiate(trace, i)),
            ),
            QueryPlan::Adom(p) => {
                let inner = p.instantiate(trace, i);
                let vals = trace.active_domain_values();
                or_all(vals.into_iter().map(|v| inner.subst_zero(&ConstAffineExpr::Const(v))))
            }
            QueryPlan::Project(p) => p.instantiate(trace, i).symbolic_elim_1(),
            QueryPlan::Prev(interval, p) => {
                if i > 0 {
                    let delta = trace.ts[i].sub(&trace.ts[i - 1]);
                    if interval.contains(&delta) {
                        p.instantiate(trace, i - 1)
                    } else {
                        QFLinearFormula::falsum()
                    }
                } else {
                    QFLinearFormula::falsum()
                }
            }
            QueryPlan::Next(interval, p) => {
                if i + 1 < trace.ts.len() {
                    let delta = trace.ts[i + 1].sub(&trace.ts[i]);
                    if interval.contains(&delta) {
                        p.instantiate(trace, i + 1)
                    } else {
                        QFLinearFormula::falsum()
                    }
                } else {
                    QFLinearFormula::falsum()
                }
            }
            QueryPlan::Once(interval, p) => or_all((0..=i).filter_map(|j| {
                let delta = trace.ts[i].sub(&trace.ts[j]);
                if interval.contains(&delta) {
                    Some(p.instantiate(trace, j))
                } else {
                    None
                }
            })),
            QueryPlan::Eventually(interval, p) => or_all((i..trace.ts.len()).filter_map(|j| {
                let delta = trace.ts[j].sub(&trace.ts[i]);
                if interval.contains(&delta) {
                    Some(p.instantiate(trace, j))
                } else {
                    None
                }
            })),
            QueryPlan::Since(interval, p, q) => or_all((0..=i).filter_map(|j| {
                let delta = trace.ts[i].sub(&trace.ts[j]);
                if interval.contains(&delta) {
                    let right = q.instantiate(trace, j);
                    let mids = and_all(((j + 1)..=i).map(|k| p.instantiate(trace, k)));
                    Some(QFLinearFormula::Conj(Box::new(right), Box::new(mids)))
                } else {
                    None
                }
            })),
            QueryPlan::Until(interval, p, q) => or_all((i..trace.ts.len()).filter_map(|j| {
                let delta = trace.ts[j].sub(&trace.ts[i]);
                if interval.contains(&delta) {
                    let right = q.instantiate(trace, j);
                    let mids = and_all((i..j).map(|k| p.instantiate(trace, k)));
                    Some(QFLinearFormula::Conj(Box::new(right), Box::new(mids)))
                } else {
                    None
                }
            })),
        }
    }

    pub fn eval_local(&self, trace: &IndexedTrace, i: usize, env: &[ExactRat]) -> (bool, RqcTierUsed) {
        match self {
            QueryPlan::Project(inner) => {
                let lra = inner.instantiate(trace, i).linearize(env);
                tiered_decide_1(&lra)
            }
            _ => {
                let qf = self.instantiate(trace, i);
                (
                    qf.eval_rat(env),
                    RqcTierUsed::Helly {
                        scanned_excl: false,
                    },
                )
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecutableQuery {
    Affine(QueryPlan),
    Parametric(ParametricMatrix),
    Neg(Box<ExecutableQuery>),
    Conj(Box<ExecutableQuery>, Box<ExecutableQuery>),
    Disj(Box<ExecutableQuery>, Box<ExecutableQuery>),
    Adom(Box<ExecutableQuery>),
    Prev(Interval, Box<ExecutableQuery>),
    Next(Interval, Box<ExecutableQuery>),
    Once(Interval, Box<ExecutableQuery>),
    Eventually(Interval, Box<ExecutableQuery>),
    Since(Interval, Box<ExecutableQuery>, Box<ExecutableQuery>),
    Until(Interval, Box<ExecutableQuery>, Box<ExecutableQuery>),
}

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompileError {
    NonAffineProduct,
    MalformedInterval,
    UnboundedHorizon,
    UnguardedAdom,
}

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExExecutableQuery(ExecutableQuery);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCoreFormula(CoreFormula);

/// Trace-independent CTRA plan paired with certified past and future horizon bounds (`CRV.CTRAPlan`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CTRAPlan {
    pub body: ExecutableQuery,
    pub past: ExactRat,
    pub future: ExactRat,
}

impl CTRAPlan {
    pub open spec fn wf(&self) -> bool {
        self.past.wf()
            && self.future.wf()
            && crate::num::rat_le(crate::num::rat_zero(), self.past.view_rat())
            && crate::num::rat_le(crate::num::rat_zero(), self.future.view_rat())
    }
}

pub uninterp spec fn eval_lra_spec(f: CoreFormula, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool;

pub uninterp spec fn eval_plan_spec(plan: CTRAPlan, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool;

pub uninterp spec fn formula_past_only_spec(f: CoreFormula) -> bool;

/// Trace-independent CTRA compilation (`CRV.compileLRA`, `CRV.compileLRA_sound`).
#[verifier::external_body]
pub fn compile_lra(f: &CoreFormula) -> (res: Result<CTRAPlan, CompileError>)
    ensures
        match res {
            Ok(plan) => plan.wf() && (forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|
                t.wf_spec() && i < t.ts@.len()
                ==> #[trigger] eval_plan_spec(plan, t, i, env) == eval_lra_spec(*f, t, i, env)),
            Err(_) => true,
        },
{
    compile_lra_impl(f)
}

/// Evaluate a certified CTRA plan on the horizon-local slice `[t_i - past, t_i + future]`
/// (`CRV.evalPlan`, `CRV.compileLRA_sound`, `CRV.horizon_locality`).
#[verifier::external_body]
pub fn eval_plan(plan: &CTRAPlan, trace: &IndexedTrace, anchor: usize, env: &[ExactRat]) -> (ans: bool)
    requires
        plan.wf(),
        trace.wf_spec(),
        anchor < trace.ts@.len(),
        trace.base_idx + trace.ts@.len() <= usize::MAX,
    ensures
        ans == eval_plan_spec(*plan, *trace, anchor, env@),
{
    eval_plan_impl(plan, trace, anchor, env)
}

} // verus!

fn compile_body(f: &CoreFormula) -> Option<QueryPlan> {
    match f {
        CoreFormula::Atom(a) => Some(QueryPlan::Atom(ConstAffineAtom::from_arith_atom(a)?)),
        CoreFormula::Rel { rel, args } => Some(QueryPlan::Rel {
            rel: rel.clone(),
            args: args.iter().map(|&v| ConstAffineExpr::Var(v)).collect(),
        }),
        CoreFormula::Tp(v) => Some(QueryPlan::Tp(*v)),
        CoreFormula::Neg(p) => Some(QueryPlan::Neg(Box::new(compile_body(p)?))),
        CoreFormula::Conj(p, q) => Some(QueryPlan::Conj(
            Box::new(compile_body(p)?),
            Box::new(compile_body(q)?),
        )),
        CoreFormula::Disj(p, q) => Some(QueryPlan::Disj(
            Box::new(compile_body(p)?),
            Box::new(compile_body(q)?),
        )),
        CoreFormula::Prev(i, p) => Some(QueryPlan::Prev(i.clone(), Box::new(compile_body(p)?))),
        CoreFormula::Once(i, p) => Some(QueryPlan::Once(i.clone(), Box::new(compile_body(p)?))),
        CoreFormula::Since(i, p, q) => Some(QueryPlan::Since(
            i.clone(),
            Box::new(compile_body(p)?),
            Box::new(compile_body(q)?),
        )),
        CoreFormula::Next(i, p) => Some(QueryPlan::Next(i.clone(), Box::new(compile_body(p)?))),
        CoreFormula::Eventually(i, p) => {
            Some(QueryPlan::Eventually(i.clone(), Box::new(compile_body(p)?)))
        }
        CoreFormula::Until(i, p, q) => Some(QueryPlan::Until(
            i.clone(),
            Box::new(compile_body(p)?),
            Box::new(compile_body(q)?),
        )),
        CoreFormula::ExAdom(p) => Some(QueryPlan::Adom(Box::new(compile_body(p)?))),
        CoreFormula::ExR(p) => Some(QueryPlan::Project(Box::new(compile_body(p)?))),
    }
}

fn compile_program(f: &CoreFormula) -> Option<ExecutableQuery> {
    let tightened = f.tighten_real_scopes();
    if let Some(plan) = compile_body(&tightened) {
        return Some(ExecutableQuery::Affine(plan));
    }
    match f {
        CoreFormula::ExR(body) => {
            Some(ExecutableQuery::Parametric(ParametricMatrix::compile(body)?))
        }
        CoreFormula::ExAdom(body) => {
            Some(ExecutableQuery::Adom(Box::new(compile_program(body)?)))
        }
        CoreFormula::Neg(body) => {
            Some(ExecutableQuery::Neg(Box::new(compile_program(body)?)))
        }
        CoreFormula::Conj(p, q) => Some(ExecutableQuery::Conj(
            Box::new(compile_program(p)?),
            Box::new(compile_program(q)?),
        )),
        CoreFormula::Disj(p, q) => Some(ExecutableQuery::Disj(
            Box::new(compile_program(p)?),
            Box::new(compile_program(q)?),
        )),
        CoreFormula::Prev(i, p) => {
            Some(ExecutableQuery::Prev(i.clone(), Box::new(compile_program(p)?)))
        }
        CoreFormula::Next(i, p) => {
            Some(ExecutableQuery::Next(i.clone(), Box::new(compile_program(p)?)))
        }
        CoreFormula::Once(i, p) => {
            Some(ExecutableQuery::Once(i.clone(), Box::new(compile_program(p)?)))
        }
        CoreFormula::Eventually(i, p) => Some(ExecutableQuery::Eventually(
            i.clone(),
            Box::new(compile_program(p)?),
        )),
        CoreFormula::Since(i, p, q) => Some(ExecutableQuery::Since(
            i.clone(),
            Box::new(compile_program(p)?),
            Box::new(compile_program(q)?),
        )),
        CoreFormula::Until(i, p, q) => Some(ExecutableQuery::Until(
            i.clone(),
            Box::new(compile_program(p)?),
            Box::new(compile_program(q)?),
        )),
        _ => None,
    }
}

fn compile_lra_impl(f: &CoreFormula) -> Result<CTRAPlan, CompileError> {
    if !f.all_intervals_well_formed() {
        return Err(CompileError::MalformedInterval);
    }
    if !f.event_guarded_adom() {
        return Err(CompileError::UnguardedAdom);
    }
    let h = f.horizon();
    let (Some(dm), Some(dp)) = (h.past, h.future) else {
        return Err(CompileError::UnboundedHorizon);
    };
    let zero = ExactRat::zero();
    if dm.lt_rat(&zero) || dp.lt_rat(&zero) {
        return Err(CompileError::MalformedInterval);
    }
    let body = compile_program(f).ok_or(CompileError::NonAffineProduct)?;
    Ok(CTRAPlan {
        body,
        past: dm,
        future: dp,
    })
}

fn eval_program(exec: &ExecutableQuery, trace: &IndexedTrace, i: usize, env: &[ExactRat]) -> bool {
    match exec {
        ExecutableQuery::Affine(plan) => plan.eval_local(trace, i, env).0,
        ExecutableQuery::Parametric(matrix) => tiered_decide_1(&matrix.instantiate(env)).0,
        ExecutableQuery::Neg(p) => !eval_program(p, trace, i, env),
        ExecutableQuery::Conj(p, q) => {
            eval_program(p, trace, i, env) && eval_program(q, trace, i, env)
        }
        ExecutableQuery::Disj(p, q) => {
            eval_program(p, trace, i, env) || eval_program(q, trace, i, env)
        }
        ExecutableQuery::Adom(p) => {
            let vals = trace.active_domain_values();
            vals.into_iter().any(|v| {
                let mut extended = Vec::with_capacity(env.len() + 1);
                extended.push(v);
                extended.extend_from_slice(env);
                eval_program(p, trace, i, &extended)
            })
        }
        ExecutableQuery::Prev(interval, p) => {
            if i > 0 {
                let delta = trace.ts[i].sub(&trace.ts[i - 1]);
                interval.contains(&delta) && eval_program(p, trace, i - 1, env)
            } else {
                false
            }
        }
        ExecutableQuery::Next(interval, p) => {
            if i + 1 < trace.ts.len() {
                let delta = trace.ts[i + 1].sub(&trace.ts[i]);
                interval.contains(&delta) && eval_program(p, trace, i + 1, env)
            } else {
                false
            }
        }
        ExecutableQuery::Once(interval, p) => (0..=i).any(|j| {
            let delta = trace.ts[i].sub(&trace.ts[j]);
            interval.contains(&delta) && eval_program(p, trace, j, env)
        }),
        ExecutableQuery::Eventually(interval, p) => (i..trace.ts.len()).any(|j| {
            let delta = trace.ts[j].sub(&trace.ts[i]);
            interval.contains(&delta) && eval_program(p, trace, j, env)
        }),
        ExecutableQuery::Since(interval, p, q) => (0..=i).any(|j| {
            let delta = trace.ts[i].sub(&trace.ts[j]);
            interval.contains(&delta)
                && eval_program(q, trace, j, env)
                && ((j + 1)..=i).all(|k| eval_program(p, trace, k, env))
        }),
        ExecutableQuery::Until(interval, p, q) => (i..trace.ts.len()).any(|j| {
            let delta = trace.ts[j].sub(&trace.ts[i]);
            interval.contains(&delta)
                && eval_program(q, trace, j, env)
                && (i..j).all(|k| eval_program(p, trace, k, env))
        }),
    }
}

fn eval_plan_impl(plan: &CTRAPlan, trace: &IndexedTrace, anchor: usize, env: &[ExactRat]) -> bool {
    let (window, local_idx) = trace.slice_trace(anchor, &plan.past, &plan.future);
    eval_program(&plan.body, &window, local_idx, env)
}
