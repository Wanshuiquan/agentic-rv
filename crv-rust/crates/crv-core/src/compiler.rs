//! Trace-independent RQC compiler (`compile_lra`) and runtime evaluator (`eval_plan`).
//!
//! Extracted 1-to-1 from `crv-lean/CrvBlock3/{SymbolicNested,CompilerChecks,
//! CompiledRuntime,ParametricAtoms,ParametricMatrix,CompilerSoundness}.lean`.

use std::{collections::BTreeSet, fmt};

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::{iset::ISet, std_specs::iter::IteratorSpec};

use crate::formula::{ArithAtom, CoreFormula, Poly, VarId, var_req_at_depth};
use crate::interval::Interval;
#[cfg(verus_keep_ghost)]
use crate::interval::RightBound;
#[cfg(verus_keep_ghost)]
use crate::lra_rqc_philly::{
    LraBinary, LraFormula, LraPoly, LraUnary, lra_affine_poly_view, lra_formula_view, lra_poly_view,
    lra_poly_wf, lra_rat_value, core_formula_all_wf_spec, core_formula_guarded_adom_spec, lra_binds_where,
};
#[cfg(verus_keep_ghost)]
use crate::trace::{snapshot_contains_real, snapshot_holds_spec, window_bounds};
use crate::num::ExactRat;
use crate::rqc::{BoolLRA, CmpOp, LinearAtom1D, RqcTierUsed, tiered_decide_1};
use crate::trace::{IndexedTrace, exact_rat_is_wf};

verus! {

/// Executable constant-coefficient affine expression over `VarId` (`ConstAffineExpr`).
pub enum ConstAffineExpr {
    Const(ExactRat),
    Var(VarId),
    Add(Box<ConstAffineExpr>, Box<ConstAffineExpr>),
    Sub(Box<ConstAffineExpr>, Box<ConstAffineExpr>),
    Smul(ExactRat, Box<ConstAffineExpr>),
}

} // verus!

impl_iter_ast! {
    ty: ConstAffineExpr,
    eq: true,
    dummy: ConstAffineExpr::Var(0),
    leaves_tuple: [Const, Var],
    leaves_struct: [],
    unary: [],
    unary_scalar: [Smul],
    binary: [Add, Sub],
    binary_scalar: [],
}

impl ConstAffineExpr {
    pub fn all_rats_wf(&self) -> bool {
        affine_rats_wf_check(self)
    }

    fn add_s(a: Self, b: Self) -> Self {
        match (&a, &b) {
            (ConstAffineExpr::Const(x), ConstAffineExpr::Const(y))
                if exact_rat_is_wf(x) && exact_rat_is_wf(y) =>
            {
                return ConstAffineExpr::Const(x.add(y));
            }
            (ConstAffineExpr::Const(x), _) if x.is_zero() && a.all_rats_wf() => return b,
            (_, ConstAffineExpr::Const(y)) if y.is_zero() && b.all_rats_wf() => return a,
            _ => {}
        }
        ConstAffineExpr::Add(Box::new(a), Box::new(b))
    }

    fn sub_s(a: Self, b: Self) -> Self {
        match (&a, &b) {
            (ConstAffineExpr::Const(x), ConstAffineExpr::Const(y))
                if exact_rat_is_wf(x) && exact_rat_is_wf(y) =>
            {
                return ConstAffineExpr::Const(x.sub(y));
            }
            (_, ConstAffineExpr::Const(y)) if y.is_zero() && b.all_rats_wf() => return a,
            (ConstAffineExpr::Const(x), _) if x.is_zero() && a.all_rats_wf() => {
                return Self::smul_s(ExactRat::from_i64(-1), b);
            }
            _ => {}
        }
        ConstAffineExpr::Sub(Box::new(a), Box::new(b))
    }

    fn smul_s(q: ExactRat, mut a: Self) -> Self {
        let mut factor = q;
        loop {
            if !exact_rat_is_wf(&factor) {
                return ConstAffineExpr::Smul(factor, Box::new(a));
            }
            if factor.is_zero()
                && matches!(&a, ConstAffineExpr::Const(x) if exact_rat_is_wf(x))
            {
                return ConstAffineExpr::Const(ExactRat::zero());
            }
            if factor.eq_rat(&ExactRat::one()) {
                return a;
            }
            match &mut a {
                ConstAffineExpr::Const(x) if exact_rat_is_wf(x) => {
                    return ConstAffineExpr::Const(factor.mul(x));
                }
                ConstAffineExpr::Smul(d, inner) if exact_rat_is_wf(d) => {
                    factor = factor.mul(d);
                    a = std::mem::replace(inner.as_mut(), ConstAffineExpr::Var(0));
                }
                _ => return ConstAffineExpr::Smul(factor, Box::new(a)),
            }
        }
    }

    /// Evaluates strictly ground expressions; returns `None` if any `Var(_)` or malformed
    /// rational (`den <= 0`) occurs.
    pub fn try_eval_const(&self) -> Option<ExactRat> {
        if !self.all_rats_wf() {
            return None;
        }
        enum Op<'a> {
            Enter(&'a ConstAffineExpr),
            ExitAdd,
            ExitSub,
            ExitSmul(ExactRat),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ExactRat> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ConstAffineExpr::Const(q) => vals.push(q.clone()),
                    ConstAffineExpr::Var(_) => return None,
                    ConstAffineExpr::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstAffineExpr::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstAffineExpr::Smul(q, a) => {
                        ops.push(Op::ExitSmul(q.clone()));
                        ops.push(Op::Enter(a));
                    }
                },
                Op::ExitAdd => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.add(&b));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.sub(&b));
                }
                Op::ExitSmul(q) => {
                    let a = vals.pop().unwrap();
                    vals.push(q.mul(&a));
                }
            }
        }
        vals.pop()
    }

    pub fn from_poly(p: &Poly) -> Option<Self> {
        if !p.all_rats_wf() {
            return None;
        }
        Self::from_poly_wf(p)
    }

    fn from_poly_wf(p: &Poly) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitSmulLeft(ExactRat),
        }
        let mut ops = vec![Op::Enter(p)];
        let mut vals: Vec<ConstAffineExpr> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Const(q) => vals.push(ConstAffineExpr::Const(q.clone())),
                    Poly::Var(v) => vals.push(ConstAffineExpr::Var(*v)),
                    Poly::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    Poly::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    Poly::Mul(a, b) => {
                        if let Some(q) = a.poly_constant() {
                            ops.push(Op::ExitSmulLeft(q));
                            ops.push(Op::Enter(b));
                        } else if let Some(q) = b.poly_constant() {
                            ops.push(Op::ExitSmulLeft(q));
                            ops.push(Op::Enter(a));
                        } else {
                            return None;
                        }
                    }
                },
                Op::ExitAdd => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Self::add_s(a, b));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Self::sub_s(a, b));
                }
                Op::ExitSmulLeft(q) => {
                    let a = vals.pop().unwrap();
                    vals.push(Self::smul_s(q, a));
                }
            }
        }
        vals.pop()
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                ConstAffineExpr::Const(_) => {}
                ConstAffineExpr::Var(v) => {
                    req = req.max(var_req_at_depth(*v, depth));
                }
                ConstAffineExpr::Add(a, b) | ConstAffineExpr::Sub(a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
                ConstAffineExpr::Smul(_, a) => stack.push(a),
            }
        }
        req
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub fn try_eval_rat(&self, env: &[ExactRat]) -> Option<ExactRat> {
        if !self.all_rats_wf()
            || !env.iter().all(exact_rat_is_wf)
            || env.len() < self.min_env_len()
        {
            return None;
        }
        self.eval_rat_wf(env)
    }

    fn eval_rat_wf(&self, env: &[ExactRat]) -> Option<ExactRat> {
        enum Op<'a> {
            Enter(&'a ConstAffineExpr),
            ExitAdd,
            ExitSub,
            ExitSmul(ExactRat),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ExactRat> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ConstAffineExpr::Const(q) => vals.push(q.clone()),
                    ConstAffineExpr::Var(v) => vals.push(env.get(*v)?.clone()),
                    ConstAffineExpr::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstAffineExpr::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstAffineExpr::Smul(q, a) => {
                        ops.push(Op::ExitSmul(q.clone()));
                        ops.push(Op::Enter(a));
                    }
                },
                Op::ExitAdd => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.add(&b));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.sub(&b));
                }
                Op::ExitSmul(q) => {
                    let a = vals.pop().unwrap();
                    vals.push(q.mul(&a));
                }
            }
        }
        vals.pop()
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> Option<ExactRat> {
        self.try_eval_rat(env)
    }

    /// Substitute variable `0` with `z` and shift variables `k + 1 -> k` (`ConstAffineExpr.subst`).
    pub fn subst_zero(&self, z: &ConstAffineExpr) -> Self {
        enum Op<'a> {
            Enter(&'a ConstAffineExpr),
            ExitAdd,
            ExitSub,
            ExitSmul(ExactRat),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ConstAffineExpr> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ConstAffineExpr::Const(q) => vals.push(ConstAffineExpr::Const(q.clone())),
                    ConstAffineExpr::Var(0) => vals.push(z.clone()),
                    ConstAffineExpr::Var(k) => vals.push(ConstAffineExpr::Var(*k - 1)),
                    ConstAffineExpr::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstAffineExpr::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstAffineExpr::Smul(q, a) => {
                        ops.push(Op::ExitSmul(q.clone()));
                        ops.push(Op::Enter(a));
                    }
                },
                Op::ExitAdd => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Self::add_s(a, b));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Self::sub_s(a, b));
                }
                Op::ExitSmul(q) => {
                    let a = vals.pop().unwrap();
                    vals.push(Self::smul_s(q, a));
                }
            }
        }
        vals.pop().unwrap()
    }

    /// Split variable `0` out as `(coeff_of_0, rest_shifted_down)` (`QFLinearFormula.split`),
    /// assuming all rational constants in `self` are already well-formed.
    pub(crate) fn split_zero_wf(&self) -> Option<(ExactRat, ConstAffineExpr)> {
        enum Op<'a> {
            Enter(&'a ConstAffineExpr),
            ExitAdd,
            ExitSub,
            ExitSmul(ExactRat),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<(ExactRat, ConstAffineExpr)> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ConstAffineExpr::Const(q) => {
                        vals.push((ExactRat::zero(), ConstAffineExpr::Const(q.clone())));
                    }
                    ConstAffineExpr::Var(0) => {
                        vals.push((ExactRat::one(), ConstAffineExpr::Const(ExactRat::zero())));
                    }
                    ConstAffineExpr::Var(k) => {
                        vals.push((ExactRat::zero(), ConstAffineExpr::Var(*k - 1)));
                    }
                    ConstAffineExpr::Add(a, b) => {
                        ops.push(Op::ExitAdd);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstAffineExpr::Sub(a, b) => {
                        ops.push(Op::ExitSub);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                    ConstAffineExpr::Smul(q, a) => {
                        ops.push(Op::ExitSmul(q.clone()));
                        ops.push(Op::Enter(a));
                    }
                },
                Op::ExitAdd => {
                    let (cb, rb) = vals.pop().unwrap();
                    let (ca, ra) = vals.pop().unwrap();
                    vals.push((ca.add(&cb), Self::add_s(ra, rb)));
                }
                Op::ExitSub => {
                    let (cb, rb) = vals.pop().unwrap();
                    let (ca, ra) = vals.pop().unwrap();
                    vals.push((ca.sub(&cb), Self::sub_s(ra, rb)));
                }
                Op::ExitSmul(q) => {
                    let (c, r) = vals.pop().unwrap();
                    vals.push((q.mul(&c), Self::smul_s(q, r)));
                }
            }
        }
        vals.pop()
    }

    /// Split variable `0` out as `(coeff_of_0, rest_shifted_down)` (`QFLinearFormula.split`).
    /// Returns `None` if any rational constant in `self` is malformed (`den <= 0`).
    pub fn split_zero(&self) -> Option<(ExactRat, ConstAffineExpr)> {
        if !self.all_rats_wf() {
            return None;
        }
        self.split_zero_wf()
    }
}

verus! {

#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct ConstAffineAtom {
    pub op: CmpOp,
    pub lhs: ConstAffineExpr,
    pub rhs: ConstAffineExpr,
}

} // verus!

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
    pub fn all_rats_wf(&self) -> bool {
        self.lhs.all_rats_wf() && self.rhs.all_rats_wf()
    }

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

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        self.lhs
            .min_env_len_at_u128(depth)
            .max(self.rhs.min_env_len_at_u128(depth))
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub fn min_outer_env_len(&self) -> usize {
        self.min_env_len_at_u128(1)
    }

    pub fn try_eval_rat(&self, env: &[ExactRat]) -> Option<bool> {
        if !self.all_rats_wf()
            || !env.iter().all(exact_rat_is_wf)
            || env.len() < self.min_env_len()
        {
            return None;
        }
        self.eval_rat_wf(env)
    }

    fn eval_rat_wf(&self, env: &[ExactRat]) -> Option<bool> {
        Some(
            self.op
                .eval_rat(&self.lhs.eval_rat_wf(env)?, &self.rhs.eval_rat_wf(env)?),
        )
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> Option<bool> {
        self.try_eval_rat(env)
    }

    pub fn subst_zero(&self, z: &ConstAffineExpr) -> Self {
        Self {
            op: self.op,
            lhs: self.lhs.subst_zero(z),
            rhs: self.rhs.subst_zero(z),
        }
    }

    pub fn boundary(&self) -> Option<ConstAffineExpr> {
        let (ax, rx) = self.lhs.split_zero()?;
        let (ay, ry) = self.rhs.split_zero()?;
        let coeff = ax.sub(&ay);
        if coeff.is_zero() {
            None
        } else {
            let inv = ExactRat::one().div_checked(&coeff)?;
            Some(ConstAffineExpr::smul_s(inv, ConstAffineExpr::sub_s(ry, rx)))
        }
    }

    pub(crate) fn linearize_wf(&self, outer_env: &[ExactRat]) -> Option<LinearAtom1D> {
        let (ax, rx) = self.lhs.split_zero_wf()?;
        let (ay, ry) = self.rhs.split_zero_wf()?;
        let ry_val = ry.eval_rat_wf(outer_env)?;
        let rx_val = rx.eval_rat_wf(outer_env)?;
        Some(LinearAtom1D {
            a: ax.sub(&ay),
            b: ry_val.sub(&rx_val),
            op: self.op,
        })
    }

    pub fn try_linearize(&self, outer_env: &[ExactRat]) -> Option<LinearAtom1D> {
        if !self.all_rats_wf()
            || !outer_env.iter().all(exact_rat_is_wf)
            || outer_env.len() < self.min_outer_env_len()
        {
            return None;
        }
        self.linearize_wf(outer_env)
    }

    pub fn linearize(&self, outer_env: &[ExactRat]) -> Option<LinearAtom1D> {
        self.try_linearize(outer_env)
    }
}

verus! {

/// Quantifier-free linear Boolean formula (`QFLinearFormula`).
pub enum QFLinearFormula {
    Atom(ConstAffineAtom),
    Neg(Box<QFLinearFormula>),
    Conj(Box<QFLinearFormula>, Box<QFLinearFormula>),
    Disj(Box<QFLinearFormula>, Box<QFLinearFormula>),
}

} // verus!

fn trivial_qf_linear_leaf() -> QFLinearFormula {
    QFLinearFormula::Atom(ConstAffineAtom {
        op: CmpOp::Eq,
        lhs: ConstAffineExpr::Var(0),
        rhs: ConstAffineExpr::Var(0),
    })
}

impl_iter_ast! {
    ty: QFLinearFormula,
    eq: true,
    dummy: trivial_qf_linear_leaf(),
    leaves_tuple: [Atom],
    leaves_struct: [],
    unary: [Neg],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
}

fn qf_neg(mut p: QFLinearFormula) -> QFLinearFormula {
    if !p.all_rats_wf() {
        return QFLinearFormula::Neg(Box::new(p));
    }
    match p.as_const_bool() {
        Some(b) => QFLinearFormula::from_bool(!b),
        None => match &mut p {
            QFLinearFormula::Neg(inner) => {
                std::mem::replace(inner.as_mut(), trivial_qf_linear_leaf())
            }
            _ => QFLinearFormula::Neg(Box::new(p)),
        },
    }
}

fn qf_conj_wf(p: QFLinearFormula, q: QFLinearFormula) -> QFLinearFormula {
    match p.as_const_bool_wf() {
        Some(false) => return QFLinearFormula::falsum(),
        Some(true) => {
            return match q.as_const_bool_wf() {
                Some(b) => QFLinearFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.as_const_bool_wf() {
        Some(false) => QFLinearFormula::falsum(),
        Some(true) => p,
        None => QFLinearFormula::Conj(Box::new(p), Box::new(q)),
    }
}

fn qf_conj(p: QFLinearFormula, q: QFLinearFormula) -> QFLinearFormula {
    if !p.all_rats_wf() || !q.all_rats_wf() {
        return QFLinearFormula::Conj(Box::new(p), Box::new(q));
    }
    qf_conj_wf(p, q)
}

fn qf_disj_wf(p: QFLinearFormula, q: QFLinearFormula) -> QFLinearFormula {
    match p.as_const_bool_wf() {
        Some(true) => return QFLinearFormula::verum(),
        Some(false) => {
            return match q.as_const_bool_wf() {
                Some(b) => QFLinearFormula::from_bool(b),
                None => q,
            };
        }
        None => {}
    }
    match q.as_const_bool_wf() {
        Some(true) => QFLinearFormula::verum(),
        Some(false) => p,
        None => QFLinearFormula::Disj(Box::new(p), Box::new(q)),
    }
}

fn qf_disj(p: QFLinearFormula, q: QFLinearFormula) -> QFLinearFormula {
    if !p.all_rats_wf() || !q.all_rats_wf() {
        return QFLinearFormula::Disj(Box::new(p), Box::new(q));
    }
    qf_disj_wf(p, q)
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

impl_iter_ast! {
    ty: LraNormNNF,
    eq: false,
    dummy: LraNormNNF::Const(false),
    leaves_tuple: [Const, Free],
    leaves_struct: [Unit { op, bound }],
    unary: [],
    unary_scalar: [],
    binary: [],
    binary_scalar: [],
    binary_struct_bool: [Conj { lhs, rhs, has_unit }, Disj { lhs, rhs, has_unit }],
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
        let (Some((ax, rx)), Some((ay, ry))) = (a.lhs.split_zero(), a.rhs.split_zero()) else {
            return LraNormNNF::Free(ConstAffineAtom {
                op: eff_op,
                lhs: a.lhs.clone(),
                rhs: a.rhs.clone(),
            });
        };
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
        enum Op<'a> {
            Enter(&'a QFLinearFormula, bool),
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(f, pos)];
        let mut vals: Vec<LraNormNNF> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, cur_pos) => match node {
                    QFLinearFormula::Atom(a) => vals.push(Self::norm_atom(cur_pos, a)),
                    QFLinearFormula::Neg(p) => ops.push(Op::Enter(p, !cur_pos)),
                    QFLinearFormula::Conj(p, q) => {
                        if cur_pos {
                            ops.push(Op::ExitConj);
                            ops.push(Op::Enter(q, true));
                            ops.push(Op::Enter(p, true));
                        } else {
                            ops.push(Op::ExitDisj);
                            ops.push(Op::Enter(q, false));
                            ops.push(Op::Enter(p, false));
                        }
                    }
                    QFLinearFormula::Disj(p, q) => {
                        if cur_pos {
                            ops.push(Op::ExitDisj);
                            ops.push(Op::Enter(q, true));
                            ops.push(Op::Enter(p, true));
                        } else {
                            ops.push(Op::ExitConj);
                            ops.push(Op::Enter(q, false));
                            ops.push(Op::Enter(p, false));
                        }
                    }
                },
                Op::ExitConj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(Self::conj(l, r));
                }
                Op::ExitDisj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(Self::disj(l, r));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn to_free_qf(&self) -> QFLinearFormula {
        enum Op<'a> {
            Enter(&'a LraNormNNF),
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFLinearFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    LraNormNNF::Const(b) => vals.push(QFLinearFormula::from_bool(*b)),
                    LraNormNNF::Free(a) => vals.push(QFLinearFormula::Atom(a.clone())),
                    LraNormNNF::Conj { lhs, rhs, .. } => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    LraNormNNF::Disj { lhs, rhs, .. } => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    LraNormNNF::Unit { .. } => unreachable!("to_free_qf called on Unit node"),
                },
                Op::ExitConj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(qf_conj(l, r));
                }
                Op::ExitDisj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(qf_disj(l, r));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn collect_conj_spine(self, out: &mut Vec<LraNormNNF>) {
        let mut stack = vec![self];
        while let Some(mut node) = stack.pop() {
            match &mut node {
                LraNormNNF::Conj { lhs, rhs, .. } => {
                    stack.push(std::mem::replace(rhs.as_mut(), LraNormNNF::Const(false)));
                    stack.push(std::mem::replace(lhs.as_mut(), LraNormNNF::Const(false)));
                }
                _ => out.push(node),
            }
        }
    }

    /// Collect deduplicated `(exact, after)` lower-obstacle virtual terms separately by tag.
    fn collect_candidates(
        &self,
        exact_out: &mut Vec<ConstAffineExpr>,
        after_out: &mut Vec<ConstAffineExpr>,
    ) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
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
                    stack.push(rhs);
                    stack.push(lhs);
                }
            }
        }
    }

    fn vsubst_neg_inf(&self) -> QFLinearFormula {
        enum Op<'a> {
            Enter(&'a LraNormNNF),
            AfterConjLeft(&'a LraNormNNF),
            ExitConj,
            AfterDisjLeft(&'a LraNormNNF),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFLinearFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    LraNormNNF::Const(b) => vals.push(QFLinearFormula::from_bool(*b)),
                    LraNormNNF::Free(a) => vals.push(QFLinearFormula::Atom(a.clone())),
                    LraNormNNF::Unit { op, .. } => vals.push(match op {
                        CmpOp::Lt | CmpOp::Le | CmpOp::Ne => QFLinearFormula::verum(),
                        CmpOp::Gt | CmpOp::Ge | CmpOp::Eq => QFLinearFormula::falsum(),
                    }),
                    LraNormNNF::Conj { lhs, rhs, .. } => {
                        ops.push(Op::AfterConjLeft(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    LraNormNNF::Disj { lhs, rhs, .. } => {
                        ops.push(Op::AfterDisjLeft(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                },
                Op::AfterConjLeft(rhs) => {
                    if vals.last().unwrap().as_const_bool() == Some(false) {
                        *vals.last_mut().unwrap() = QFLinearFormula::falsum();
                    } else {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(rhs));
                    }
                }
                Op::ExitConj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(qf_conj(l, r));
                }
                Op::AfterDisjLeft(rhs) => {
                    if vals.last().unwrap().as_const_bool() == Some(true) {
                        *vals.last_mut().unwrap() = QFLinearFormula::verum();
                    } else {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(rhs));
                    }
                }
                Op::ExitDisj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(qf_disj(l, r));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn vsubst_exact(&self, b: &ConstAffineExpr) -> QFLinearFormula {
        enum Op<'a> {
            Enter(&'a LraNormNNF),
            AfterConjLeft(&'a LraNormNNF),
            ExitConj,
            AfterDisjLeft(&'a LraNormNNF),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFLinearFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    LraNormNNF::Const(v) => vals.push(QFLinearFormula::from_bool(*v)),
                    LraNormNNF::Free(a) => vals.push(QFLinearFormula::Atom(a.clone())),
                    LraNormNNF::Unit { op, bound } => {
                        let a = ConstAffineAtom {
                            op: *op,
                            lhs: b.clone(),
                            rhs: bound.clone(),
                        };
                        vals.push(if let Some(res) = a.try_eval_const() {
                            QFLinearFormula::from_bool(res)
                        } else {
                            QFLinearFormula::Atom(a)
                        });
                    }
                    LraNormNNF::Conj { lhs, rhs, .. } => {
                        ops.push(Op::AfterConjLeft(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    LraNormNNF::Disj { lhs, rhs, .. } => {
                        ops.push(Op::AfterDisjLeft(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                },
                Op::AfterConjLeft(rhs) => {
                    if vals.last().unwrap().as_const_bool() == Some(false) {
                        *vals.last_mut().unwrap() = QFLinearFormula::falsum();
                    } else {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(rhs));
                    }
                }
                Op::ExitConj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(qf_conj(l, r));
                }
                Op::AfterDisjLeft(rhs) => {
                    if vals.last().unwrap().as_const_bool() == Some(true) {
                        *vals.last_mut().unwrap() = QFLinearFormula::verum();
                    } else {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(rhs));
                    }
                }
                Op::ExitDisj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(qf_disj(l, r));
                }
            }
        }
        vals.pop().unwrap()
    }

    fn vsubst_after(&self, b: &ConstAffineExpr) -> QFLinearFormula {
        enum Op<'a> {
            Enter(&'a LraNormNNF),
            AfterConjLeft(&'a LraNormNNF),
            ExitConj,
            AfterDisjLeft(&'a LraNormNNF),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFLinearFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    LraNormNNF::Const(v) => vals.push(QFLinearFormula::from_bool(*v)),
                    LraNormNNF::Free(a) => vals.push(QFLinearFormula::Atom(a.clone())),
                    LraNormNNF::Unit { op, bound } => vals.push(match op {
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
                    }),
                    LraNormNNF::Conj { lhs, rhs, .. } => {
                        ops.push(Op::AfterConjLeft(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    LraNormNNF::Disj { lhs, rhs, .. } => {
                        ops.push(Op::AfterDisjLeft(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                },
                Op::AfterConjLeft(rhs) => {
                    if vals.last().unwrap().as_const_bool() == Some(false) {
                        *vals.last_mut().unwrap() = QFLinearFormula::falsum();
                    } else {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(rhs));
                    }
                }
                Op::ExitConj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(qf_conj(l, r));
                }
                Op::AfterDisjLeft(rhs) => {
                    if vals.last().unwrap().as_const_bool() == Some(true) {
                        *vals.last_mut().unwrap() = QFLinearFormula::verum();
                    } else {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(rhs));
                    }
                }
                Op::ExitDisj => {
                    let r = vals.pop().unwrap();
                    let l = vals.pop().unwrap();
                    vals.push(qf_disj(l, r));
                }
            }
        }
        vals.pop().unwrap()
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
    enum Op {
        Enter(LraNormNNF),
        AfterDisjLeft(LraNormNNF),
        ExitDisj,
        ExitConjGuard(QFLinearFormula),
    }
    let mut ops = vec![Op::Enter(node)];
    let mut vals: Vec<QFLinearFormula> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(mut cur) => match &mut cur {
                LraNormNNF::Const(b) => vals.push(QFLinearFormula::from_bool(*b)),
                LraNormNNF::Free(a) => vals.push(QFLinearFormula::Atom(a.clone())),
                LraNormNNF::Disj { lhs, rhs, .. } => {
                    let l = std::mem::replace(lhs.as_mut(), LraNormNNF::Const(false));
                    let r = std::mem::replace(rhs.as_mut(), LraNormNNF::Const(false));
                    ops.push(Op::AfterDisjLeft(r));
                    ops.push(Op::Enter(l));
                }
                LraNormNNF::Conj { .. } => {
                    let mut factors = Vec::new();
                    cur.collect_conj_spine(&mut factors);
                    let mut free_qfs = Vec::new();
                    let mut dep_factors = Vec::new();
                    let mut short_false = false;
                    for f in factors {
                        if !f.has_unit() {
                            let qf = f.to_free_qf();
                            match qf.as_const_bool() {
                                Some(false) => {
                                    short_false = true;
                                    break;
                                }
                                Some(true) => {}
                                None => free_qfs.push(qf),
                            }
                        } else {
                            dep_factors.push(f);
                        }
                    }
                    if short_false {
                        vals.push(QFLinearFormula::falsum());
                        continue;
                    }
                    let free_guard = and_all(free_qfs);
                    if free_guard.as_const_bool() == Some(false) {
                        vals.push(QFLinearFormula::falsum());
                    } else if dep_factors.is_empty() {
                        vals.push(free_guard);
                    } else if dep_factors.len() == 1 {
                        let only = dep_factors.pop().unwrap();
                        if matches!(only, LraNormNNF::Disj { .. }) {
                            ops.push(Op::ExitConjGuard(free_guard));
                            ops.push(Op::Enter(only));
                        } else {
                            vals.push(qf_conj(free_guard, elim_lra_core(&only)));
                        }
                    } else {
                        let core = reduce_balanced(dep_factors, LraNormNNF::conj);
                        vals.push(qf_conj(free_guard, elim_lra_core(&core)));
                    }
                }
                LraNormNNF::Unit { .. } => vals.push(elim_lra_core(&cur)),
            },
            Op::AfterDisjLeft(rhs) => {
                if vals.last().unwrap().as_const_bool() == Some(true) {
                    *vals.last_mut().unwrap() = QFLinearFormula::verum();
                } else {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(rhs));
                }
            }
            Op::ExitDisj => {
                let r = vals.pop().unwrap();
                let l = vals.pop().unwrap();
                vals.push(qf_disj(l, r));
            }
            Op::ExitConjGuard(guard) => {
                let dep = vals.pop().unwrap();
                vals.push(qf_conj(guard, dep));
            }
        }
    }
    vals.pop().unwrap()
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

    pub fn all_rats_wf(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                QFLinearFormula::Atom(a) => {
                    if !a.all_rats_wf() {
                        return false;
                    }
                }
                QFLinearFormula::Neg(p) => stack.push(p),
                QFLinearFormula::Conj(p, q) | QFLinearFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
    }

    pub fn as_const_bool(&self) -> Option<bool> {
        if !self.all_rats_wf() {
            return None;
        }
        self.as_const_bool_wf()
    }

    pub(crate) fn as_const_bool_wf(&self) -> Option<bool> {
        enum Op<'a> {
            Enter(&'a QFLinearFormula),
            ExitNeg,
            AfterConjLeft(&'a QFLinearFormula),
            ExitConj,
            AfterDisjLeft(&'a QFLinearFormula),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<Option<bool>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFLinearFormula::Atom(a) => vals.push(a.try_eval_const()),
                    QFLinearFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFLinearFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    QFLinearFormula::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let b = vals.pop().unwrap().map(|v| !v);
                    vals.push(b);
                }
                Op::AfterConjLeft(q) => {
                    if *vals.last().unwrap() != Some(false) {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitConj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(match (a, b) {
                        (Some(false), _) | (_, Some(false)) => Some(false),
                        (Some(true), Some(true)) => Some(true),
                        _ => None,
                    });
                }
                Op::AfterDisjLeft(q) => {
                    if *vals.last().unwrap() != Some(true) {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitDisj => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(match (a, b) {
                        (Some(true), _) | (_, Some(true)) => Some(true),
                        (Some(false), Some(false)) => Some(false),
                        _ => None,
                    });
                }
            }
        }
        vals.pop().unwrap()
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                QFLinearFormula::Atom(a) => {
                    req = req.max(a.min_env_len_at_u128(depth));
                }
                QFLinearFormula::Neg(p) => stack.push(p),
                QFLinearFormula::Conj(p, q) | QFLinearFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        req
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub fn min_outer_env_len(&self) -> usize {
        self.min_env_len_at_u128(1)
    }

    pub fn try_eval_rat(&self, env: &[ExactRat]) -> Option<bool> {
        if !self.all_rats_wf()
            || !env.iter().all(exact_rat_is_wf)
            || env.len() < self.min_env_len()
        {
            return None;
        }
        self.eval_rat_wf(env)
    }

    fn eval_rat_wf(&self, env: &[ExactRat]) -> Option<bool> {
        enum Op<'a> {
            Enter(&'a QFLinearFormula),
            ExitNeg,
            AfterConjLeft(&'a QFLinearFormula),
            AfterDisjLeft(&'a QFLinearFormula),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFLinearFormula::Atom(a) => vals.push(a.eval_rat_wf(env)?),
                    QFLinearFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFLinearFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    QFLinearFormula::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let b = vals.pop().unwrap();
                    vals.push(!b);
                }
                Op::AfterConjLeft(q) => {
                    if *vals.last().unwrap() {
                        vals.pop();
                        ops.push(Op::Enter(q));
                    }
                }
                Op::AfterDisjLeft(q) => {
                    if !*vals.last().unwrap() {
                        vals.pop();
                        ops.push(Op::Enter(q));
                    }
                }
            }
        }
        vals.pop()
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> Option<bool> {
        self.try_eval_rat(env)
    }

    pub fn subst_zero(&self, z: &ConstAffineExpr) -> Self {
        let allow_fold = self.all_rats_wf() && z.all_rats_wf();
        struct QfLinVal {
            node: QFLinearFormula,
            const_val: Option<bool>,
        }
        enum Op<'a> {
            Enter(&'a QFLinearFormula),
            ExitNeg,
            AfterConjLeft(&'a QFLinearFormula),
            ExitConj,
            AfterDisjLeft(&'a QFLinearFormula),
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QfLinVal> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFLinearFormula::Atom(a) => {
                        let s = a.subst_zero(z);
                        if allow_fold {
                            if let Some(b) = s.try_eval_const() {
                                vals.push(QfLinVal {
                                    node: QFLinearFormula::from_bool(b),
                                    const_val: Some(b),
                                });
                            } else {
                                vals.push(QfLinVal {
                                    node: QFLinearFormula::Atom(s),
                                    const_val: None,
                                });
                            }
                        } else {
                            vals.push(QfLinVal {
                                node: QFLinearFormula::Atom(s),
                                const_val: None,
                            });
                        }
                    }
                    QFLinearFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFLinearFormula::Conj(p, q) => {
                        ops.push(Op::AfterConjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                    QFLinearFormula::Disj(p, q) => {
                        ops.push(Op::AfterDisjLeft(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let mut p = vals.pop().unwrap();
                    if allow_fold {
                        if let Some(b) = p.const_val {
                            vals.push(QfLinVal {
                                node: QFLinearFormula::from_bool(!b),
                                const_val: Some(!b),
                            });
                            continue;
                        }
                        if let QFLinearFormula::Neg(inner) = &mut p.node {
                            vals.push(QfLinVal {
                                node: std::mem::replace(inner.as_mut(), trivial_qf_linear_leaf()),
                                const_val: None,
                            });
                            continue;
                        }
                    }
                    vals.push(QfLinVal {
                        node: QFLinearFormula::Neg(Box::new(p.node)),
                        const_val: None,
                    });
                }
                Op::AfterConjLeft(q) => {
                    if allow_fold && vals.last().unwrap().const_val == Some(false) {
                        *vals.last_mut().unwrap() = QfLinVal {
                            node: QFLinearFormula::falsum(),
                            const_val: Some(false),
                        };
                    } else {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    if allow_fold {
                        match (p.const_val, q.const_val) {
                            (Some(false), _) | (_, Some(false)) => {
                                vals.push(QfLinVal {
                                    node: QFLinearFormula::falsum(),
                                    const_val: Some(false),
                                });
                            }
                            (Some(true), Some(true)) => {
                                vals.push(QfLinVal {
                                    node: QFLinearFormula::verum(),
                                    const_val: Some(true),
                                });
                            }
                            (Some(true), None) => vals.push(q),
                            (None, Some(true)) => vals.push(p),
                            (None, None) => vals.push(QfLinVal {
                                node: QFLinearFormula::Conj(Box::new(p.node), Box::new(q.node)),
                                const_val: None,
                            }),
                        }
                    } else {
                        vals.push(QfLinVal {
                            node: QFLinearFormula::Conj(Box::new(p.node), Box::new(q.node)),
                            const_val: None,
                        });
                    }
                }
                Op::AfterDisjLeft(q) => {
                    if allow_fold && vals.last().unwrap().const_val == Some(true) {
                        *vals.last_mut().unwrap() = QfLinVal {
                            node: QFLinearFormula::verum(),
                            const_val: Some(true),
                        };
                    } else {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                    }
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    if allow_fold {
                        match (p.const_val, q.const_val) {
                            (Some(true), _) | (_, Some(true)) => {
                                vals.push(QfLinVal {
                                    node: QFLinearFormula::verum(),
                                    const_val: Some(true),
                                });
                            }
                            (Some(false), Some(false)) => {
                                vals.push(QfLinVal {
                                    node: QFLinearFormula::falsum(),
                                    const_val: Some(false),
                                });
                            }
                            (Some(false), None) => vals.push(q),
                            (None, Some(false)) => vals.push(p),
                            (None, None) => vals.push(QfLinVal {
                                node: QFLinearFormula::Disj(Box::new(p.node), Box::new(q.node)),
                                const_val: None,
                            }),
                        }
                    } else {
                        vals.push(QfLinVal {
                            node: QFLinearFormula::Disj(Box::new(p.node), Box::new(q.node)),
                            const_val: None,
                        });
                    }
                }
            }
        }
        vals.pop().unwrap().node
    }

    pub fn boundaries(&self) -> Vec<ConstAffineExpr> {
        let mut out = Vec::new();
        self.collect_boundaries(&mut out);
        out
    }

    fn collect_boundaries(&self, out: &mut Vec<ConstAffineExpr>) {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                QFLinearFormula::Atom(a) => {
                    if let Some(b) = a.boundary() {
                        if !out.contains(&b) {
                            out.push(b);
                        }
                    }
                }
                QFLinearFormula::Neg(p) => stack.push(p),
                QFLinearFormula::Conj(p, q) | QFLinearFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
    }

    /// Symbolic quantifier elimination of variable `0` (`CRV.QFLinearFormula.symbolicElim1`)
    /// using One-Sided NNF Loos–Weispfenning Virtual Substitution (`-∞`, `exact(b)`, `after(b)`),
    /// current-binder conjunction spine factoring, and balanced boolean reduction (zero midpoints).
    pub fn symbolic_elim_1(&self) -> Self {
        if !self.all_rats_wf() {
            return self.clone();
        }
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

    pub fn try_linearize(&self, outer_env: &[ExactRat]) -> Option<BoolLRA> {
        self.linearize(outer_env)
    }

    pub fn linearize(&self, outer_env: &[ExactRat]) -> Option<BoolLRA> {
        if !self.all_rats_wf()
            || !outer_env.iter().all(exact_rat_is_wf)
            || outer_env.len() < self.min_outer_env_len()
        {
            return None;
        }
        self.linearize_wf(outer_env)
    }

    pub(crate) fn linearize_wf(&self, outer_env: &[ExactRat]) -> Option<BoolLRA> {
        enum Op<'a> {
            Enter(&'a QFLinearFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<BoolLRA> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFLinearFormula::Atom(a) => {
                        vals.push(BoolLRA::Atom(a.linearize_wf(outer_env)?))
                    }
                    QFLinearFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QFLinearFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QFLinearFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop()
    }
}

pub fn or_all<I: IntoIterator<Item = QFLinearFormula>>(it: I) -> QFLinearFormula {
    let raw_items: Vec<QFLinearFormula> = it.into_iter().collect();
    if raw_items.is_empty() {
        return QFLinearFormula::falsum();
    }
    if raw_items.iter().any(|f| !f.all_rats_wf()) {
        return reduce_balanced(raw_items, qf_disj);
    }
    let mut items = Vec::new();
    for f in raw_items {
        match f.as_const_bool_wf() {
            Some(true) => return QFLinearFormula::verum(),
            Some(false) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFLinearFormula::falsum()
    } else {
        reduce_balanced(items, qf_disj_wf)
    }
}

pub fn and_all<I: IntoIterator<Item = QFLinearFormula>>(it: I) -> QFLinearFormula {
    let raw_items: Vec<QFLinearFormula> = it.into_iter().collect();
    if raw_items.is_empty() {
        return QFLinearFormula::verum();
    }
    if raw_items.iter().any(|f| !f.all_rats_wf()) {
        return reduce_balanced(raw_items, qf_conj);
    }
    let mut items = Vec::new();
    for f in raw_items {
        match f.as_const_bool_wf() {
            Some(false) => return QFLinearFormula::falsum(),
            Some(true) => {}
            None => items.push(f),
        }
    }
    if items.is_empty() {
        QFLinearFormula::verum()
    } else {
        reduce_balanced(items, qf_conj_wf)
    }
}

verus! {

/// Parametric atom linear in variable `0` after outer variables are instantiated (`ParametricAtom`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct ParametricAtom {
    pub slope: Option<Poly>,
    pub bound: Poly,
    pub op: CmpOp,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
struct ParamSplit {
    slope: Option<Poly>,
    intercept: Poly,
}

#[cfg(verus_keep_ghost)]
type ParamModel = (Option<LraPoly>, LraPoly);

#[derive(Clone, Copy)]
enum ParamOp {
    Add,
    Sub,
    Mul,
}

spec fn param_opt_view(p: Option<Poly>) -> Option<LraPoly> {
    match p { Some(q) => Some(lra_poly_view(q)), None => None }
}

spec fn param_split_view(s: ParamSplit) -> ParamModel {
    (param_opt_view(s.slope),lra_poly_view(s.intercept))
}

spec fn param_opt_split(s: Option<ParamSplit>) -> Option<ParamModel> {
    match s { Some(r) => Some(param_split_view(r)), None => None }
}

spec fn param_combine_model(op: ParamOp, a: ParamModel, b: ParamModel) -> Option<ParamModel> {
    match op {
        ParamOp::Add => {
            let slope = match (a.0,b.0) {
                (None,s) | (s,None) => s,
                (Some(p),Some(q)) => Some(LraPoly::Add(Box::new(p),Box::new(q))),
            };
            Some((slope,LraPoly::Add(Box::new(a.1),Box::new(b.1))))
        },
        ParamOp::Sub => {
            let slope = match (a.0,b.0) {
                (None,None) => None,
                (Some(p),None) => Some(p),
                (None,Some(q)) => Some(LraPoly::Sub(Box::new(LraPoly::Const(0real)),Box::new(q))),
                (Some(p),Some(q)) => Some(LraPoly::Sub(Box::new(p),Box::new(q))),
            };
            Some((slope,LraPoly::Sub(Box::new(a.1),Box::new(b.1))))
        },
        ParamOp::Mul => match (a.0,b.0) {
            (Some(_),Some(_)) => None,
            (None,None) => Some((None,LraPoly::Mul(Box::new(a.1),Box::new(b.1)))),
            (None,Some(q)) => Some((Some(LraPoly::Mul(Box::new(a.1),Box::new(q))),LraPoly::Mul(Box::new(a.1),Box::new(b.1)))),
            (Some(p),None) => Some((Some(LraPoly::Mul(Box::new(b.1),Box::new(p))),LraPoly::Mul(Box::new(b.1),Box::new(a.1)))),
        },
    }
}

spec fn param_join(op: ParamOp, left: Option<ParamModel>, right: Option<ParamModel>) -> Option<ParamModel> {
    match (left,right) {
        (Some(a),Some(b)) => param_combine_model(op,a,b),
        _ => None,
    }
}

spec fn param_split_model(poly: LraPoly) -> Option<ParamModel>
    decreases poly,
{
    match poly {
        LraPoly::Var(k) if k == 0 => Some((Some(LraPoly::Const(1real)),LraPoly::Const(0real))),
        LraPoly::Var(k) => Some((None,LraPoly::Var(k-1))),
        LraPoly::Const(_) | LraPoly::MalformedConst => Some((None,poly)),
        LraPoly::Add(l,r) => param_join(ParamOp::Add,param_split_model(*l),param_split_model(*r)),
        LraPoly::Sub(l,r) => param_join(ParamOp::Sub,param_split_model(*l),param_split_model(*r)),
        LraPoly::Mul(l,r) => param_join(ParamOp::Mul,param_split_model(*l),param_split_model(*r)),
    }
}

enum ParamFrame<'a> {
    Left(ParamOp,&'a Poly),
    Right(ParamOp,ParamSplit),
}

spec fn param_model_from(p: Poly) -> Option<ParamModel> {
    param_split_model(lra_poly_view(p))
}

spec fn param_work(stack: Seq<ParamFrame>, value: Option<ParamModel>) -> Option<ParamModel>
    decreases stack.len(),
{
    if value.is_none() || stack.len()==0 { value } else {
        let rest = stack.drop_last();
        match stack.last() {
            ParamFrame::Left(op,p) => param_work(rest,param_join(op,value,param_model_from(*p))),
            ParamFrame::Right(op,a) => param_work(rest,param_join(op,Some(param_split_view(a)),value)),
        }
    }
}

spec fn param_poly_weight(p: Poly) -> nat
    decreases p,
{
    match p {
        Poly::Add(l,r) | Poly::Sub(l,r) | Poly::Mul(l,r) => 3 + param_poly_weight(*l) + param_poly_weight(*r),
        _ => 1,
    }
}

spec fn param_work_weight(stack: Seq<ParamFrame>) -> nat
    decreases stack.len(),
{
    if stack.len()==0 { 0 } else {
        param_work_weight(stack.drop_last()) + match stack.last() {
            ParamFrame::Left(_,p) => 2+param_poly_weight(*p),
            ParamFrame::Right(_,_) => 1,
        }
    }
}

proof fn lemma_param_push(stack: Seq<ParamFrame>, frame: ParamFrame)
    ensures stack.push(frame).drop_last() == stack, stack.push(frame).last() == frame,
{
    assert(stack.push(frame).drop_last() =~= stack);
}

fn param_combine(op: ParamOp, a: ParamSplit, b: ParamSplit) -> (out: Option<ParamSplit>)
    ensures param_opt_split(out) == param_combine_model(op,param_split_view(a),param_split_view(b)),
{
    reveal_with_fuel(lra_poly_view,3);
    match op {
        ParamOp::Add => {
            let slope = match (a.slope,b.slope) {
                (None,s) | (s,None) => s,
                (Some(p),Some(q)) => Some(Poly::Add(Box::new(p),Box::new(q))),
            };
            Some(ParamSplit {
                slope,
                intercept: Poly::Add(Box::new(a.intercept),Box::new(b.intercept)),
            })
        },
        ParamOp::Sub => {
            let slope = match (a.slope,b.slope) {
                (None,None) => None,
                (Some(p),None) => Some(p),
                (None,Some(q)) => {
                    let zero = ExactRat::zero();
                    assert(0real / 1real == 0real) by (nonlinear_arith);
                    Some(Poly::Sub(Box::new(Poly::Const(zero)),Box::new(q)))
                },
                (Some(p),Some(q)) => Some(Poly::Sub(Box::new(p),Box::new(q))),
            };
            Some(ParamSplit {
                slope, intercept: Poly::Sub(Box::new(a.intercept),Box::new(b.intercept)),
            })
        },
        ParamOp::Mul => match (a.slope,b.slope) {
            (Some(_),Some(_)) => None,
            (None,None) => Some(ParamSplit {
                slope: None,
                intercept: Poly::Mul(Box::new(a.intercept),Box::new(b.intercept)),
            }),
            (None,Some(q)) => Some(ParamSplit {
                slope: Some(Poly::Mul(Box::new(crate::nra_compiler::clone_poly(&a.intercept)),Box::new(q))),
                intercept: Poly::Mul(Box::new(a.intercept),Box::new(b.intercept)),
            }),
            (Some(p),None) => Some(ParamSplit {
                slope: Some(Poly::Mul(Box::new(crate::nra_compiler::clone_poly(&b.intercept)),Box::new(p))),
                intercept: Poly::Mul(Box::new(b.intercept),Box::new(a.intercept)),
            }),
        },
    }
}

spec fn param_slope(p: Option<LraPoly>, env: Seq<real>) -> Option<real> {
    match p { Some(p) => lra_real_poly_eval(p,env), None => Some(0real) }
}

spec fn param_model_eval(model: ParamModel, env: Seq<real>, z: real) -> Option<real> {
    match (param_slope(model.0,env), lra_real_poly_eval(model.1,env)) {
        (Some(a),Some(b)) => Some(a*z+b),
        _ => None,
    }
}

spec fn param_model_need(model: ParamModel, d: nat, cap: nat) -> nat {
    lra_need_max(match model.0 { Some(p) => lra_poly_need(p,d,cap), None => 0 },
        lra_poly_need(model.1,d,cap))
}

spec fn param_model_wf(model: ParamModel) -> bool {
    lra_poly_wf(model.1) && match model.0 { Some(p) => lra_poly_wf(p), None => true }
}

spec fn param_value_op(op: ParamOp, a: Option<real>, b: Option<real>) -> Option<real> {
    match (a,b) {
        (Some(a),Some(b)) => Some(match op {
            ParamOp::Add => a+b,
            ParamOp::Sub => a-b,
            ParamOp::Mul => a*b,
        }),
        _ => None,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_param_combine_model(
    op: ParamOp, a: ParamModel, b: ParamModel, r: ParamModel, env: Seq<real>, z: real, d: nat, cap: nat,
)
    requires param_combine_model(op,a,b) == Some(r),
    ensures
        param_model_eval(r,env,z) == param_value_op(op,param_model_eval(a,env,z),param_model_eval(b,env,z)),
        param_model_need(r,d,cap) == lra_need_max(param_model_need(a,d,cap),param_model_need(b,d,cap)),
        param_model_wf(r) == (param_model_wf(a) && param_model_wf(b)),
{
    reveal_with_fuel(lra_real_poly_eval,3);
    reveal_with_fuel(lra_poly_need,3);
    reveal_with_fuel(lra_poly_wf,3);
    let va = lra_real_poly_eval(a.1,env);
    let vb = lra_real_poly_eval(b.1,env);
    let aa = param_slope(a.0,env);
    let bb = param_slope(b.0,env);
    match op {
        ParamOp::Add => {
            match (a.0,b.0) { (None,None)=>{}, (None,Some(_))=>{}, (Some(_),None)=>{}, (Some(_),Some(_))=>{} }
            assert(param_slope(r.0,env) == param_value_op(ParamOp::Add,aa,bb));
            if let (Some(a),Some(b),Some(c),Some(d)) = (aa,va,bb,vb) {
                assert((a+c)*z+(b+d)==(a*z+b)+(c*z+d)) by (nonlinear_arith);
            }
        },
        ParamOp::Sub => {
            match (a.0,b.0) { (None,None)=>{}, (None,Some(_))=>{}, (Some(_),None)=>{}, (Some(_),Some(_))=>{} }
            assert(param_slope(r.0,env) == param_value_op(ParamOp::Sub,aa,bb));
            if let (Some(a),Some(b),Some(c),Some(d)) = (aa,va,bb,vb) {
                assert((a-c)*z+(b-d)==(a*z+b)-(c*z+d)) by (nonlinear_arith);
            }
        },
        ParamOp::Mul => match (a.0,b.0) {
            (None,None) => {
                if let (Some(b),Some(d)) = (va,vb) {
                    assert(0real*z+b*d==(0real*z+b)*(0real*z+d)) by (nonlinear_arith);
                }
            },
            (None,Some(_)) => {
                assert(param_slope(r.0,env) == param_value_op(ParamOp::Mul,va,bb));
                if let (Some(b),Some(c),Some(d)) = (va,bb,vb) {
                    assert((b*c)*z+b*d==(0real*z+b)*(c*z+d)) by (nonlinear_arith);
                }
            },
            (Some(_),None) => {
                assert(param_slope(r.0,env) == param_value_op(ParamOp::Mul,vb,aa));
                if let (Some(a),Some(b),Some(d)) = (aa,va,vb) {
                    assert((d*a)*z+d*b==(a*z+b)*(0real*z+d)) by (nonlinear_arith);
                }
            },
            (Some(_),Some(_)) => {},
        },
    }
}

proof fn lemma_param_poly(
    p: LraPoly, model: ParamModel, env: Seq<real>, z: real, d: nat, cap: nat,
)
    requires param_split_model(p) == Some(model),
    ensures
        param_model_eval(model,env,z) == lra_real_poly_eval(p,seq![z]+env),
        param_model_need(model,d,cap) == lra_poly_need(p,d+1,cap),
        param_model_wf(model) == lra_poly_wf(p),
    decreases p,
{
    match p {
        LraPoly::Var(v) => {
            let extended = seq![z]+env;
            if v == 0 { assert(extended[0] == z); }
            else if 0 < v < extended.len() { assert(extended[v] == env[v-1]); }
        },
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            let op = if p is Add { ParamOp::Add } else if p is Sub { ParamOp::Sub } else { ParamOp::Mul };
            let a = param_split_model(*l).unwrap();
            let b = param_split_model(*r).unwrap();
            lemma_param_poly(*l,a,env,z,d,cap);
            lemma_param_poly(*r,b,env,z,d,cap);
            lemma_param_combine_model(op,a,b,model,env,z,d,cap);
        },
        _ => {},
    }
}

impl ParamSplit {
    fn decompose(p: &Poly) -> (out: Option<Self>)
        ensures param_opt_split(out) == param_model_from(*p),
    {
        let mut stack = Vec::new();
        let mut next = Some(p);
        let mut value = ParamSplit { slope: None, intercept: Poly::Var(0) };
        loop
            invariant
                param_work(stack@,match next { Some(n) => param_model_from(*n), None => Some(param_split_view(value)) })
                    == param_model_from(*p),
            decreases param_work_weight(stack@) + match next { Some(n)=>param_poly_weight(*n), None=>0nat },
        {
            if let Some(node) = next {
                next = None;
                match node {
                    Poly::Var(k) => {
                        value = if *k == 0 {
                            proof { assert(0real/1real==0real && 1real/1real==1real) by (nonlinear_arith); }
                            ParamSplit { slope: Some(Poly::Const(ExactRat::one())), intercept: Poly::Const(ExactRat::zero()) }
                        } else {
                            ParamSplit { slope: None, intercept: Poly::Var(*k-1) }
                        };
                    },
                    Poly::Const(q) => {
                        value = ParamSplit { slope: None, intercept: Poly::Const(q.clone_rat()) };
                    },
                    Poly::Add(l,r) | Poly::Sub(l,r) | Poly::Mul(l,r) => {
                        let op = if matches!(node,Poly::Add(..)) { ParamOp::Add }
                            else if matches!(node,Poly::Sub(..)) { ParamOp::Sub } else { ParamOp::Mul };
                        let frame = ParamFrame::Left(op,&**r);
                        proof {
                            lemma_param_push(stack@,frame);
                            let m = param_model_from(**l);
                            assert(param_model_from(*node) == param_join(op,m,param_model_from(**r)));
                            if m.is_none() {
                                assert(param_work(stack@.push(frame),m).is_none());
                                assert(param_work(stack@,param_model_from(*node)).is_none());
                            } else {
                                assert(param_work(stack@.push(frame),m) == param_work(stack@,param_model_from(*node)));
                            }
                        }
                        stack.push(frame);
                        next = Some(l);
                    },
                }
            } else if stack.len() > 0 {
                let ghost old = stack@;
                let frame = stack.pop().unwrap();
                assert(old =~= stack@.push(frame));
                proof { lemma_param_push(stack@,frame); }
                match frame {
                    ParamFrame::Left(op,p) => {
                        let step = ParamFrame::Right(op,value);
                        proof {
                            lemma_param_push(stack@,step);
                            let model = param_model_from(*p);
                            let a = Some(param_split_view(value));
                            if model.is_none() {
                                assert(param_join(op,a,model).is_none());
                                assert(param_work(stack@,param_join(op,a,model)).is_none());
                                assert(param_work(stack@.push(step),model).is_none());
                            }
                            assert(param_work(old,a) == param_work(stack@.push(step),model));
                        }
                        stack.push(step);
                        next = Some(p);
                        value = ParamSplit { slope: None, intercept: Poly::Var(0) };
                    },
                    ParamFrame::Right(op,left) => {
                        let ghost a = param_split_view(left);
                        let ghost b = param_split_view(value);
                        let ghost m = param_combine_model(op,a,b);
                        assert(param_work(old,Some(b)) == param_work(stack@,m));
                        value = match param_combine(op,left,value) {
                            Some(s) => s,
                            None => {
                                assert(m.is_none());
                                assert(param_work(stack@,m).is_none());
                                return None;
                            },
                        };
                    },
                }
            } else {
                return Some(value);
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
ghost enum ParamTree {
    Atom(CmpOp,Option<LraPoly>,LraPoly),
    Neg(Box<ParamTree>),
    Conj(Box<ParamTree>,Box<ParamTree>),
    Disj(Box<ParamTree>,Box<ParamTree>),
}

spec fn param_tree_view(p: ParametricMatrix) -> ParamTree
    decreases p,
{
    match p {
        ParametricMatrix::Atom(a) => ParamTree::Atom(a.op,param_opt_view(a.slope),lra_poly_view(a.bound)),
        ParametricMatrix::Neg(p) => ParamTree::Neg(Box::new(param_tree_view(*p))),
        ParametricMatrix::Conj(p,q) => ParamTree::Conj(Box::new(param_tree_view(*p)),Box::new(param_tree_view(*q))),
        ParametricMatrix::Disj(p,q) => ParamTree::Disj(Box::new(param_tree_view(*p)),Box::new(param_tree_view(*q))),
    }
}

spec fn param_model_atom(op: CmpOp, l: LraPoly, r: LraPoly) -> Option<ParamTree> {
    match param_split_model(LraPoly::Sub(Box::new(l),Box::new(r))) {
        Some((slope,intercept)) => Some(ParamTree::Atom(op,slope,
            LraPoly::Sub(Box::new(LraPoly::Const(0real)),Box::new(intercept)))),
        None => None,
    }
}

spec fn param_neg(p: Option<ParamTree>) -> Option<ParamTree> {
    match p { Some(p) => Some(ParamTree::Neg(Box::new(p))), None => None }
}

spec fn param_bool(and: bool, a: Option<ParamTree>, b: Option<ParamTree>) -> Option<ParamTree> {
    match (a,b) {
        (Some(a),Some(b)) => Some(if and { ParamTree::Conj(Box::new(a),Box::new(b)) }
            else { ParamTree::Disj(Box::new(a),Box::new(b)) }),
        _ => None,
    }
}

spec fn param_tree_model(f: LraFormula) -> Option<ParamTree>
    decreases f,
{
    match f {
        LraFormula::Atom(op,l,r) => param_model_atom(op,l,r),
        LraFormula::Unary(LraUnary::Neg,p) => param_neg(param_tree_model(*p)),
        LraFormula::Binary(LraBinary::Conj,p,q) => param_bool(true,param_tree_model(*p),param_tree_model(*q)),
        LraFormula::Binary(LraBinary::Disj,p,q) => param_bool(false,param_tree_model(*p),param_tree_model(*q)),
        _ => None,
    }
}

spec fn param_opt_atom(a: Option<ParametricAtom>) -> Option<ParamTree> {
    match a { Some(a) => Some(param_tree_view(ParametricMatrix::Atom(a))), None => None }
}

fn param_compile_atom(atom: &ArithAtom) -> (out: Option<ParametricAtom>)
    ensures param_opt_atom(out) == param_model_atom(atom.op,lra_poly_view(atom.lhs),lra_poly_view(atom.rhs)),
{
    let lhs = crate::nra_compiler::clone_poly(&atom.lhs);
    let rhs = crate::nra_compiler::clone_poly(&atom.rhs);
    let diff = Poly::Sub(Box::new(lhs),Box::new(rhs));
    let split = ParamSplit::decompose(&diff)?;
    let zero = ExactRat::zero();
    proof { assert(0real / 1real == 0real) by (nonlinear_arith); }
    reveal_with_fuel(lra_poly_view,3);
    Some(ParametricAtom {
        slope: split.slope,
        bound: Poly::Sub(Box::new(Poly::Const(zero)),Box::new(split.intercept)),
        op: atom.op,
    })
}

enum ParamFormulaFrame<'a> {
    Neg,
    Left(bool,&'a CoreFormula),
    Right(bool,ParametricMatrix),
}

spec fn param_tree_at(f: CoreFormula) -> Option<ParamTree> {
    param_tree_model(lra_formula_view(f))
}

spec fn param_formula_cont(stack: Seq<ParamFormulaFrame>, result: Option<ParamTree>) -> Option<ParamTree>
    decreases stack.len(),
{
    if stack.len()==0 || result.is_none() { result } else {
        let rest = stack.drop_last();
        match stack.last() {
            ParamFormulaFrame::Neg => param_formula_cont(rest,param_neg(result)),
            ParamFormulaFrame::Left(and,f) => param_formula_cont(rest,param_bool(and,result,param_tree_at(*f))),
            ParamFormulaFrame::Right(and,l) => param_formula_cont(rest,param_bool(and,Some(param_tree_view(l)),result)),
        }
    }
}

spec fn param_formula_work(f: CoreFormula) -> nat
    decreases f,
{
    match f {
        CoreFormula::Neg(p) => 2+param_formula_work(*p),
        CoreFormula::Conj(p,q)|CoreFormula::Disj(p,q) => 3+param_formula_work(*p)+param_formula_work(*q),
        _ => 1,
    }
}

spec fn param_formula_weight(stack: Seq<ParamFormulaFrame>) -> nat
    decreases stack.len(),
{
    if stack.len()==0 { 0 } else {
        param_formula_weight(stack.drop_last()) + match stack.last() {
            ParamFormulaFrame::Left(_,p) => 2+param_formula_work(*p),
            _ => 1nat,
        }
    }
}

proof fn lemma_param_formula_push(stack: Seq<ParamFormulaFrame>, frame: ParamFormulaFrame)
    ensures stack.push(frame).drop_last() == stack, stack.push(frame).last() == frame,
{
    assert(stack.push(frame).drop_last() =~= stack);
}

spec fn param_opt_tree(p: Option<ParametricMatrix>) -> Option<ParamTree> {
    match p { Some(m) => Some(param_tree_view(m)), None => None }
}

fn param_compile_tree(f: &CoreFormula) -> (out: Option<ParametricMatrix>)
    ensures param_opt_tree(out) == param_tree_at(*f),
{
    let mut stack = Vec::new();
    let mut next = Some(f);
    let mut result = None;
    loop
        invariant
            next.is_none() ==> result.is_some(),
            param_formula_cont(stack@,match next { Some(n) => param_tree_at(*n), None => param_opt_tree(result) })
                == param_tree_at(*f),
        decreases param_formula_weight(stack@) + match next { Some(f)=>param_formula_work(*f),None=>0nat },
    {
        if let Some(node) = next {
            next = None;
            match node {
                CoreFormula::Atom(a) => {
                    let ax = match param_compile_atom(a) {
                        Some(ax) => ax,
                        None => return None,
                    };
                    result = Some(ParametricMatrix::Atom(ax));
                },
                CoreFormula::Neg(p) => {
                    let frame = ParamFormulaFrame::Neg;
                    proof {
                        lemma_param_formula_push(stack@,frame);
                        let m = param_tree_at(**p);
                        assert(param_tree_at(*node) == param_neg(m));
                        assert(param_formula_cont(stack@.push(frame),m) == param_formula_cont(stack@,param_neg(m)));
                    }
                    stack.push(frame);
                    next = Some(p);
                },
                CoreFormula::Conj(p,q) | CoreFormula::Disj(p,q) => {
                    let and = matches!(node,CoreFormula::Conj(..));
                    let frame = ParamFormulaFrame::Left(and,q);
                    proof {
                        lemma_param_formula_push(stack@,frame);
                        let m = param_tree_at(**p);
                        let n = param_tree_at(**q);
                        assert(param_tree_at(*node) == param_bool(and,m,n));
                        assert(param_formula_cont(stack@.push(frame),m) == param_formula_cont(stack@,param_bool(and,m,n)));
                    }
                    stack.push(frame);
                    next = Some(p);
                },
                _ => return None,
            }
        } else if stack.len()>0 {
            let ghost prior = stack@;
            let frame = stack.pop().unwrap();
            assert(prior =~= stack@.push(frame));
            proof { lemma_param_formula_push(stack@,frame); }
            let ghost before = param_opt_tree(result);
            let current = result.take().unwrap();
            match frame {
                ParamFormulaFrame::Neg => result = Some(ParametricMatrix::Neg(Box::new(current))),
                ParamFormulaFrame::Left(and,next_tree) => {
                    let step = ParamFormulaFrame::Right(and,current);
                    proof {
                        lemma_param_formula_push(stack@,step);
                        let tail = param_tree_at(*next_tree);
                        if tail.is_none() {
                            assert(param_bool(and,before,tail).is_none());
                            assert(param_formula_cont(stack@,param_bool(and,before,tail)).is_none());
                            assert(param_formula_cont(stack@.push(step),tail).is_none());
                        }
                        assert(param_formula_cont(prior,before) ==
                            param_formula_cont(stack@.push(step),tail));
                    }
                    stack.push(step);
                    next = Some(next_tree);
                },
                ParamFormulaFrame::Right(and,left) => {
                    result = Some(if and { ParametricMatrix::Conj(Box::new(left),Box::new(current)) }
                        else { ParametricMatrix::Disj(Box::new(left),Box::new(current)) });
                },
            }
        } else {
            return result;
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_param_atom_model(
    op: CmpOp, l: LraPoly, r: LraPoly, a: ParametricAtom, env: Seq<real>, z: real, d: nat, cap: nat,
)
    requires param_model_atom(op,l,r) == Some(param_tree_view(ParametricMatrix::Atom(a))),
    ensures
        lra_real_matrix(ParametricMatrix::Atom(a),env,z)
            == match (lra_real_poly_eval(l,seq![z]+env),lra_real_poly_eval(r,seq![z]+env)) {
                (Some(x),Some(y)) => lra_real_cmp(op,x,y), _ => false,
            },
        lra_matrix_need(ParametricMatrix::Atom(a),d,cap)
            == lra_need_max(lra_poly_need(l,d+1,cap),lra_poly_need(r,d+1,cap)),
        lra_poly_wf(l) && lra_poly_wf(r) ==> lra_matrix_wf(ParametricMatrix::Atom(a)),
{
    let diff = LraPoly::Sub(Box::new(l),Box::new(r));
    let model = param_split_model(diff).unwrap();
    let bound = LraPoly::Sub(Box::new(LraPoly::Const(0real)),Box::new(model.1));
    assert(a.op == op);
    assert(param_opt_view(a.slope) == model.0);
    assert(lra_poly_view(a.bound) == bound);
    lemma_param_poly(diff,model,env,z,d,cap);
    reveal_with_fuel(lra_real_poly_eval,2);
    reveal_with_fuel(lra_poly_need,2);
    reveal_with_fuel(lra_poly_wf,2);
    let va = lra_real_poly_eval(l,seq![z]+env);
    let vb = lra_real_poly_eval(r,seq![z]+env);
    let slope = param_slope(model.0,env);
    let offset = lra_real_poly_eval(model.1,env);
    if let (Some(x),Some(y),Some(a),Some(b)) = (va,vb,slope,offset) {
        assert(x-y == a*z+b);
        let lhs = a*z;
        let rhs = -b;
        match op {
            CmpOp::Eq => assert((x==y) <==> (lhs==rhs)),
            CmpOp::Ne => assert((x!=y) <==> (lhs!=rhs)),
            CmpOp::Lt => assert((x<y) <==> (lhs<rhs)),
            CmpOp::Le => assert((x<=y) <==> (lhs<=rhs)),
            CmpOp::Gt => assert((y<x) <==> (rhs<lhs)),
            CmpOp::Ge => assert((y<=x) <==> (rhs<=lhs)),
        }
    }
}

proof fn lemma_param_matrix_model(
    f: LraFormula, m: ParametricMatrix, t: IndexedTrace, i: int, env: Seq<real>, z: real, lo: int, hi: int, d: nat, cap: nat,
)
    requires param_tree_model(f) == Some(param_tree_view(m)),
    ensures
        lra_real_matrix(m,env,z) == lra_eval_tree(lra_formula_eval_tree(f),t,i,seq![z]+env,lo,hi),
        lra_matrix_need(m,d,cap) == lra_eval_tree_need(lra_formula_eval_tree(f),d+1,cap),
        crate::lra_rqc_philly::lra_formula_wf(f) ==> lra_matrix_wf(m),
    decreases f,
{
    match f {
        LraFormula::Atom(op,l,r) => {
            if let ParametricMatrix::Atom(ref a) = m {
                lemma_param_atom_model(op,l,r,*a,env,z,d,cap);
            } else {
                match m {
                    ParametricMatrix::Neg(_) | ParametricMatrix::Conj(_,_) | ParametricMatrix::Disj(_,_) => {},
                    _ => {},
                }
                assert(false);
            }
        },
        LraFormula::Unary(op,p) => {
            match op {
                LraUnary::Neg => {
                    match m {
                        ParametricMatrix::Neg(ref q) => lemma_param_matrix_model(*p,**q,t,i,env,z,lo,hi,d,cap),
                        _ => {
                            match m { ParametricMatrix::Atom(_) | ParametricMatrix::Conj(_,_) | ParametricMatrix::Disj(_,_) => {}, _ => {} }
                            assert(false);
                        },
                    }
                },
                _ => { assert(false); },
            }
        },
        LraFormula::Binary(op,p,q) => {
            match (op,m) {
                (LraBinary::Conj,ParametricMatrix::Conj(ref a,ref b))
                | (LraBinary::Disj,ParametricMatrix::Disj(ref a,ref b)) => {
                    lemma_param_matrix_model(*p,**a,t,i,env,z,lo,hi,d,cap);
                    lemma_param_matrix_model(*q,**b,t,i,env,z,lo,hi,d,cap);
                },
                _ => {
                    match m { ParametricMatrix::Atom(_) | ParametricMatrix::Neg(_) | ParametricMatrix::Conj(_,_) | ParametricMatrix::Disj(_,_) => {} }
                    assert(false);
                },
            }
        },
        _ => { assert(false); },
    }
}

spec fn parametric_compile_sound(body: CoreFormula, m: ParametricMatrix) -> bool {
    let source = lra_formula_eval_tree(lra_formula_view(CoreFormula::ExR(Box::new(body))));
    &&& (forall|t: IndexedTrace,i: int,env: Seq<real>,lo: int,hi: int|
        #[trigger] lra_eval_tree(LraEvalTree::Matrix(m),t,i,env,lo,hi) == lra_eval_tree(source,t,i,env,lo,hi))
    &&& (forall|depth: nat,cap: nat|
        #[trigger] lra_eval_tree_need(LraEvalTree::Matrix(m), depth, cap) == lra_eval_tree_need(source, depth, cap))
    &&& (core_formula_all_wf_spec(body) ==> lra_matrix_wf(m))
}

#[verifier::spinoff_prover]
proof fn lemma_parametric_compile_sound(body: CoreFormula, m: ParametricMatrix)
    requires param_tree_at(body) == Some(param_tree_view(m)),
    ensures parametric_compile_sound(body,m),
{
    reveal_with_fuel(lra_eval_tree,2);
    let bv = lra_formula_view(body);
    let child = lra_formula_eval_tree(bv);
    let root = lra_formula_eval_tree(lra_formula_view(CoreFormula::ExR(Box::new(body))));
    assert forall|t: IndexedTrace,i: int,env: Seq<real>,lo: int,hi: int|
        #[trigger] lra_eval_tree(LraEvalTree::Matrix(m),t,i,env,lo,hi) == lra_eval_tree(root,t,i,env,lo,hi) by {
        assert(root == LraEvalTree::Unary(LraUnary::ExR,Box::new(child)));
        if lra_eval_tree(LraEvalTree::Matrix(m),t,i,env,lo,hi) {
            let z = choose|z: real| lra_real_matrix(m,env,z);
            lemma_param_matrix_model(bv,m,t,i,env,z,lo,hi,0,0);
            assert(lra_eval_tree(child,t,i,seq![z]+env,lo,hi));
            assert(lra_eval_tree(root,t,i,env,lo,hi));
        }
        if lra_eval_tree(root,t,i,env,lo,hi) {
            let z = choose|z: real| #![trigger Seq::<real>::empty().push(z)]
                lra_eval_tree(child,t,i,seq![z]+env,lo,hi);
            lemma_param_matrix_model(bv,m,t,i,env,z,lo,hi,0,0);
            assert(lra_eval_tree(LraEvalTree::Matrix(m),t,i,env,lo,hi));
        }
    }
    assert forall|d: nat,cap: nat| #[trigger] lra_eval_tree_need(LraEvalTree::Matrix(m),d,cap)
        == lra_eval_tree_need(root,d,cap) by {
        lemma_param_matrix_model(bv,m,arbitrary(),0,Seq::empty(),0real,0,0,d,cap);
    }
    lemma_param_matrix_model(bv,m,arbitrary(),0,Seq::empty(),0real,0,0,0,0);
}

fn compile_parametric_checked(body: &CoreFormula) -> (out: Option<ParametricMatrix>)
    ensures match out { Some(m) => parametric_compile_sound(*body,m), None => true },
{
    let result = param_compile_tree(body);
    proof {
        if let Some(ref m) = result { lemma_parametric_compile_sound(*body,*m); }
    }
    result
}

} // verus!

use crate::nra_rqc::{BoolNRA, UniPolyRat};
#[cfg(verus_keep_ghost)]
use crate::nra_rqc::{bool_nra_linear_spec,bool_nra_wf_spec,bool_nra_eval_spec,nra_eval_poly_spec};

verus! {

spec fn lra_qf_eval(f: QFLinearFormula, env: Seq<real>) -> bool
    decreases f,
{
    match f {
        QFLinearFormula::Atom(a) => match (
            lra_real_poly_eval(lra_affine_poly_view(a.lhs), env),
            lra_real_poly_eval(lra_affine_poly_view(a.rhs), env),
        ) {
            (Some(l), Some(r)) => lra_real_cmp(a.op, l, r),
            _ => false,
        },
        QFLinearFormula::Neg(p) => !lra_qf_eval(*p, env),
        QFLinearFormula::Conj(p, q) => lra_qf_eval(*p, env) && lra_qf_eval(*q, env),
        QFLinearFormula::Disj(p, q) => lra_qf_eval(*p, env) || lra_qf_eval(*q, env),
    }
}

spec fn lra_qf_wf(f: QFLinearFormula) -> bool
    decreases f,
{
    match f {
        QFLinearFormula::Atom(a) => lra_poly_wf(lra_affine_poly_view(a.lhs)) && lra_poly_wf(lra_affine_poly_view(a.rhs)),
        QFLinearFormula::Neg(p) => lra_qf_wf(*p),
        QFLinearFormula::Conj(p, q) | QFLinearFormula::Disj(p, q) => lra_qf_wf(*p) && lra_qf_wf(*q),
    }
}

spec fn lra_qf_need(f: QFLinearFormula, depth: nat, cap: nat) -> nat
    decreases f,
{
    match f {
        QFLinearFormula::Atom(a) => lra_need_max(
            lra_poly_need(lra_affine_poly_view(a.lhs), depth, cap),
            lra_poly_need(lra_affine_poly_view(a.rhs), depth, cap),
        ),
        QFLinearFormula::Neg(p) => lra_qf_need(*p, depth, cap),
        QFLinearFormula::Conj(p, q) | QFLinearFormula::Disj(p, q) =>
            lra_need_max(lra_qf_need(*p, depth, cap), lra_qf_need(*q, depth, cap)),
    }
}

// A projected expression denotes slope * z + intercept. Without a
// projection the same traversal computes a constant over the supplied env.
struct DualValue {
    slope: ExactRat,
    base: ExactRat,
}

impl DualValue {
    spec fn wf(self) -> bool { self.slope.wf() && self.base.wf() }

    spec fn at(self,z:real) -> real {
        lra_rat_value(self.slope.view_rat()) * z + lra_rat_value(self.base.view_rat())
    }
}

spec fn dual_result(r:Option<DualValue>,z:real) -> Option<real> {
    match r {Some(v)=>Some(v.at(z)),None=>None}
}

spec fn dual_valid(r:Option<DualValue>) -> bool {
    match r {Some(v)=>v.wf(),None=>true}
}

fn dual_const(q:&ExactRat) -> (v:DualValue)
    requires q.wf(),
    ensures v.wf(), forall|z:real| #[trigger] v.at(z)==lra_rat_value(q.view_rat()),
{
    let zero=ExactRat::zero();
    assert(lra_rat_value(zero.view_rat())==0real) by (nonlinear_arith)
        requires zero.view_rat()==crate::num::rat_zero();
    DualValue{slope:zero,base:q.clone_rat()}
}

fn dual_variable() -> (v:DualValue)
    ensures v.wf(), forall|z:real| #[trigger] v.at(z)==z,
{
    let one=ExactRat::one();
    let zero=ExactRat::zero();
    assert(lra_rat_value(zero.view_rat())==0real) by (nonlinear_arith)
        requires zero.view_rat()==crate::num::rat_zero();
    assert(lra_rat_value(one.view_rat())==1real) by (nonlinear_arith)
        requires one.view_rat()==(1int,1int);
    DualValue{slope:one,base:zero}
}

fn dual_add(a:&ExactRat,b:&ExactRat,sub:bool) -> (out:ExactRat)
    requires a.wf(),b.wf(),
    ensures out.wf(),lra_rat_value(out.view_rat())==
        if sub {lra_rat_value(a.view_rat())-lra_rat_value(b.view_rat())}
        else {lra_rat_value(a.view_rat())+lra_rat_value(b.view_rat())},
{
    let c=if sub {a.sub(b)} else {a.add(b)};
    proof {
        let x=a.view_rat();
        let y=b.view_rat();
        crate::locality::lemma_time_shift(x,y);
        let raw=if sub {crate::num::rat_sub(x,y)} else {crate::num::rat_add(x,y)};
        crate::locality::lemma_real_fraction_order(c.view_rat(),raw);
    }
    c
}

fn dual_mul(a:&ExactRat,b:&ExactRat) -> (out:ExactRat)
    requires a.wf(),b.wf(),
    ensures out.wf(),lra_rat_value(out.view_rat())==lra_rat_value(a.view_rat())*lra_rat_value(b.view_rat()),
{
    let c=a.mul(b);
    proof {
        let x=a.view_rat();
        let y=b.view_rat();
        crate::nra_interval_filter::lemma_fraction_arith(x,y);
        crate::locality::lemma_real_fraction_order(c.view_rat(),crate::num::rat_mul(x,y));
    }
    c
}

spec fn dual_op(a:Option<real>,b:Option<real>,sub:bool) -> Option<real> {
    match (a,b) {(Some(x),Some(y))=>Some(if sub {x-y} else {x+y}),_=>None}
}

fn dual_join(l:Option<DualValue>,r:Option<DualValue>,sub:bool) -> (out:Option<DualValue>)
    requires dual_valid(l),dual_valid(r),
    ensures dual_valid(out),
        forall|z:real| #[trigger] dual_result(out,z)==dual_op(dual_result(l,z),dual_result(r,z),sub),
{
    match (l,r) {
        (Some(a),Some(b))=>{
            let m=dual_add(&a.slope,&b.slope,sub);
            let c=dual_add(&a.base,&b.base,sub);
            let v=DualValue{slope:m,base:c};
            proof {
                let x=lra_rat_value(a.slope.view_rat());
                let y=lra_rat_value(b.slope.view_rat());
                assert forall|z:real| #[trigger] v.at(z)==(if sub {a.at(z)-b.at(z)} else {a.at(z)+b.at(z)}) by {
                    assert((x+y)*z==x*z+y*z && (x-y)*z==x*z-y*z) by (nonlinear_arith);
                }
            }
            Some(v)
        },
        _=>None,
    }
}

spec fn dual_scale_spec(a:ExactRat,v:Option<real>) -> Option<real> {
    match v {Some(y)=>Some(lra_rat_value(a.view_rat())*y),None=>None}
}

fn dual_scale(a:&ExactRat,b:Option<DualValue>) -> (out:Option<DualValue>)
    requires a.wf(),dual_valid(b),
    ensures dual_valid(out),
        forall|z:real| #[trigger] dual_result(out,z)==dual_scale_spec(*a,dual_result(b,z)),
{
    if let Some(b)=b {
        let m=dual_mul(a,&b.slope);
        let c=dual_mul(a,&b.base);
        let v=DualValue{slope:m,base:c};
        proof {
            let k=lra_rat_value(a.view_rat());
            let x=lra_rat_value(b.slope.view_rat());
            let y=lra_rat_value(b.base.view_rat());
            assert forall|z:real| #[trigger] v.at(z)==k*b.at(z) by {
                assert((k*x)*z+k*y==k*(x*z+y)) by (nonlinear_arith);
            }
        }
        Some(v)
    } else {None}
}

enum DualFrame<'a> {
    Scale(&'a ExactRat),
    Left(bool, &'a ConstAffineExpr),
    Right(bool, Option<DualValue>),
}

spec fn dual_env(e:Seq<real>,bind:bool,z:real) -> Seq<real> {
    if bind {seq![z]+e} else {e}
}

spec fn dual_model(p:ConstAffineExpr,e:Seq<real>,bind:bool,z:real) -> Option<real> {
    lra_real_poly_eval(lra_affine_poly_view(p),dual_env(e,bind,z))
}

spec fn dual_frame_wf(f:DualFrame) -> bool {
    match f {
        DualFrame::Scale(q)=>q.wf(),
        DualFrame::Left(_,p)=>lra_poly_wf(lra_affine_poly_view(*p)),
        DualFrame::Right(_,v)=>dual_valid(v),
    }
}

spec fn dual_stack_wf(s:Seq<DualFrame>) -> bool
    decreases s.len(),
{
    s.len()==0 || (dual_frame_wf(s.last()) && dual_stack_wf(s.drop_last()))
}

spec fn dual_cost(s:Seq<DualFrame>) -> nat
    decreases s.len(),
{
    if s.len()==0 {0} else {dual_cost(s.drop_last())+match s.last() {
        DualFrame::Left(_,q)=>3*affine_rats_wf_size(*q)+2,
        _=>1nat,
    }}
}

spec fn dual_apply(frame:DualFrame,b:Option<real>,e:Seq<real>,bind:bool,z:real) -> Option<real> {
    match frame {
        DualFrame::Scale(q)=>dual_scale_spec(*q,b),
        DualFrame::Left(sub,q)=>dual_op(b,dual_model(*q,e,bind,z),sub),
        DualFrame::Right(sub,p)=>dual_op(dual_result(p,z),b,sub),
    }
}

spec fn dual_continue(s:Seq<DualFrame>,b:Option<real>,e:Seq<real>,bind:bool,z:real) -> Option<real>
    decreases s.len(),
{
    if s.len()==0 {b} else {dual_continue(s.drop_last(),dual_apply(s.last(),b,e,bind,z),e,bind,z)}
}

proof fn lemma_dual_push(s:Seq<DualFrame>,frame:DualFrame)
    ensures
        dual_stack_wf(s.push(frame))==(dual_stack_wf(s) && dual_frame_wf(frame)),
        dual_cost(s.push(frame))==dual_cost(s)+match frame {
            DualFrame::Left(_,q)=>3*affine_rats_wf_size(*q)+2,
            _=>1nat,
        },
        forall|b:Option<real>,e:Seq<real>,bind:bool,z:real| #[trigger] dual_continue(s.push(frame),b,e,bind,z)==
            dual_continue(s,dual_apply(frame,b,e,bind,z),e,bind,z),
{
    assert(s.push(frame).drop_last() =~= s);
    assert(s.push(frame).last()==frame);
}

spec fn dual_current(next:Option<&ConstAffineExpr>,v:Option<DualValue>,e:Seq<real>,bind:bool,z:real) -> Option<real> {
    match next {Some(m)=>dual_model(*m,e,bind,z),None=>dual_result(v,z)}
}

fn dual_lookup(slot:usize,env:&[ExactRat],bind:bool) -> (out:Option<DualValue>)
    requires env_rat_wf(env@),
    ensures dual_valid(out),
        forall|z:real| #[trigger] dual_result(out,z)==dual_model(ConstAffineExpr::Var(slot),core_lra_real_env(env@),bind,z),
{
    if bind && slot==0 {return Some(dual_variable());}
    let index=if bind {slot-1} else {slot};
    if index>=env.len() {return None;}
    let v=dual_const(&env[index]);
    proof {
        let e=core_lra_real_env(env@);
        assert forall|z:real| #[trigger] v.at(z)==dual_model(ConstAffineExpr::Var(slot),e,bind,z).unwrap() by {
            assert(dual_env(e,bind,z)[slot as int]==e[index as int]);
        }
    }
    Some(v)
}

#[verifier::spinoff_prover]
fn dual_expression(root:&ConstAffineExpr,env:&[ExactRat],bind:bool) -> (out:Option<DualValue>)
    requires env_rat_wf(env@),lra_poly_wf(lra_affine_poly_view(*root)),
    ensures dual_valid(out),
        forall|z:real| #[trigger] dual_result(out,z)==dual_model(*root,core_lra_real_env(env@),bind,z),
{
    let mut stack:Vec<DualFrame> = Vec::new();
    let mut next=Some(root);
    let mut result:Option<DualValue> = None;
    let ghost e=core_lra_real_env(env@);
    loop
        invariant
            e==core_lra_real_env(env@), env_rat_wf(env@),
            dual_stack_wf(stack@),
            match next {Some(m)=>lra_poly_wf(lra_affine_poly_view(*m)),None=>dual_valid(result)},
            forall|z:real| #[trigger] dual_continue(stack@,dual_current(next,result,e,bind,z),e,bind,z)
                ==dual_model(*root,e,bind,z),
        decreases dual_cost(stack@)+match next {Some(m)=>3*affine_rats_wf_size(*m),None=>0nat},
    {
        let ghost prior=stack@;
        let ghost before=next;
        let ghost previous=result;
        if let Some(node)=next {
            next=None;
            match node {
                ConstAffineExpr::Const(q)=>result=Some(dual_const(q)),
                ConstAffineExpr::Var(i)=>result=dual_lookup(*i,env,bind),
                ConstAffineExpr::Smul(c,p)=>{
                    proof { reveal_with_fuel(lra_poly_wf,2); }
                    let frame=DualFrame::Scale(c);
                    proof { lemma_dual_push(stack@,frame); }
                    stack.push(frame);
                    next=Some(&**p);
                },
                ConstAffineExpr::Add(p,q)|ConstAffineExpr::Sub(p,q)=>{
                    let sub=matches!(node,ConstAffineExpr::Sub(_,_));
                    let frame=DualFrame::Left(sub,&**q);
                    proof { lemma_dual_push(stack@,frame); }
                    stack.push(frame);
                    next=Some(&**p);
                },
            }
        } else {
            if stack.len()==0 {
                assert forall|z:real| #[trigger] dual_result(result,z)==dual_model(*root,e,bind,z) by {
                    assert(dual_continue(prior,dual_current(next,result,e,bind,z),e,bind,z)==dual_model(*root,e,bind,z));
                }
                return result;
            }
            let frame=stack.pop().unwrap();
            proof { assert(prior =~= stack@.push(frame)); lemma_dual_push(stack@,frame); }
            match frame {
                DualFrame::Scale(c)=>result=dual_scale(c,result),
                DualFrame::Left(sub,q)=>{
                    let r=DualFrame::Right(sub,result);
                    proof { lemma_dual_push(stack@,r); }
                    stack.push(r);
                    next=Some(q);
                    result=None;
                },
                DualFrame::Right(sub,left)=>result=dual_join(left,result,sub),
            }
        }
        assert forall|z:real| #[trigger] dual_continue(stack@,dual_current(next,result,e,bind,z),e,bind,z)
                ==dual_model(*root,e,bind,z) by {
            reveal_with_fuel(lra_real_poly_eval,2);
            assert(dual_continue(prior,dual_current(before,previous,e,bind,z),e,bind,z)==dual_model(*root,e,bind,z));
            assert(dual_continue(stack@,dual_current(next,result,e,bind,z),e,bind,z)
                ==dual_continue(prior,dual_current(before,previous,e,bind,z),e,bind,z));
        }
    }
}

proof fn lemma_dual_difference(a:real,b:real,c:real,d:real,z:real,op:CmpOp)
    ensures lra_real_cmp(op,a*z+b,c*z+d)==lra_real_cmp(op,(a-c)*z,d-b),
{
    assert((a-c)*z==a*z-c*z) by (nonlinear_arith);
    match op {
        CmpOp::Eq=>{},CmpOp::Ne=>{},CmpOp::Le=>{},CmpOp::Ge=>{},CmpOp::Lt=>{},CmpOp::Gt=>{},
    }
}

fn dual_projected_test(atom:&ConstAffineAtom,env:&[ExactRat]) -> (out:BoolNRA)
    requires env_rat_wf(env@),lra_qf_wf(QFLinearFormula::Atom(*atom)),
    ensures linear_ready(out),
        forall|z:real| #[trigger] bool_nra_eval_spec(out,z)==
            lra_qf_eval(QFLinearFormula::Atom(*atom),seq![z]+core_lra_real_env(env@)),
{
    let l=dual_expression(&atom.lhs,env,true);
    let r=dual_expression(&atom.rhs,env,true);
    let out=match (l,r) {
        (Some(a),Some(b))=>{
            let m=dual_add(&a.slope,&b.slope,true);
            let k=dual_add(&b.base,&a.base,true);
            linear_test(m,k,atom.op)
        },
        _=>BoolNRA::Guard(false),
    };
    proof {
        let e=core_lra_real_env(env@);
        assert forall|z:real| #[trigger] bool_nra_eval_spec(out,z)==
            lra_qf_eval(QFLinearFormula::Atom(*atom),seq![z]+e) by {
            assert(dual_result(l,z)==dual_model(atom.lhs,e,true,z));
            assert(dual_result(r,z)==dual_model(atom.rhs,e,true,z));
            if let (Some(a),Some(b))=(l,r) {
                lemma_dual_difference(lra_rat_value(a.slope.view_rat()),lra_rat_value(a.base.view_rat()),
                    lra_rat_value(b.slope.view_rat()),lra_rat_value(b.base.view_rat()),z,atom.op);
            }
        }
    }
    out
}

fn dual_closed_test(atom:&ConstAffineAtom,env:&[ExactRat]) -> (b:bool)
    requires env_rat_wf(env@),lra_qf_wf(QFLinearFormula::Atom(*atom)),
    ensures b==lra_qf_eval(QFLinearFormula::Atom(*atom),core_lra_real_env(env@)),
{
    let l=dual_expression(&atom.lhs,env,false);
    let r=dual_expression(&atom.rhs,env,false);
    proof {
        let e=core_lra_real_env(env@);
        assert(dual_result(l,0real)==dual_model(atom.lhs,e,false,0real));
        assert(dual_result(r,0real)==dual_model(atom.rhs,e,false,0real));
    }
    match (l,r) {
        (Some(a),Some(b))=>{
            proof {
                crate::locality::lemma_real_fraction_order(a.base.view_rat(),b.base.view_rat());
                crate::locality::lemma_real_fraction_order(b.base.view_rat(),a.base.view_rat());
            }
            atom.op.eval_rat(&a.base,&b.base)
        },
        _=>false,
    }
}

enum DualBoolFrame<'a> {
    Neg,
    Left(bool, &'a QFLinearFormula),
}

spec fn dual_bool_stack_wf(s:Seq<DualBoolFrame>) -> bool
    decreases s.len(),
{
    s.len()==0 || (dual_bool_stack_wf(s.drop_last()) && match s.last() {
        DualBoolFrame::Neg=>true,
        DualBoolFrame::Left(_,p)=>lra_qf_wf(*p),
    })
}

spec fn dual_bool_cost(s:Seq<DualBoolFrame>) -> nat
    decreases s.len(),
{
    if s.len()==0 {0} else {dual_bool_cost(s.drop_last())+match s.last() {
        DualBoolFrame::Left(_,q)=>2*linear_qf_size(*q)+1,
        _=>1nat,
    }}
}

spec fn dual_bool_apply(f:DualBoolFrame,b:bool,e:Seq<real>) -> bool {
    match f {
        DualBoolFrame::Neg=>!b,
        DualBoolFrame::Left(and,q)=>linear_combine(and,b,lra_qf_eval(*q,e)),
    }
}

spec fn dual_bool_cont(s:Seq<DualBoolFrame>,b:bool,e:Seq<real>) -> bool
    decreases s.len(),
{
    if s.len()==0 {b} else {dual_bool_cont(s.drop_last(),dual_bool_apply(s.last(),b,e),e)}
}

proof fn lemma_dual_bool_push(s:Seq<DualBoolFrame>,f:DualBoolFrame)
    ensures
        dual_bool_stack_wf(s.push(f))==(dual_bool_stack_wf(s) && match f {
            DualBoolFrame::Neg=>true,
            DualBoolFrame::Left(_,q)=>lra_qf_wf(*q),
        }),
        dual_bool_cost(s.push(f))==dual_bool_cost(s)+match f {
            DualBoolFrame::Left(_,q)=>2*linear_qf_size(*q)+1,
            _=>1nat,
        },
        forall|v:bool,e:Seq<real>| #[trigger] dual_bool_cont(s.push(f),v,e)==
            dual_bool_cont(s,dual_bool_apply(f,v,e),e),
{
    assert(s.push(f).drop_last() =~= s);
    assert(s.push(f).last()==f);
}

#[verifier::spinoff_prover]
fn dual_closed_eval(root:&QFLinearFormula,env:&[ExactRat]) -> (out:bool)
    requires env_rat_wf(env@),lra_qf_wf(*root),
    ensures out==lra_qf_eval(*root,core_lra_real_env(env@)),
{
    let mut stack:Vec<DualBoolFrame> = Vec::new();
    let mut next=Some(root);
    let mut result=false;
    let ghost e=core_lra_real_env(env@);
    loop
        invariant
            e==core_lra_real_env(env@),env_rat_wf(env@),
            dual_bool_stack_wf(stack@),
            next.is_some() ==> lra_qf_wf(*next.unwrap()),
            dual_bool_cont(stack@,match next {Some(q)=>lra_qf_eval(*q,e),None=>result},e)
                ==lra_qf_eval(*root,e),
        decreases dual_bool_cost(stack@)+match next {Some(m)=>2*linear_qf_size(*m),None=>0nat},
    {
        if let Some(node)=next {
            next=None;
            match node {
                QFLinearFormula::Atom(a)=>result=dual_closed_test(a,env),
                QFLinearFormula::Neg(p)=>{
                    let f=DualBoolFrame::Neg;
                    proof { lemma_dual_bool_push(stack@,f); }
                    stack.push(f);
                    next=Some(&**p);
                },
                QFLinearFormula::Conj(p,q)|QFLinearFormula::Disj(p,q)=>{
                    let and=matches!(node,QFLinearFormula::Conj(_,_));
                    let f=DualBoolFrame::Left(and,&**q);
                    proof { lemma_dual_bool_push(stack@,f); }
                    stack.push(f);
                    next=Some(&**p);
                },
            }
        } else {
            if stack.len()==0 { return result; }
            let ghost prior=stack@;
            let f=stack.pop().unwrap();
            proof { assert(prior =~= stack@.push(f)); lemma_dual_bool_push(stack@,f); }
            match f {
                DualBoolFrame::Neg=>result=!result,
                DualBoolFrame::Left(and,q)=>if result==and { next=Some(q); },
            }
        }
    }
}


spec fn linear_ready(p:BoolNRA) -> bool {
    bool_nra_wf_spec(p) && bool_nra_linear_spec(p)
}

proof fn lemma_linear_difference(a:real,b:real,op:CmpOp)
    ensures lra_real_cmp(op,a,b) == crate::nra_rqc::cmp_holds_sign_spec(op,
        if a-b<0real { crate::nra_rqc::Sign3::Neg }
        else if a-b==0real { crate::nra_rqc::Sign3::Zero }
        else { crate::nra_rqc::Sign3::Pos }),
{
    match op {
        CmpOp::Eq => {}, CmpOp::Ne => {}, CmpOp::Lt => {},
        CmpOp::Le => {}, CmpOp::Gt => {}, CmpOp::Ge => {},
    }
}

// Encode a*z op b as [-b, a] in the verified univariate decision procedure.
fn linear_test(a: ExactRat, b: ExactRat, op: CmpOp) -> (p: BoolNRA)
    requires a.wf(),b.wf(),
    ensures linear_ready(p),
        forall|z:real| #[trigger] bool_nra_eval_spec(p,z)
            == lra_real_cmp(op,lra_rat_value(a.view_rat())*z,lra_rat_value(b.view_rat())),
{
    let c=b.neg();
    let mut coeffs=Vec::new();
    coeffs.push(c);
    coeffs.push(a);
    let ghost s=coeffs@;
    let out=BoolNRA::Atom{poly:UniPolyRat{coeffs},op};
    proof {
        let neg=crate::num::rat_neg(b.view_rat());
        crate::locality::lemma_real_fraction_order(c.view_rat(),neg);
        assert(lra_rat_value(crate::num::rat_neg(b.view_rat()))== -lra_rat_value(b.view_rat())) by (nonlinear_arith)
            requires b.wf();
        assert(s.drop_first()[0]==a);
        assert(s.drop_first().drop_first().len()==0);
        assert forall|z:real| #[trigger] bool_nra_eval_spec(out,z) ==
            lra_real_cmp(op,lra_rat_value(a.view_rat())*z,lra_rat_value(b.view_rat())) by {
            reveal_with_fuel(nra_eval_poly_spec,3);
            let slope=lra_rat_value(a.view_rat());
            let intercept=lra_rat_value(b.view_rat());
            assert(z*slope==slope*z) by (nonlinear_arith);
            assert(nra_eval_poly_spec(s,z)==slope*z-intercept);
            lemma_linear_difference(slope*z,intercept,op);
        }
    }
    out
}

fn linear_matrix_leaf(atom:&ParametricAtom,env:&[ExactRat]) -> (out:BoolNRA)
    requires env_rat_wf(env@), lra_matrix_wf(ParametricMatrix::Atom(*atom)),
    ensures linear_ready(out),
        forall|z:real| #[trigger] bool_nra_eval_spec(out,z)
            == lra_real_matrix(ParametricMatrix::Atom(*atom),core_lra_real_env(env@),z),
{
    let a=match &atom.slope {
        Some(p)=>match p.eval_rat_wf(env) {
            Some(a)=>a,
            None=>return BoolNRA::Guard(false),
        },
        None=>{ let a=ExactRat::zero(); assert(lra_rat_value(a.view_rat())==0real) by (nonlinear_arith) requires a.view_rat()==crate::num::rat_zero(); a },
    };
    let b=match atom.bound.eval_rat_wf(env) {
        Some(b)=>b,
        None=>return BoolNRA::Guard(false),
    };
    linear_test(a,b,atom.op)
}

#[derive(Clone, Copy)]
enum LinearInput<'a> {
    Matrix(&'a ParametricMatrix),
    Projected(&'a QFLinearFormula),
}

spec fn linear_qf_size(f:QFLinearFormula) -> nat
    decreases f,
{
    match f {
        QFLinearFormula::Atom(_)=>1,
        QFLinearFormula::Neg(p)=>1+linear_qf_size(*p),
        QFLinearFormula::Conj(p,q)|QFLinearFormula::Disj(p,q)=>1+linear_qf_size(*p)+linear_qf_size(*q),
    }
}

spec fn linear_size(f:LinearInput) -> nat {
    match f {
        LinearInput::Matrix(m)=>matrix_rats_wf_size(*m),
        LinearInput::Projected(p)=>linear_qf_size(*p),
    }
}

spec fn linear_wf(f:LinearInput) -> bool {
    match f {
        LinearInput::Matrix(m)=>lra_matrix_wf(*m),
        LinearInput::Projected(p)=>lra_qf_wf(*p),
    }
}

spec fn linear_eval(f:LinearInput,e:Seq<real>,z:real) -> bool {
    match f {
        LinearInput::Matrix(m)=>lra_real_matrix(*m,e,z),
        LinearInput::Projected(p)=>lra_qf_eval(*p,seq![z]+e),
    }
}

enum LinearFrame<'a> {
    Neg,
    Left(bool, LinearInput<'a>),
    Right(bool, BoolNRA),
}

spec fn linear_combine(and:bool,p:bool,q:bool) -> bool {
    if and {p && q} else {p || q}
}

spec fn linear_frame_wf(frame:LinearFrame) -> bool {
    match frame {
        LinearFrame::Neg=>true,
        LinearFrame::Left(_,p)=>linear_wf(p),
        LinearFrame::Right(_,p)=>linear_ready(p),
    }
}

spec fn linear_stack_wf(s:Seq<LinearFrame>) -> bool
    decreases s.len(),
{
    s.len()==0 || (linear_frame_wf(s.last()) && linear_stack_wf(s.drop_last()))
}

spec fn linear_cost(s:Seq<LinearFrame>) -> nat
    decreases s.len(),
{
    if s.len()==0 {0} else {linear_cost(s.drop_last())+match s.last() {
        LinearFrame::Left(_,q)=>3*linear_size(q)+2,
        _=>1nat,
    }}
}

spec fn linear_apply(frame:LinearFrame,b:bool,e:Seq<real>,z:real) -> bool {
    match frame {
        LinearFrame::Neg=>!b,
        LinearFrame::Left(and,q)=>linear_combine(and,b,linear_eval(q,e,z)),
        LinearFrame::Right(and,p)=>linear_combine(and,bool_nra_eval_spec(p,z),b),
    }
}

spec fn linear_continue(s:Seq<LinearFrame>,b:bool,e:Seq<real>,z:real) -> bool
    decreases s.len(),
{
    if s.len()==0 {b} else {linear_continue(s.drop_last(),linear_apply(s.last(),b,e,z),e,z)}
}

proof fn lemma_linear_push(s:Seq<LinearFrame>,frame:LinearFrame)
    ensures
        linear_stack_wf(s.push(frame))==(linear_stack_wf(s) && linear_frame_wf(frame)),
        linear_cost(s.push(frame))==linear_cost(s)+match frame {
            LinearFrame::Left(_,q)=>3*linear_size(q)+2,
            _=>1nat,
        },
        forall|b:bool,e:Seq<real>,z:real| #[trigger] linear_continue(s.push(frame),b,e,z)==
            linear_continue(s,linear_apply(frame,b,e,z),e,z),
{
    assert(s.push(frame).drop_last() =~= s);
    assert(s.push(frame).last()==frame);
}

spec fn linear_result(next:Option<LinearInput>,result:Option<BoolNRA>,e:Seq<real>,z:real) -> bool {
    match next {Some(m)=>linear_eval(m,e,z),None=>bool_nra_eval_spec(result.unwrap(),z)}
}

// The frame stack records the surrounding Boolean context for all real
// choices of the bound variable, including the two unbounded cells.
#[verifier::spinoff_prover]
fn linear_matrix(root:LinearInput,env:&[ExactRat]) -> (out:BoolNRA)
    requires env_rat_wf(env@),linear_wf(root),
    ensures linear_ready(out),
        forall|z:real| #[trigger] bool_nra_eval_spec(out,z)==linear_eval(root,core_lra_real_env(env@),z),
{
    let mut stack:Vec<LinearFrame> = Vec::new();
    let mut next=Some(root);
    let mut result:Option<BoolNRA> = None;
    let ghost e=core_lra_real_env(env@);
    loop
        invariant
            e==core_lra_real_env(env@), env_rat_wf(env@),
            linear_stack_wf(stack@),
            match next {Some(m)=>linear_wf(m),None=>result.is_some() && linear_ready(result.unwrap())},
            forall|z:real| #[trigger] linear_continue(stack@,linear_result(next,result,e,z),e,z)
                ==linear_eval(root,e,z),
        decreases linear_cost(stack@)+match next {Some(m)=>3*linear_size(m),None=>0nat},
    {
        let ghost prior=stack@;
        let ghost before=next;
        let ghost previous=result;
        if let Some(node)=next {
            next=None;
            match node {
                LinearInput::Matrix(ParametricMatrix::Atom(a))=>{
                    let leaf=linear_matrix_leaf(a,env);
                    result=Some(leaf);
                },
                LinearInput::Matrix(ParametricMatrix::Neg(p))=>{
                    let frame=LinearFrame::Neg;
                    proof { lemma_linear_push(stack@,frame); }
                    stack.push(frame);
                    next=Some(LinearInput::Matrix(&**p));
                },
                LinearInput::Matrix(ParametricMatrix::Conj(p,q)|ParametricMatrix::Disj(p,q))=>{
                    let and=matches!(node,LinearInput::Matrix(ParametricMatrix::Conj(_,_)));
                    let frame=LinearFrame::Left(and,LinearInput::Matrix(&**q));
                    proof { lemma_linear_push(stack@,frame); }
                    stack.push(frame);
                    next=Some(LinearInput::Matrix(&**p));
                },
                LinearInput::Projected(QFLinearFormula::Atom(a))=>{
                    let leaf=dual_projected_test(a,env);
                    result=Some(leaf);
                },
                LinearInput::Projected(QFLinearFormula::Neg(p))=>{
                    let frame=LinearFrame::Neg;
                    proof { lemma_linear_push(stack@,frame); }
                    stack.push(frame);
                    next=Some(LinearInput::Projected(&**p));
                },
                LinearInput::Projected(QFLinearFormula::Conj(p,q)|QFLinearFormula::Disj(p,q))=>{
                    let and=matches!(node,LinearInput::Projected(QFLinearFormula::Conj(_,_)));
                    let frame=LinearFrame::Left(and,LinearInput::Projected(&**q));
                    proof { lemma_linear_push(stack@,frame); }
                    stack.push(frame);
                    next=Some(LinearInput::Projected(&**p));
                },
            }
        } else {
            let val=result.unwrap();
            if stack.len()==0 {
                assert forall|z:real| #[trigger] bool_nra_eval_spec(val,z)==linear_eval(root,e,z) by {
                    assert(linear_continue(prior,linear_result(next,result,e,z),e,z)==linear_eval(root,e,z));
                }
                return val;
            }
            let frame=stack.pop().unwrap();
            proof { assert(prior =~= stack@.push(frame)); lemma_linear_push(stack@,frame); }
            match frame {
                LinearFrame::Neg=>result=Some(BoolNRA::Neg(Box::new(val))),
                LinearFrame::Left(and,q)=>{
                    let r=LinearFrame::Right(and,val);
                    proof { lemma_linear_push(stack@,r); }
                    stack.push(r);
                    next=Some(q);
                    result=None;
                },
                LinearFrame::Right(and,left)=>{
                    result=Some(if and {BoolNRA::Conj(Box::new(left),Box::new(val))}
                        else {BoolNRA::Disj(Box::new(left),Box::new(val))});
                },
            }
        }
        assert forall|z:real| #[trigger] linear_continue(stack@,linear_result(next,result,e,z),e,z)
                ==linear_eval(root,e,z) by {
            assert(linear_continue(prior,linear_result(before,previous,e,z),e,z)==linear_eval(root,e,z));
            assert(linear_continue(stack@,linear_result(next,result,e,z),e,z)
                ==linear_continue(prior,linear_result(before,previous,e,z),e,z));
        }
    }
}

fn linear_matrix_decide(m:LinearInput,env:&[ExactRat]) -> (answer:bool)
    requires env_rat_wf(env@),linear_wf(m),
    ensures answer==(exists|z:real| linear_eval(m,core_lra_real_env(env@),z)),
{
    let f=linear_matrix(m,env);
    let answer=crate::nra_rqc::decide_linear_1(&f);
    proof {
        if exists|z:real| linear_eval(m,core_lra_real_env(env@),z) {
            let z=choose|z:real| linear_eval(m,core_lra_real_env(env@),z);
            assert(bool_nra_eval_spec(f,z));
        }
    }
    answer
}

} // verus!

impl ParametricAtom {
    pub fn compile(atom: &ArithAtom) -> Option<Self> {
        param_compile_atom(atom)
    }

    pub fn all_rats_wf(&self) -> bool {
        self.slope.as_ref().is_none_or(Poly::all_rats_wf) && self.bound.all_rats_wf()
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        self.slope
            .as_ref()
            .map_or(0, |p| p.min_env_len_at_u128(depth))
            .max(self.bound.min_env_len_at_u128(depth))
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub(crate) fn instantiate_wf(&self, env: &[ExactRat]) -> Option<LinearAtom1D> {
        let a = match &self.slope {
            Some(p) => p.eval_rat_wf(env)?,
            None => ExactRat::zero(),
        };
        let b = self.bound.eval_rat_wf(env)?;
        Some(LinearAtom1D { a, b, op: self.op })
    }

    pub fn try_instantiate(&self, env: &[ExactRat]) -> Option<LinearAtom1D> {
        if !self.all_rats_wf()
            || !env.iter().all(exact_rat_is_wf)
            || env.len() < self.min_env_len()
        {
            return None;
        }
        self.instantiate_wf(env)
    }

    pub fn instantiate(&self, env: &[ExactRat]) -> Option<LinearAtom1D> {
        self.try_instantiate(env)
    }
}

verus! {

pub enum ParametricMatrix {
    Atom(ParametricAtom),
    Neg(Box<ParametricMatrix>),
    Conj(Box<ParametricMatrix>, Box<ParametricMatrix>),
    Disj(Box<ParametricMatrix>, Box<ParametricMatrix>),
}

} // verus!

fn trivial_parametric_matrix_leaf() -> ParametricMatrix {
    ParametricMatrix::Atom(ParametricAtom {
        slope: None,
        bound: Poly::Var(0),
        op: CmpOp::Eq,
    })
}

impl_iter_ast! {
    ty: ParametricMatrix,
    eq: true,
    dummy: trivial_parametric_matrix_leaf(),
    leaves_tuple: [Atom],
    leaves_struct: [],
    unary: [Neg],
    unary_scalar: [],
    binary: [Conj, Disj],
    binary_scalar: [],
}

impl ParametricMatrix {
    pub fn compile(f: &CoreFormula) -> Option<Self> {
        compile_parametric_checked(f)
    }

    pub fn all_rats_wf(&self) -> bool {
        matrix_rats_wf_check(self)
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                ParametricMatrix::Atom(a) => req = req.max(a.min_env_len_at_u128(depth)),
                ParametricMatrix::Neg(p) => stack.push(p),
                ParametricMatrix::Conj(p, q) | ParametricMatrix::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        req
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub fn try_instantiate(&self, env: &[ExactRat]) -> Option<BoolLRA> {
        if !self.all_rats_wf()
            || !env.iter().all(exact_rat_is_wf)
            || env.len() < self.min_env_len()
        {
            return None;
        }
        self.instantiate_wf(env)
    }

    pub(crate) fn instantiate_wf(&self, env: &[ExactRat]) -> Option<BoolLRA> {
        enum Op<'a> {
            Enter(&'a ParametricMatrix),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<BoolLRA> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ParametricMatrix::Atom(a) => vals.push(BoolLRA::Atom(a.instantiate_wf(env)?)),
                    ParametricMatrix::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    ParametricMatrix::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    ParametricMatrix::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(BoolLRA::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop()
    }

    pub fn instantiate(&self, env: &[ExactRat]) -> Option<BoolLRA> {
        self.try_instantiate(env)
    }
}

verus! {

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

} // verus!

impl_iter_ast! {
    ty: QueryPlan,
    eq: true,
    dummy: QueryPlan::Tp(0),
    leaves_tuple: [Atom, Tp],
    leaves_struct: [Rel { rel, args }],
    unary: [Neg, Adom, Project],
    unary_scalar: [Prev, Once, Next, Eventually],
    binary: [Conj, Disj],
    binary_scalar: [Since, Until],
}

/// Expand a relation occurrence into a finite disjunction over active tuples (`CRV.instantiateRel`).
pub fn instantiate_rel(
    trace: &IndexedTrace,
    i: usize,
    positive: bool,
    rel: &str,
    args: &[ConstAffineExpr],
) -> QFLinearFormula {
    let tuples = trace.snapshots()[i].tuples_for(rel);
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
        qf_neg(disj)
    }
}

impl QueryPlan {
    pub fn is_wf(&self) -> bool {
        affine_query_wf_check(self)
    }

    pub fn instantiate(&self, trace: &IndexedTrace, i: usize) -> QFLinearFormula {
        enum Op<'a> {
            Enter(&'a QueryPlan, usize),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitAdom,
            ExitProject,
            ExitOnce(usize),
            ExitEventually(usize),
            ExitSinceBranch,
            ExitUntilBranch,
            ExitAndAll(usize),
            ExitOrAll(usize),
        }
        let mut ops = vec![Op::Enter(self, i)];
        let mut vals: Vec<QFLinearFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, cur_i) => match node {
                    QueryPlan::Atom(_) | QueryPlan::Rel { .. } | QueryPlan::Tp(_) => {
                        vals.push(instantiate_lra_leaf(node, trace, cur_i));
                    }
                    QueryPlan::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p, cur_i));
                    }
                    QueryPlan::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q, cur_i));
                        ops.push(Op::Enter(p, cur_i));
                    }
                    QueryPlan::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q, cur_i));
                        ops.push(Op::Enter(p, cur_i));
                    }
                    QueryPlan::Adom(p) => {
                        ops.push(Op::ExitAdom);
                        ops.push(Op::Enter(p, cur_i));
                    }
                    QueryPlan::Project(p) => {
                        ops.push(Op::ExitProject);
                        ops.push(Op::Enter(p, cur_i));
                    }
                    QueryPlan::Prev(interval, p) => {
                        if cur_i > 0 {
                            let delta = trace.ts()[cur_i].sub(&trace.ts()[cur_i - 1]);
                            if interval.contains(&delta) {
                                ops.push(Op::Enter(p, cur_i - 1));
                            } else {
                                vals.push(QFLinearFormula::falsum());
                            }
                        } else {
                            vals.push(QFLinearFormula::falsum());
                        }
                    }
                    QueryPlan::Next(interval, p) => {
                        if cur_i + 1 < trace.ts().len() {
                            let delta = trace.ts()[cur_i + 1].sub(&trace.ts()[cur_i]);
                            if interval.contains(&delta) {
                                ops.push(Op::Enter(p, cur_i + 1));
                            } else {
                                vals.push(QFLinearFormula::falsum());
                            }
                        } else {
                            vals.push(QFLinearFormula::falsum());
                        }
                    }
                    QueryPlan::Once(interval, p) => {
                        let range = crate::ast_macros::past_window_range(trace.ts(), interval, cur_i);
                        if range.is_empty() {
                            vals.push(QFLinearFormula::falsum());
                        } else {
                            ops.push(Op::ExitOnce(range.len()));
                            for j in range.rev() {
                                ops.push(Op::Enter(p, j));
                            }
                        }
                    }
                    QueryPlan::Eventually(interval, p) => {
                        let range =
                            crate::ast_macros::future_window_range(trace.ts(), interval, cur_i);
                        if range.is_empty() {
                            vals.push(QFLinearFormula::falsum());
                        } else {
                            ops.push(Op::ExitEventually(range.len()));
                            for j in range.rev() {
                                ops.push(Op::Enter(p, j));
                            }
                        }
                    }
                    QueryPlan::Since(interval, p, q) => {
                        let range = crate::ast_macros::past_window_range(trace.ts(), interval, cur_i);
                        if range.is_empty() {
                            vals.push(QFLinearFormula::falsum());
                        } else {
                            ops.push(Op::ExitOrAll(range.len()));
                            for j in range.rev() {
                                ops.push(Op::ExitSinceBranch);
                                ops.push(Op::ExitAndAll(cur_i - j));
                                for k in ((j + 1)..=cur_i).rev() {
                                    ops.push(Op::Enter(p, k));
                                }
                                ops.push(Op::Enter(q, j));
                            }
                        }
                    }
                    QueryPlan::Until(interval, p, q) => {
                        let range =
                            crate::ast_macros::future_window_range(trace.ts(), interval, cur_i);
                        if range.is_empty() {
                            vals.push(QFLinearFormula::falsum());
                        } else {
                            ops.push(Op::ExitOrAll(range.len()));
                            for j in range.rev() {
                                ops.push(Op::ExitUntilBranch);
                                ops.push(Op::ExitAndAll(j - cur_i));
                                for k in (cur_i..j).rev() {
                                    ops.push(Op::Enter(p, k));
                                }
                                ops.push(Op::Enter(q, j));
                            }
                        }
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(QFLinearFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFLinearFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QFLinearFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitAdom => {
                    let inner = vals.pop().unwrap();
                    let adom_vals = trace.active_domain_values();
                    vals.push(or_all(
                        adom_vals
                            .into_iter()
                            .map(|v| inner.subst_zero(&ConstAffineExpr::Const(v))),
                    ));
                }
                Op::ExitProject => {
                    let inner = vals.pop().unwrap();
                    vals.push(inner.symbolic_elim_1());
                }
                Op::ExitOnce(count) | Op::ExitEventually(count) | Op::ExitOrAll(count) => {
                    let split = vals.len() - count;
                    let terms: Vec<_> = vals.drain(split..).collect();
                    vals.push(or_all(terms));
                }
                Op::ExitAndAll(count) => {
                    let split = vals.len() - count;
                    let terms: Vec<_> = vals.drain(split..).collect();
                    vals.push(and_all(terms));
                }
                Op::ExitSinceBranch | Op::ExitUntilBranch => {
                    let mids = vals.pop().unwrap();
                    let right = vals.pop().unwrap();
                    vals.push(QFLinearFormula::Conj(Box::new(right), Box::new(mids)));
                }
            }
        }
        vals.pop().unwrap()
    }

    pub(crate) fn min_env_len_at_u128(&self, base_depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![(self, base_depth)];
        while let Some((node, depth)) = stack.pop() {
            match node {
                QueryPlan::Atom(a) => {
                    req = req.max(a.min_env_len_at_u128(depth));
                }
                QueryPlan::Rel { args, .. } => {
                    for arg in args {
                        req = req.max(arg.min_env_len_at_u128(depth));
                    }
                }
                QueryPlan::Tp(v) => {
                    req = req.max(var_req_at_depth(*v, depth));
                }
                QueryPlan::Neg(p)
                | QueryPlan::Prev(_, p)
                | QueryPlan::Once(_, p)
                | QueryPlan::Next(_, p)
                | QueryPlan::Eventually(_, p) => stack.push((p, depth)),
                QueryPlan::Conj(p, q)
                | QueryPlan::Disj(p, q)
                | QueryPlan::Since(_, p, q)
                | QueryPlan::Until(_, p, q) => {
                    stack.push((q, depth));
                    stack.push((p, depth));
                }
                QueryPlan::Adom(p) | QueryPlan::Project(p) => {
                    stack.push((p, depth.saturating_add(1)));
                }
            }
        }
        req
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }

    pub fn eval_local(
        &self,
        trace: &IndexedTrace,
        i: usize,
        env: &[ExactRat],
    ) -> Option<(bool, RqcTierUsed)> {
        if !self.is_wf()
            || !trace.is_wf()
            || i >= trace.ts().len()
            || !env.iter().all(exact_rat_is_wf)
            || env.len() < self.min_env_len()
        {
            return None;
        }
        match self {
            QueryPlan::Project(inner) => {
                let lra = inner.instantiate(trace, i).linearize_wf(env)?;
                Some(tiered_decide_1(&lra))
            }
            _ => {
                let qf = self.instantiate(trace, i);
                Some((
                    qf.eval_rat_wf(env)?,
                    RqcTierUsed::Helly {
                        scanned_excl: false,
                    },
                ))
            }
        }
    }
}

verus! {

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

} // verus!

fn trivial_exec_query_leaf() -> ExecutableQuery {
    ExecutableQuery::Affine(QueryPlan::Tp(0))
}

impl_iter_ast! {
    ty: ExecutableQuery,
    eq: true,
    dummy: trivial_exec_query_leaf(),
    leaves_tuple: [Affine, Parametric],
    leaves_struct: [],
    unary: [Neg, Adom],
    unary_scalar: [Prev, Next, Once, Eventually],
    binary: [Conj, Disj],
    binary_scalar: [Since, Until],
}

impl ExecutableQuery {
    pub(crate) fn min_env_len_at_u128(&self, base_depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![(self, base_depth)];
        while let Some((node, depth)) = stack.pop() {
            match node {
                ExecutableQuery::Affine(p) => {
                    req = req.max(p.min_env_len_at_u128(depth));
                }
                ExecutableQuery::Parametric(m) => {
                    req = req.max(m.min_env_len_at_u128(depth));
                }
                ExecutableQuery::Neg(p)
                | ExecutableQuery::Prev(_, p)
                | ExecutableQuery::Next(_, p)
                | ExecutableQuery::Once(_, p)
                | ExecutableQuery::Eventually(_, p) => stack.push((p, depth)),
                ExecutableQuery::Conj(p, q)
                | ExecutableQuery::Disj(p, q)
                | ExecutableQuery::Since(_, p, q)
                | ExecutableQuery::Until(_, p, q) => {
                    stack.push((q, depth));
                    stack.push((p, depth));
                }
                ExecutableQuery::Adom(p) => stack.push((p, depth.saturating_add(1))),
            }
        }
        req
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
    }
}

impl ExecutableQuery {
    pub fn is_wf(&self) -> bool {
        lra_query_is_wf(self)
    }
}

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompileError {
    NonAffineProduct,
    MalformedInterval,
    UnboundedHorizon,
    UnguardedAdom,
}

pub open spec fn env_rat_wf(env: Seq<ExactRat>) -> bool {
    forall|k: int| 0 <= k < env.len() ==> (#[trigger] env[k]).wf()
}

pub open spec fn lra_query_wf_spec(q: ExecutableQuery) -> bool {
    lra_eval_tree_wf(lra_query_eval_tree(q))
}

spec fn affine_rats_wf_size(node: ConstAffineExpr) -> nat
    decreases node,
{
    match node {
        ConstAffineExpr::Add(p, q)
        | ConstAffineExpr::Sub(p, q) => 1 + affine_rats_wf_size(*p) + affine_rats_wf_size(*q),
        ConstAffineExpr::Smul(_, p) => 1 + affine_rats_wf_size(*p),
        _ => 1,
    }
}

spec fn affine_rats_wf_work_size(work: Seq<&ConstAffineExpr>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { affine_rats_wf_work_size(work.drop_last()) + affine_rats_wf_size(*work.last()) }
}

spec fn affine_rats_wf_pending(work: Seq<&ConstAffineExpr>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { affine_rats_wf_pending(work.drop_last()) && lra_poly_wf(lra_affine_poly_view(*work.last())) }
}

proof fn lemma_affine_rats_wf_push(work: Seq<&ConstAffineExpr>, node: &ConstAffineExpr)
    ensures
        affine_rats_wf_pending(work.push(node)) == (affine_rats_wf_pending(work) && lra_poly_wf(lra_affine_poly_view(*node))),
        affine_rats_wf_work_size(work.push(node)) == affine_rats_wf_work_size(work) + affine_rats_wf_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

fn affine_rats_wf_check(root: &ConstAffineExpr) -> (b: bool)
    ensures
        b == lra_poly_wf(lra_affine_poly_view(*root)),
{
    let mut work: Vec<&ConstAffineExpr> = Vec::new();
    work.push(root);
    proof { lemma_affine_rats_wf_push(Seq::empty(), root); }
    while work.len() > 0
        invariant affine_rats_wf_pending(work@) == lra_poly_wf(lra_affine_poly_view(*root)),
        decreases affine_rats_wf_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_affine_rats_wf_push(remaining, node);
        }
        match node {
            ConstAffineExpr::Const(c) => {
                if !exact_rat_is_wf(c) { return false; }
            }
            ConstAffineExpr::Var(_) => {}
            ConstAffineExpr::Add(p, q)
            | ConstAffineExpr::Sub(p, q) => {
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_affine_rats_wf_push(remaining, q);
                    lemma_affine_rats_wf_push(remaining.push(q), p);
                }
            }
            ConstAffineExpr::Smul(c, p) => {
                proof {
                    reveal_with_fuel(lra_poly_wf, 2);
                    assert(lra_poly_wf(lra_affine_poly_view(*node)) ==
                        (c.wf() && lra_poly_wf(lra_affine_poly_view(**p))));
                }
                if !exact_rat_is_wf(c) { return false; }
                let p = &**p;
                work.push(p);
                proof { lemma_affine_rats_wf_push(remaining, p); }
            }
        }
    }
    true
}

spec fn matrix_rats_wf_size(node: ParametricMatrix) -> nat
    decreases node,
{
    match node {
        ParametricMatrix::Neg(p) => 1 + matrix_rats_wf_size(*p),
        ParametricMatrix::Conj(p, q)
        | ParametricMatrix::Disj(p, q) => 1 + matrix_rats_wf_size(*p) + matrix_rats_wf_size(*q),
        _ => 1,
    }
}

spec fn matrix_rats_wf_work_size(work: Seq<&ParametricMatrix>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { matrix_rats_wf_work_size(work.drop_last()) + matrix_rats_wf_size(*work.last()) }
}

spec fn matrix_rats_wf_pending(work: Seq<&ParametricMatrix>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { matrix_rats_wf_pending(work.drop_last()) && lra_matrix_wf(*work.last()) }
}

proof fn lemma_matrix_rats_wf_push(work: Seq<&ParametricMatrix>, node: &ParametricMatrix)
    ensures
        matrix_rats_wf_pending(work.push(node)) == (matrix_rats_wf_pending(work) && lra_matrix_wf(*node)),
        matrix_rats_wf_work_size(work.push(node)) == matrix_rats_wf_work_size(work) + matrix_rats_wf_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

fn matrix_rats_wf_check(root: &ParametricMatrix) -> (b: bool)
    ensures
        b == lra_matrix_wf(*root),
{
    let mut work: Vec<&ParametricMatrix> = Vec::new();
    work.push(root);
    proof { lemma_matrix_rats_wf_push(Seq::empty(), root); }
    while work.len() > 0
        invariant matrix_rats_wf_pending(work@) == lra_matrix_wf(*root),
        decreases matrix_rats_wf_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_matrix_rats_wf_push(remaining, node);
        }
        match node {
            ParametricMatrix::Atom(a) => {
                if let Some(p) = &a.slope {
                    if !p.all_rats_wf() { return false; }
                }
                if !a.bound.all_rats_wf() { return false; }
            }
            ParametricMatrix::Neg(p) => {
                let p = &**p;
                work.push(p);
                proof { lemma_matrix_rats_wf_push(remaining, p); }
            }
            ParametricMatrix::Conj(p, q)
            | ParametricMatrix::Disj(p, q) => {
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_matrix_rats_wf_push(remaining, q);
                    lemma_matrix_rats_wf_push(remaining.push(q), p);
                }
            }
        }
    }
    true
}

spec fn affine_query_wf(q: QueryPlan) -> bool {
    lra_eval_tree_wf(lra_affine_eval_tree(q))
}

proof fn lemma_affine_relation_wf_at(rel: Seq<char>, args: Seq<LraPoly>, k: int)
    requires
        lra_eval_tree_wf(LraEvalTree::Rel(rel, args)),
        0 <= k < args.len(),
    ensures
        lra_poly_wf(args[k]),
{
    assert(lra_rel_args_wf(args));
    assert(lra_poly_wf(args[k]));
}

fn affine_args_rats_wf(args: &[ConstAffineExpr]) -> (b: bool)
    ensures
        b == (forall|k: int| 0 <= k < args@.len() ==> #[trigger] lra_poly_wf(lra_affine_poly_view(args@[k]))),
{
    let mut k = 0usize;
    while k < args.len()
        invariant
            k <= args@.len(),
            forall|i: int| 0 <= i < k ==> #[trigger] lra_poly_wf(lra_affine_poly_view(args@[i])),
        decreases args@.len() - k,
    {
        if !affine_rats_wf_check(&args[k]) {
            return false;
        }
        k += 1;
    }
    true
}

spec fn affine_query_wf_size(node: QueryPlan) -> nat
    decreases node,
{
    match node {
        QueryPlan::Neg(p)
        | QueryPlan::Adom(p)
        | QueryPlan::Project(p) | QueryPlan::Prev(_, p)
        | QueryPlan::Once(_, p)
        | QueryPlan::Next(_, p)
        | QueryPlan::Eventually(_, p) => 1 + affine_query_wf_size(*p),
        QueryPlan::Conj(p, q)
        | QueryPlan::Disj(p, q) | QueryPlan::Since(_, p, q)
        | QueryPlan::Until(_, p, q) => 1 + affine_query_wf_size(*p) + affine_query_wf_size(*q),
        _ => 1,
    }
}

spec fn affine_query_wf_work_size(work: Seq<&QueryPlan>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { affine_query_wf_work_size(work.drop_last()) + affine_query_wf_size(*work.last()) }
}

spec fn affine_query_wf_pending(work: Seq<&QueryPlan>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { affine_query_wf_pending(work.drop_last()) && affine_query_wf(*work.last()) }
}

proof fn lemma_affine_query_wf_push(work: Seq<&QueryPlan>, node: &QueryPlan)
    ensures
        affine_query_wf_pending(work.push(node)) == (affine_query_wf_pending(work) && affine_query_wf(*node)),
        affine_query_wf_work_size(work.push(node)) == affine_query_wf_work_size(work) + affine_query_wf_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

fn affine_query_wf_check(root: &QueryPlan) -> (b: bool)
    ensures
        b == affine_query_wf(*root),
{
    let mut work: Vec<&QueryPlan> = Vec::new();
    work.push(root);
    proof { lemma_affine_query_wf_push(Seq::empty(), root); }
    while work.len() > 0
        invariant affine_query_wf_pending(work@) == affine_query_wf(*root),
        decreases affine_query_wf_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_affine_query_wf_push(remaining, node);
        }
        match node {
            QueryPlan::Atom(a) => {
                if !affine_rats_wf_check(&a.lhs) || !affine_rats_wf_check(&a.rhs) { return false; }
            }
            QueryPlan::Rel { rel: _rel, args } => {
                let good = affine_args_rats_wf(args.as_slice());
                proof {
                    let mapped = Seq::new(args@.len(), |k: int| lra_affine_poly_view(args@[k]));
                    assert(mapped.len() == args@.len());
                    assert(lra_affine_eval_tree(*node) == LraEvalTree::Rel(_rel@, mapped));
                    assert(affine_query_wf(*node) == lra_eval_tree_wf(lra_affine_eval_tree(*node)));
                    if good {
                        assert forall|k: int| 0 <= k < mapped.len()
                            implies #[trigger] lra_poly_wf(mapped[k]) by {
                            assert(mapped[k] == lra_affine_poly_view(args@[k]));
                        }
                        assert(lra_eval_tree_wf(LraEvalTree::Rel(_rel@, mapped)));
                    } else {
                        let k = choose|k: int| 0 <= k < args@.len()
                            && !#[trigger] lra_poly_wf(lra_affine_poly_view(args@[k]));
                        assert(mapped[k] == lra_affine_poly_view(args@[k]));
                        assert(!lra_poly_wf(mapped[k]));
                        if lra_eval_tree_wf(LraEvalTree::Rel(_rel@, mapped)) {
                            lemma_affine_relation_wf_at(_rel@, mapped, k);
                            assert(false);
                        }
                    }
                }
                if !good { return false; }
            }
            QueryPlan::Tp(_) => {}
            QueryPlan::Neg(p)
            | QueryPlan::Adom(p)
            | QueryPlan::Project(p) => {
                let p = &**p;
                work.push(p);
                proof { lemma_affine_query_wf_push(remaining, p); }
            }
            QueryPlan::Conj(p, q)
            | QueryPlan::Disj(p, q) => {
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_affine_query_wf_push(remaining, q);
                    lemma_affine_query_wf_push(remaining.push(q), p);
                }
            }
            QueryPlan::Prev(iv, p)
            | QueryPlan::Once(iv, p)
            | QueryPlan::Next(iv, p)
            | QueryPlan::Eventually(iv, p) => {
                if !iv.is_well_formed() { return false; }
                let p = &**p;
                work.push(p);
                proof { lemma_affine_query_wf_push(remaining, p); }
            }
            QueryPlan::Since(iv, p, q)
            | QueryPlan::Until(iv, p, q) => {
                if !iv.is_well_formed() { return false; }
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_affine_query_wf_push(remaining, q);
                    lemma_affine_query_wf_push(remaining.push(q), p);
                }
            }
        }
    }
    true
}

spec fn lra_query_wf_size(node: ExecutableQuery) -> nat
    decreases node,
{
    match node {
        ExecutableQuery::Neg(p)
        | ExecutableQuery::Adom(p) | ExecutableQuery::Prev(_, p)
        | ExecutableQuery::Once(_, p)
        | ExecutableQuery::Next(_, p)
        | ExecutableQuery::Eventually(_, p) => 1 + lra_query_wf_size(*p),
        ExecutableQuery::Conj(p, q)
        | ExecutableQuery::Disj(p, q) | ExecutableQuery::Since(_, p, q)
        | ExecutableQuery::Until(_, p, q) => 1 + lra_query_wf_size(*p) + lra_query_wf_size(*q),
        _ => 1,
    }
}

spec fn lra_query_wf_work_size(work: Seq<&ExecutableQuery>) -> nat
    decreases work.len(),
{
    if work.len() == 0 { 0 }
    else { lra_query_wf_work_size(work.drop_last()) + lra_query_wf_size(*work.last()) }
}

spec fn lra_query_wf_pending(work: Seq<&ExecutableQuery>) -> bool
    decreases work.len(),
{
    if work.len() == 0 { true }
    else { lra_query_wf_pending(work.drop_last()) && lra_query_wf_spec(*work.last()) }
}

proof fn lemma_lra_query_wf_push(work: Seq<&ExecutableQuery>, node: &ExecutableQuery)
    ensures
        lra_query_wf_pending(work.push(node)) == (lra_query_wf_pending(work) && lra_query_wf_spec(*node)),
        lra_query_wf_work_size(work.push(node)) == lra_query_wf_work_size(work) + lra_query_wf_size(*node),
{
    assert(work.push(node).drop_last() =~= work);
    assert(work.push(node).last() == node);
}

pub fn lra_query_is_wf(q: &ExecutableQuery) -> (b: bool)
    ensures
        b == lra_query_wf_spec(*q),
{
    let mut work: Vec<&ExecutableQuery> = Vec::new();
    work.push(q);
    proof { lemma_lra_query_wf_push(Seq::empty(), q); }
    while work.len() > 0
        invariant lra_query_wf_pending(work@) == lra_query_wf_spec(*q),
        decreases lra_query_wf_work_size(work@),
    {
        let ghost before = work@;
        let node = work.pop().unwrap();
        let ghost remaining = work@;
        proof {
            assert(before =~= remaining.push(node));
            lemma_lra_query_wf_push(remaining, node);
        }
        match node {
            ExecutableQuery::Affine(plan) => {
                if !affine_query_wf_check(plan) { return false; }
            }
            ExecutableQuery::Parametric(matrix) => {
                if !matrix_rats_wf_check(matrix) { return false; }
            }
            ExecutableQuery::Neg(p)
            | ExecutableQuery::Adom(p) => {
                let p = &**p;
                work.push(p);
                proof { lemma_lra_query_wf_push(remaining, p); }
            }
            ExecutableQuery::Conj(p, q)
            | ExecutableQuery::Disj(p, q) => {
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_lra_query_wf_push(remaining, q);
                    lemma_lra_query_wf_push(remaining.push(q), p);
                }
            }
            ExecutableQuery::Prev(iv, p)
            | ExecutableQuery::Once(iv, p)
            | ExecutableQuery::Next(iv, p)
            | ExecutableQuery::Eventually(iv, p) => {
                if !iv.is_well_formed() { return false; }
                let p = &**p;
                work.push(p);
                proof { lemma_lra_query_wf_push(remaining, p); }
            }
            ExecutableQuery::Since(iv, p, q)
            | ExecutableQuery::Until(iv, p, q) => {
                if !iv.is_well_formed() { return false; }
                let p = &**p;
                let q = &**q;
                work.push(q);
                work.push(p);
                proof {
                    lemma_lra_query_wf_push(remaining, q);
                    lemma_lra_query_wf_push(remaining.push(q), p);
                }
            }
        }
    }
    true
}

/// Error returned by fallible LRA/NRA formula/plan evaluation when either the input trace
/// fails well-formedness/bounds checks (`IndexedTrace::is_wf`, `anchor < ts.len()`),
/// `env` contains non-well-formed rationals (`den <= 0`), the plan fails well-formedness,
/// or formula compilation preconditions fail.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NraEvalError {
    MalformedTrace,
    MalformedEnv,
    InvalidPlan,
    Compile(CompileError),
}

/// Trace-independent CTRA plan paired with certified past and future horizon bounds (`CRV.CTRAPlan`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct CTRAPlan {
    pub(crate) body: ExecutableQuery,
    pub(crate) past: ExactRat,
    pub(crate) future: ExactRat,
}

pub(crate) fn build_lra_ctra(body: ExecutableQuery, past: ExactRat, future: ExactRat)
    -> (out: CTRAPlan)
    ensures
        out.body_spec() == body,
        out.past_spec() == past,
        out.future_spec() == future,
{
    CTRAPlan { body, past, future }
}

impl CTRAPlan {
    pub closed spec fn body_spec(&self) -> ExecutableQuery {
        self.body
    }

    pub closed spec fn past_spec(&self) -> ExactRat {
        self.past
    }

    pub closed spec fn future_spec(&self) -> ExactRat {
        self.future
    }

    pub fn body(&self) -> (res: &ExecutableQuery)
        ensures
            *res == self.body_spec(),
    {
        &self.body
    }

    pub fn past(&self) -> (res: &ExactRat)
        ensures
            *res == self.past_spec(),
    {
        &self.past
    }

    pub fn future(&self) -> (res: &ExactRat)
        ensures
            *res == self.future_spec(),
    {
        &self.future
    }

    pub open spec fn wf(&self) -> bool {
        lra_query_wf_spec(self.body_spec())
            && self.past_spec().wf()
            && self.future_spec().wf()
            && crate::num::rat_le(crate::num::rat_zero(), self.past_spec().view_rat())
            && crate::num::rat_le(crate::num::rat_zero(), self.future_spec().view_rat())
    }
}

/// Shared interpretation of rational environments as real valuations.
pub open spec fn core_lra_real_env(env: Seq<ExactRat>) -> Seq<real> {
    Seq::new(env.len(), |i: int| lra_rat_value(env[i].view_rat()))
}

enum LraAffineCloneFrame<'a> {
    Left(bool, &'a ConstAffineExpr),
    Right(bool, ConstAffineExpr),
    Scale(&'a ExactRat),
}

spec fn lra_affine_clone_combine(frame:LraAffineCloneFrame,value:ConstAffineExpr) -> ConstAffineExpr {
    match frame {
        LraAffineCloneFrame::Left(true,r) => ConstAffineExpr::Add(Box::new(value),Box::new(*r)),
        LraAffineCloneFrame::Left(false,r) => ConstAffineExpr::Sub(Box::new(value),Box::new(*r)),
        LraAffineCloneFrame::Right(true,l) => ConstAffineExpr::Add(Box::new(l),Box::new(value)),
        LraAffineCloneFrame::Right(false,l) => ConstAffineExpr::Sub(Box::new(l),Box::new(value)),
        LraAffineCloneFrame::Scale(c) => ConstAffineExpr::Smul(*c,Box::new(value)),
    }
}

spec fn lra_affine_clone_finish(stack:Seq<LraAffineCloneFrame>,value:ConstAffineExpr) -> ConstAffineExpr
    decreases stack.len(),
{
    if stack.len()==0 { value } else {
        lra_affine_clone_finish(stack.drop_last(),lra_affine_clone_combine(stack.last(),value))
    }
}

spec fn lra_affine_clone_size(p:ConstAffineExpr) -> nat
    decreases p,
{
    match p {
        ConstAffineExpr::Add(l,r) | ConstAffineExpr::Sub(l,r) =>
            3+lra_affine_clone_size(*l)+lra_affine_clone_size(*r),
        ConstAffineExpr::Smul(_,p) => 2+lra_affine_clone_size(*p),
        _ => 1,
    }
}

spec fn lra_affine_clone_step_size(frame:LraAffineCloneFrame) -> nat {
    match frame {
        LraAffineCloneFrame::Left(_,r) => 2+lra_affine_clone_size(*r),
        _ => 1,
    }
}

spec fn lra_affine_clone_pending(stack:Seq<LraAffineCloneFrame>) -> nat
    decreases stack.len(),
{
    if stack.len()==0 { 0 } else {
        lra_affine_clone_pending(stack.drop_last())+lra_affine_clone_step_size(stack.last())
    }
}

proof fn lemma_lra_affine_clone_push(stack:Seq<LraAffineCloneFrame>,frame:LraAffineCloneFrame,value:ConstAffineExpr)
    ensures
        lra_affine_clone_finish(stack.push(frame),value)==lra_affine_clone_finish(stack,lra_affine_clone_combine(frame,value)),
        lra_affine_clone_pending(stack.push(frame))==lra_affine_clone_pending(stack)+lra_affine_clone_step_size(frame),
{
    assert(stack.push(frame).drop_last() =~= stack);
}

fn clone_lra_affine_expr(p:&ConstAffineExpr) -> (out:ConstAffineExpr)
    ensures out==*p,
{
    let mut stack=Vec::new();
    let mut next=Some(p);
    let mut value=ConstAffineExpr::Var(0);
    loop
        invariant lra_affine_clone_finish(stack@,match next { Some(n)=>*n,None=>value })==*p,
        decreases lra_affine_clone_pending(stack@)+match next { Some(n)=>lra_affine_clone_size(*n),None=>0nat },
    {
        if let Some(node)=next {
            next=None;
            match node {
                ConstAffineExpr::Const(c)=>value=ConstAffineExpr::Const(c.clone_rat()),
                ConstAffineExpr::Var(v)=>value=ConstAffineExpr::Var(*v),
                ConstAffineExpr::Add(l,r) | ConstAffineExpr::Sub(l,r)=>{
                    let frame=LraAffineCloneFrame::Left(matches!(node,ConstAffineExpr::Add(..)),&**r);
                    proof { lemma_lra_affine_clone_push(stack@,frame,**l); }
                    stack.push(frame);
                    next=Some(l);
                },
                ConstAffineExpr::Smul(c,inner)=>{
                    let frame=LraAffineCloneFrame::Scale(c);
                    proof { lemma_lra_affine_clone_push(stack@,frame,**inner); }
                    stack.push(frame);
                    next=Some(inner);
                },
            }
        } else if stack.len()==0 {
            return value;
        } else {
            let ghost before=stack@;
            let frame=stack.pop().unwrap();
            assert(before =~= stack@.push(frame));
            proof { lemma_lra_affine_clone_push(stack@,frame,value); }
            match frame {
                LraAffineCloneFrame::Left(add,r)=>{
                    let right=LraAffineCloneFrame::Right(add,value);
                    proof { lemma_lra_affine_clone_push(stack@,right,*r); }
                    stack.push(right);
                    next=Some(r);
                    value=ConstAffineExpr::Var(0);
                },
                LraAffineCloneFrame::Right(true,l)=>value=ConstAffineExpr::Add(Box::new(l),Box::new(value)),
                LraAffineCloneFrame::Right(false,l)=>value=ConstAffineExpr::Sub(Box::new(l),Box::new(value)),
                LraAffineCloneFrame::Scale(c)=>value=ConstAffineExpr::Smul(c.clone_rat(),Box::new(value)),
            }
        }
    }
}

fn clone_lra_affine_atom(a:&ConstAffineAtom) -> (out:ConstAffineAtom)
    ensures out==*a,
{
    ConstAffineAtom { op:a.op, lhs:clone_lra_affine_expr(&a.lhs), rhs:clone_lra_affine_expr(&a.rhs) }
}


spec fn lra_qf_fold_truth(forms: Seq<QFLinearFormula>, and: bool, env: Seq<real>) -> bool {
    if and {
        forall|i: int| 0 <= i < forms.len() ==> #[trigger] lra_qf_eval(forms[i], env)
    } else {
        exists|i: int| 0 <= i < forms.len() && #[trigger] lra_qf_eval(forms[i], env)
    }
}

spec fn lra_qf_fold_bound(forms: Seq<QFLinearFormula>, depth: nat, cap: nat, limit: nat) -> bool {
    forall|i: int| 0 <= i < forms.len() ==> #[trigger] lra_qf_need(forms[i], depth, cap) <= limit
}

spec fn lra_qf_pack_wf(forms: Seq<QFLinearFormula>) -> bool {
    forall|i: int| 0 <= i < forms.len() ==> #[trigger] lra_qf_wf(forms[i])
}

spec fn lra_qf_binary_truth(a: bool, b: bool, and: bool) -> bool {
    if and { a && b } else { a || b }
}

spec fn lra_qf_pack_split_truth(left:Seq<QFLinearFormula>,right:Seq<QFLinearFormula>,and:bool,e:Seq<real>) -> bool {
    lra_qf_binary_truth(lra_qf_fold_truth(left,and,e),lra_qf_fold_truth(right,and,e),and)
}

spec fn lra_pack_refines(old: Seq<QFLinearFormula>, new: Seq<QFLinearFormula>, and: bool) -> bool {
    &&& (lra_qf_pack_wf(old) ==> lra_qf_pack_wf(new))
    &&& (forall|d: nat, cap: nat, lim: nat| #[trigger] lra_qf_fold_bound(old, d, cap, lim) ==> lra_qf_fold_bound(new, d, cap, lim))
    &&& (forall|e: Seq<real>| #[trigger] lra_qf_fold_truth(new, and, e) == lra_qf_fold_truth(old, and, e))
}

proof fn lemma_qf_pack_split(forms: Seq<QFLinearFormula>, n: int, and: bool, env: Seq<real>)
    requires 0 <= n <= forms.len(),
    ensures lra_qf_fold_truth(forms, and, env) ==
        lra_qf_binary_truth(lra_qf_fold_truth(forms.take(n), and, env),
            lra_qf_fold_truth(forms.skip(n), and, env), and),
{
    if and {
        if lra_qf_fold_truth(forms,and,env) {
            assert forall|i:int| 0 <= i < forms.take(n).len() implies
                #[trigger] lra_qf_eval(forms.take(n)[i], env) by {
                assert(forms.take(n)[i] == forms[i]);
            }
            assert forall|i:int| 0 <= i < forms.skip(n).len() implies
                #[trigger] lra_qf_eval(forms.skip(n)[i], env) by {
                assert(forms.skip(n)[i] == forms[i+n]);
            }
        }
        if lra_qf_fold_truth(forms.take(n),and,env) && lra_qf_fold_truth(forms.skip(n),and,env) {
            assert forall|i:int| 0 <= i < forms.len() implies #[trigger] lra_qf_eval(forms[i],env) by {
                if i < n { assert(forms[i] == forms.take(n)[i]); }
                else { assert(forms[i] == forms.skip(n)[i-n]); }
            }
        }
    } else {
        if lra_qf_fold_truth(forms,and,env) {
            let i = choose|i:int| 0 <= i < forms.len() && #[trigger] lra_qf_eval(forms[i],env);
            if i < n {
                assert(forms[i] == forms.take(n)[i]);
                assert(lra_qf_fold_truth(forms.take(n),and,env));
            } else {
                assert(forms[i] == forms.skip(n)[i-n]);
                assert(lra_qf_fold_truth(forms.skip(n),and,env));
            }
        }
        if lra_qf_fold_truth(forms.take(n),and,env) {
            let i = choose|i:int| 0 <= i < forms.take(n).len() && #[trigger] lra_qf_eval(forms.take(n)[i],env);
            assert(forms[i] == forms.take(n)[i]);
        }
        if lra_qf_fold_truth(forms.skip(n),and,env) {
            let i = choose|i:int| 0 <= i < forms.skip(n).len() && #[trigger] lra_qf_eval(forms.skip(n)[i],env);
            assert(forms[i+n] == forms.skip(n)[i]);
        }
    }
}

proof fn lemma_qf_pack_single(form: QFLinearFormula, and: bool, env: Seq<real>)
    ensures lra_qf_fold_truth(seq![form], and, env) == lra_qf_eval(form, env),
{
    assert(seq![form][0] == form);
}

proof fn lemma_qf_pack_round_step(
    next: Seq<QFLinearFormula>, rest: Seq<QFLinearFormula>, value: QFLinearFormula, n: int, and: bool,
)
    requires 0 < n <= rest.len(),
        forall|e: Seq<real>| #[trigger] lra_qf_eval(value,e) == lra_qf_fold_truth(rest.take(n),and,e),
    ensures forall|e: Seq<real>| #[trigger] lra_qf_fold_truth(next.push(value),and,e)
            == lra_qf_binary_truth(lra_qf_fold_truth(next,and,e),lra_qf_eval(value,e),and),
        forall|e: Seq<real>| #[trigger] lra_qf_fold_truth(rest,and,e)
            == lra_qf_binary_truth(lra_qf_eval(value,e),lra_qf_fold_truth(rest.skip(n),and,e),and),
{
    assert(next.push(value).take(next.len() as int) =~= next);
    assert(next.push(value).skip(next.len() as int) =~= seq![value]);
    assert forall|e:Seq<real>| #[trigger] lra_qf_fold_truth(next.push(value),and,e)
        == lra_qf_binary_truth(lra_qf_fold_truth(next,and,e),lra_qf_eval(value,e),and) by {
        lemma_qf_pack_split(next.push(value),next.len() as int,and,e);
        lemma_qf_pack_single(value,and,e);
    }
    assert forall|e:Seq<real>| #[trigger] lra_qf_fold_truth(rest,and,e)
        == lra_qf_binary_truth(lra_qf_eval(value,e),lra_qf_fold_truth(rest.skip(n),and,e),and) by {
        lemma_qf_pack_split(rest,n,and,e);
    }
}

fn lra_qf_bool(truth: bool) -> (f: QFLinearFormula)
    ensures
        lra_qf_wf(f),
        forall|env:Seq<real>| #[trigger] lra_qf_eval(f,env) == truth,
        forall|d:nat, cap:nat| #[trigger] lra_qf_need(f,d,cap) == 0,
{
    let lhs = ExactRat::zero();
    let rhs = if truth { ExactRat::zero() } else { ExactRat::one() };
    proof {
        assert(lra_rat_value(lhs.view_rat()) == 0real) by (nonlinear_arith)
            requires lhs.view_rat() == (0int,1int);
        assert(truth ==> lra_rat_value(rhs.view_rat()) == 0real) by (nonlinear_arith)
            requires truth ==> rhs.view_rat() == (0int,1int);
        assert(!truth ==> lra_rat_value(rhs.view_rat()) == 1real) by (nonlinear_arith)
            requires !truth ==> rhs.view_rat() == (1int,1int);
    }
    QFLinearFormula::Atom(ConstAffineAtom {
        op: CmpOp::Eq, lhs: ConstAffineExpr::Const(lhs), rhs: ConstAffineExpr::Const(rhs),
    })
}

#[verifier::spinoff_prover]
fn lra_qf_pack_round(forms: Vec<QFLinearFormula>, and: bool) -> (out: Vec<QFLinearFormula>)
    requires forms@.len() >= 2,
    ensures 1 <= out@.len() < forms@.len(), lra_pack_refines(forms@,out@,and),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let len = forms.len();
    let ghost source = forms@;
    let mut it = forms.into_iter();
    let mut next = Vec::with_capacity(len / 2 + len % 2);
    let mut remaining = len;
    while remaining > 0
        invariant
            source.len() == len, len >= 2,
            remaining == it.remaining().len(),
            2*next@.len() == len-remaining || (remaining==0 && 2*next@.len()==len+1),
            remaining<=len,
            it.remaining() =~= source.skip((len-remaining) as int),
            lra_qf_pack_wf(source) ==> lra_qf_pack_wf(next@),
            forall|d:nat,cap:nat,lim:nat| #[trigger] lra_qf_fold_bound(source,d,cap,lim)
                ==> lra_qf_fold_bound(next@,d,cap,lim),
            forall|e:Seq<real>| #[trigger] lra_qf_pack_split_truth(next@,it.remaining(),and,e)
                == lra_qf_fold_truth(source,and,e),
        decreases remaining,
    {
        let ghost prior_next = next@;
        let ghost prior_rest = it.remaining();
        let a = it.next().unwrap();
        let b = it.next();
        let ghost prior_a = a;
        let ghost prior_b = b;
        let result = match b {
            Some(b) => {
                remaining -= 2;
                if and { QFLinearFormula::Conj(Box::new(a),Box::new(b)) }
                else { QFLinearFormula::Disj(Box::new(a),Box::new(b)) }
            },
            None => {
                remaining -= 1;
                a
            }
        };
        proof {
            let n = if prior_b.is_some() {2int} else {1int};
            assert(it.remaining() =~= prior_rest.skip(n));
            assert(prior_rest.take(n) =~= if prior_b.is_some() { seq![prior_a,prior_b.unwrap()] } else { seq![prior_a] });
            assert forall|e:Seq<real>| #[trigger] lra_qf_eval(result,e) == lra_qf_fold_truth(prior_rest.take(n),and,e) by {
                lemma_qf_pack_single(prior_a,and,e);
                if let Some(rhs) = prior_b {
                    lemma_qf_pack_single(rhs,and,e);
                    let pair = seq![prior_a,rhs];
                    assert(pair.take(1) =~= seq![prior_a]);
                    assert(pair.skip(1) =~= seq![rhs]);
                    lemma_qf_pack_split(pair,1,and,e);
                }
            }
            lemma_qf_pack_round_step(prior_next,prior_rest,result,n,and);
            assert(prior_a == source[source.len()-prior_rest.len()]);
            if let Some(rhs) = prior_b {
                assert(rhs == source[source.len()-prior_rest.len()+1]);
            }
        }
        next.push(result);
        proof {
            assert forall|d:nat,cap:nat,lim:nat| #[trigger] lra_qf_fold_bound(source,d,cap,lim)
                implies lra_qf_fold_bound(next@,d,cap,lim) by {
                assert(lra_qf_need(prior_a,d,cap)<=lim);
                if let Some(rhs)=prior_b { assert(lra_qf_need(rhs,d,cap)<=lim); }
                assert forall|i:int| 0<=i<next@.len() implies #[trigger] lra_qf_need(next@[i],d,cap)<=lim by {
                    if i<prior_next.len() { assert(next@[i]==prior_next[i]); }
                }
            }
            assert forall|e:Seq<real>| #[trigger] lra_qf_pack_split_truth(next@,it.remaining(),and,e)
                == lra_qf_fold_truth(source,and,e) by {
                assert(lra_qf_pack_split_truth(prior_next,prior_rest,and,e)==lra_qf_fold_truth(source,and,e));
                assert(lra_qf_fold_truth(next@,and,e)==lra_qf_binary_truth(
                    lra_qf_fold_truth(prior_next,and,e),lra_qf_eval(result,e),and));
                assert(lra_qf_fold_truth(prior_rest,and,e)==lra_qf_binary_truth(
                    lra_qf_eval(result,e),lra_qf_fold_truth(it.remaining(),and,e),and));
            }
            if lra_qf_pack_wf(source) {
                assert(lra_qf_wf(prior_a));
                if let Some(rhs)=prior_b { assert(lra_qf_wf(rhs)); }
                assert forall|i:int| 0<=i<next@.len() implies #[trigger] lra_qf_wf(next@[i]) by {
                    if i<prior_next.len() { assert(next@[i]==prior_next[i]); }
                }
            }
        }
    }
    proof {
        assert forall|e:Seq<real>| #[trigger] lra_qf_fold_truth(next@,and,e)==lra_qf_fold_truth(source,and,e) by {
            assert(lra_qf_pack_split_truth(next@,it.remaining(),and,e)==lra_qf_fold_truth(source,and,e));
            assert(lra_qf_fold_truth(it.remaining(),and,e)==and);
        }
    }
    next
}

#[verifier::spinoff_prover]
fn lra_qf_pack(mut forms: Vec<QFLinearFormula>, and: bool) -> (out: QFLinearFormula)
    ensures
        lra_qf_pack_wf(forms@) ==> lra_qf_wf(out),
        forall|d:nat,cap:nat,lim:nat| #[trigger] lra_qf_fold_bound(forms@,d,cap,lim)
            ==> lra_qf_need(out,d,cap)<=lim,
        forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_qf_fold_truth(forms@,and,e),
{
    let ghost orig = forms@;
    if forms.len()==0 {
        return lra_qf_bool(and);
    }
    while forms.len()>1
        invariant forms@.len()>=1, lra_pack_refines(orig,forms@,and),
        decreases forms@.len(),
    {
        let ghost prev = forms@;
        forms=lra_qf_pack_round(forms,and);
        assert forall|d:nat,cap:nat,lim:nat| #[trigger] lra_qf_fold_bound(orig,d,cap,lim)
            implies lra_qf_fold_bound(forms@,d,cap,lim) by {
            assert(lra_qf_fold_bound(prev,d,cap,lim));
        }
    }
    let ghost last = forms@;
    let out=forms.pop().unwrap();
    proof {
        assert(last =~= seq![out]);
        assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_qf_fold_truth(orig,and,e) by {
            lemma_qf_pack_single(out,and,e);
            assert(lra_qf_fold_truth(last,and,e)==lra_qf_fold_truth(orig,and,e));
        }
        assert forall|d:nat,cap:nat,lim:nat| #[trigger] lra_qf_fold_bound(orig,d,cap,lim)
            implies lra_qf_need(out,d,cap)<=lim by {
            assert(lra_qf_fold_bound(last,d,cap,lim));
            assert(lra_qf_need(last[0],d,cap)<=lim);
        }
    }
    out
}


spec fn lra_expr_values(args: Seq<ConstAffineExpr>, env: Seq<real>) -> Seq<Option<real>> {
    Seq::new(args.len(), |i: int| lra_real_poly_eval(lra_affine_poly_view(args[i]),env))
}

spec fn lra_expr_needs(args: Seq<ConstAffineExpr>, depth: nat, cap: nat) -> Seq<nat> {
    Seq::new(args.len(), |i: int| lra_poly_need(lra_affine_poly_view(args[i]),depth,cap))
}

spec fn lra_expr_seq_wf(args: Seq<ConstAffineExpr>) -> bool {
    forall|i: int| 0<=i<args.len() ==> #[trigger] lra_poly_wf(lra_affine_poly_view(args[i]))
}

spec fn lra_match_row(args: Seq<ConstAffineExpr>, row: Seq<ExactRat>, env: Seq<real>) -> bool {
    args.len() == row.len() && forall|i: int| 0<=i<row.len() ==>
        #[trigger] lra_real_poly_eval(lra_affine_poly_view(args[i]),env) == Some(lra_rat_value(row[i].view_rat()))
}

proof fn lemma_lra_needs_bound(s: Seq<nat>, i: int)
    requires 0 <= i < s.len(),
    ensures s[i] <= lra_needs_max(s),
    decreases s.len(),
{
    if i>0 {
        lemma_lra_needs_bound(s.drop_first(), i-1);
        assert(s.drop_first()[i-1]==s[i]);
    }
}

#[verifier::spinoff_prover]
fn instantiate_lra_row(args: &[ConstAffineExpr], row: &[ExactRat]) -> (out:QFLinearFormula)
    requires lra_expr_seq_wf(args@), env_rat_wf(row@),
    ensures lra_qf_wf(out),
        forall|env:Seq<real>| #[trigger] lra_qf_eval(out,env)==lra_match_row(args@,row@,env),
        forall|d:nat, cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_needs_max(lra_expr_needs(args@,d,cap)),
{
    if args.len()!=row.len() { return lra_qf_bool(false); }
    let mut clauses=Vec::with_capacity(args.len());
    let mut i=0usize;
    while i<args.len()
        invariant
            i==clauses@.len()<=args@.len()==row@.len(),
            lra_expr_seq_wf(args@), env_rat_wf(row@),
            forall|j:int| 0<=j<clauses@.len() ==> #[trigger] clauses@[j]
                == QFLinearFormula::Atom(ConstAffineAtom {
                    op: CmpOp::Eq, lhs:args@[j], rhs:ConstAffineExpr::Const(row@[j]),
                }),
        decreases args@.len()-i,
    {
        let clause=QFLinearFormula::Atom(ConstAffineAtom {
            op: CmpOp::Eq, lhs:clone_lra_affine_expr(&args[i]), rhs:ConstAffineExpr::Const(row[i].clone_rat()),
        });
        clauses.push(clause);
        i+=1;
    }
    proof {
        assert forall|j:int| 0<=j<clauses@.len() implies #[trigger] lra_qf_wf(clauses@[j]) by {
            assert(lra_poly_wf(lra_affine_poly_view(args@[j])));
            assert(row@[j].wf());
        }
        assert forall|d:nat,cap:nat| lra_qf_fold_bound(clauses@,d,cap,lra_needs_max(#[trigger] lra_expr_needs(args@,d,cap))) by {
            let needs = lra_expr_needs(args@,d,cap);
            assert forall|j:int| 0<=j<clauses@.len() implies #[trigger] lra_qf_need(clauses@[j],d,cap) <= lra_needs_max(needs) by {
                assert(needs[j]==lra_poly_need(lra_affine_poly_view(args@[j]),d,cap));
                lemma_lra_needs_bound(needs,j);
            }
        }
        assert forall|env:Seq<real>| #[trigger] lra_qf_fold_truth(clauses@,true,env)==lra_match_row(args@,row@,env) by {
            assert forall|j:int| 0<=j<row@.len() implies #[trigger] lra_qf_eval(clauses@[j],env) ==
                (#[trigger] lra_real_poly_eval(lra_affine_poly_view(args@[j]),env)==Some(lra_rat_value(row@[j].view_rat()))) by {}
            if lra_match_row(args@,row@,env) {
                assert forall|j:int| 0<=j<clauses@.len() implies #[trigger] lra_qf_eval(clauses@[j],env) by {
                    assert(lra_real_poly_eval(lra_affine_poly_view(args@[j]),env)==Some(lra_rat_value(row@[j].view_rat())));
                }
            }
            if lra_qf_fold_truth(clauses@,true,env) {
                assert forall|j:int| 0<=j<row@.len() implies #[trigger] lra_real_poly_eval(lra_affine_poly_view(args@[j]),env)
                    ==Some(lra_rat_value(row@[j].view_rat())) by {
                    assert(lra_qf_eval(clauses@[j],env));
                }
            }
        }
    }
    lra_qf_pack_simplified(clauses,true)
}

spec fn lra_rows_match(args: Seq<ConstAffineExpr>, rows: Seq<Vec<ExactRat>>, env: Seq<real>) -> bool {
    exists|j: int| 0<=j<rows.len() && #[trigger] lra_match_row(args, rows[j]@,env)
}

#[verifier::spinoff_prover]
fn instantiate_lra_rows(args: &[ConstAffineExpr], rows: &[Vec<ExactRat>]) -> (out:QFLinearFormula)
    requires lra_expr_seq_wf(args@), forall|j:int| 0<=j<rows@.len() ==> env_rat_wf(#[trigger] rows@[j]@),
    ensures lra_qf_wf(out),
        forall|env:Seq<real>| #[trigger] lra_qf_eval(out,env)==lra_rows_match(args@,rows@,env),
        forall|d:nat, cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_needs_max(lra_expr_needs(args@,d,cap)),
{
    let mut disjuncts=Vec::with_capacity(rows.len());
    let mut i=0usize;
    while i<rows.len()
        invariant
            i==disjuncts@.len()<=rows@.len(),
            lra_expr_seq_wf(args@),
            forall|j:int| 0<=j<rows@.len() ==> env_rat_wf(#[trigger] rows@[j]@),
            lra_qf_pack_wf(disjuncts@),
            forall|d:nat,cap:nat| lra_qf_fold_bound(disjuncts@,d,cap,lra_needs_max(#[trigger] lra_expr_needs(args@,d,cap))),
            forall|j:int,e:Seq<real>| 0<=j<i
                ==> #[trigger] lra_qf_eval(disjuncts@[j],e)==lra_match_row(args@,rows@[j]@,e),
        decreases rows@.len()-i,
    {
        let ghost prior=disjuncts@;
        let row=rows[i].as_slice();
        let clause=instantiate_lra_row(args,row);
        disjuncts.push(clause);
        i+=1;
        proof {
            assert forall|j:int,e:Seq<real>| 0<=j<i implies
                #[trigger] lra_qf_eval(disjuncts@[j],e)==lra_match_row(args@,rows@[j]@,e) by {
                if j<i-1 { assert(disjuncts@[j]==prior[j]); }
            }
            assert forall|d:nat,cap:nat| lra_qf_fold_bound(disjuncts@,d,cap,lra_needs_max(#[trigger] lra_expr_needs(args@,d,cap))) by {
                let bound=lra_needs_max(lra_expr_needs(args@,d,cap));
                assert(lra_qf_fold_bound(prior,d,cap,bound));
                assert forall|j:int| 0<=j<i implies #[trigger] lra_qf_need(disjuncts@[j],d,cap)<=bound by {
                    if j<i-1 { assert(disjuncts@[j]==prior[j]); }
                }
            }
        }
    }
    proof {
        assert forall|e:Seq<real>| #[trigger] lra_qf_fold_truth(disjuncts@,false,e)==lra_rows_match(args@,rows@,e) by {
            if lra_qf_fold_truth(disjuncts@,false,e) {
                let j=choose|j:int| 0<=j<disjuncts@.len() && #[trigger] lra_qf_eval(disjuncts@[j],e);
                assert(lra_match_row(args@,rows@[j]@,e));
            }
            if lra_rows_match(args@,rows@,e) {
                let j=choose|j:int| 0<=j<rows@.len() && #[trigger] lra_match_row(args@,rows@[j]@,e);
                assert(lra_qf_eval(disjuncts@[j],e));
            }
        }
    }
    lra_qf_pack_simplified(disjuncts,false)
}


spec fn lra_relation_spec(s: crate::trace::Snapshot, rel: Seq<char>, args: Seq<ConstAffineExpr>, env: Seq<real>) -> bool {
    let values = lra_expr_values(args,env);
    (forall|i:int| 0<=i<args.len() ==> #[trigger] values[i].is_some())
        && snapshot_holds_spec(s,rel,Seq::new(args.len(),|i:int| values[i].unwrap()))
}

proof fn lemma_lra_first_named_unique(s:crate::trace::Snapshot,rel:Seq<char>,i:int,j:int)
    requires 0<=i<s.relations_spec().len(),0<=j<s.relations_spec().len(),
        s.relations_spec()[i].0@==rel,s.relations_spec()[j].0@==rel,
        forall|p:int| 0<=p<i ==> #[trigger] s.relations_spec()[p].0@!=rel,
        forall|p:int| 0<=p<j ==> #[trigger] s.relations_spec()[p].0@!=rel,
    ensures i==j,
{
    if i<j { assert(s.relations_spec()[i].0@!=rel); }
    if j<i { assert(s.relations_spec()[j].0@!=rel); }
}

#[verifier::spinoff_prover]
proof fn lemma_lra_match_row(args:Seq<ConstAffineExpr>,row:Seq<ExactRat>,e:Seq<real>)
    requires env_rat_wf(row),
    ensures lra_match_row(args,row,e) ==
        (args.len() == row.len()
            && (forall|k:int| 0<=k<row.len() ==> #[trigger] lra_expr_values(args,e)[k].is_some())
            && (forall|k:int| 0<=k<row.len() ==> #[trigger] lra_rat_value(row[k].view_rat()) ==
                  lra_expr_values(args,e)[k].unwrap())),
{
    let vals=lra_expr_values(args,e);
    if args.len()==row.len() {
        if lra_match_row(args,row,e) {
            assert forall|k:int| 0<=k<row.len() implies #[trigger] vals[k].is_some()
                && lra_rat_value(row[k].view_rat())==vals[k].unwrap() by {
                assert(vals[k]==lra_real_poly_eval(lra_affine_poly_view(args[k]),e));
                assert(lra_real_poly_eval(lra_affine_poly_view(args[k]),e)==Some(lra_rat_value(row[k].view_rat())));
            }
        }
        if (forall|k:int| 0<=k<row.len() ==> #[trigger] vals[k].is_some())
            && (forall|k:int| 0<=k<row.len() ==> #[trigger] lra_rat_value(row[k].view_rat())==vals[k].unwrap()) {
            assert forall|k:int| 0<=k<row.len() implies #[trigger] lra_real_poly_eval(lra_affine_poly_view(args[k]),e)
                ==Some(lra_rat_value(row[k].view_rat())) by {
                assert(vals[k]==lra_real_poly_eval(lra_affine_poly_view(args[k]),e));
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_instantiate_lra_relation(
    s:crate::trace::Snapshot, rel:Seq<char>, args:Seq<ConstAffineExpr>, rows:Seq<Vec<ExactRat>>, i:int, env:Seq<real>,
)
    requires crate::trace::snapshot_wf_spec(s), 0<=i<s.relations_spec().len(),
        s.relations_spec()[i].0@==rel, s.relations_spec()[i].1@==rows,
        forall|h:int| 0<=h<i ==> #[trigger] s.relations_spec()[h].0@!=rel,
    ensures lra_rows_match(args,rows,env)==lra_relation_spec(s,rel,args,env),
{
    let values=lra_expr_values(args,env);
    let actual=Seq::new(args.len(),|k:int| values[k].unwrap());
    if lra_rows_match(args,rows,env) {
        let j=choose|j:int| 0<=j<rows.len() && #[trigger] lra_match_row(args,rows[j]@,env);
        let row=rows[j]@;
        assert forall|k:int| 0<=k<row.len() implies (#[trigger] row[k]).wf() by {
            assert(row[k]==s.relations_spec()[i].1@[j]@[k]);
        }
        lemma_lra_match_row(args,row,env);
        assert forall|k:int| 0<=k<args.len() implies #[trigger] values[k].is_some() by {
            assert(lra_real_poly_eval(lra_affine_poly_view(args[k]),env)==Some(lra_rat_value(row[k].view_rat())));
        }
        assert forall|k:int| 0<=k<actual.len() implies (#[trigger] s.relations_spec()[i].1@[j]@[k]).wf()
            && lra_rat_value(s.relations_spec()[i].1@[j]@[k].view_rat())==actual[k] by {
            assert(lra_rat_value(row[k].view_rat())==values[k].unwrap());
        }
        assert(snapshot_holds_spec(s,rel,actual));
    }
    if lra_relation_spec(s,rel,args,env) {
        let (h,j)=choose|h:int,j:int| 0<=h<s.relations_spec().len()
            && 0<=j<s.relations_spec()[h].1@.len() && s.relations_spec()[h].0@==rel
            && (forall|p:int| 0<=p<h ==> #[trigger] s.relations_spec()[p].0@!=rel)
            && (#[trigger] s.relations_spec()[h].1@[j]@).len()==actual.len()
            && (forall|k:int| 0<=k<actual.len() ==> (#[trigger] s.relations_spec()[h].1@[j]@[k]).wf()
                && lra_rat_value(s.relations_spec()[h].1@[j]@[k].view_rat())==actual[k]);
        lemma_lra_first_named_unique(s,rel,i,h);
        let row=rows[j]@;
        assert forall|k:int| 0<=k<row.len() implies (#[trigger] row[k]).wf() by {
            assert(row[k]==s.relations_spec()[h].1@[j]@[k]);
        }
        assert forall|k:int| 0<=k<row.len() implies #[trigger] lra_rat_value(row[k].view_rat())==values[k].unwrap() by {
            assert(row[k]==s.relations_spec()[h].1@[j]@[k]);
        }
        lemma_lra_match_row(args,row,env);
        assert(lra_match_row(args,row,env));
    }
}

#[verifier::spinoff_prover]
fn instantiate_lra_relation(snapshot:&crate::trace::Snapshot, rel:&str, args:&[ConstAffineExpr]) -> (out:QFLinearFormula)
    requires crate::trace::snapshot_wf_spec(*snapshot), lra_expr_seq_wf(args@),
    ensures lra_qf_wf(out),
        forall|env:Seq<real>| #[trigger] lra_qf_eval(out,env)==lra_relation_spec(*snapshot,rel@,args@,env),
        forall|d:nat, cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_needs_max(lra_expr_needs(args@,d,cap)),
{
    let rows=snapshot.tuples_for(rel);
    proof {
        if exists|i:int| 0<=i<snapshot.relations_spec().len() && #[trigger] snapshot.relations_spec()[i].0@==rel@ {
            let i=choose|i:int| 0<=i<snapshot.relations_spec().len()
                && #[trigger] snapshot.relations_spec()[i].0@==rel@
                && (forall|h:int| 0<=h<i ==> #[trigger] snapshot.relations_spec()[h].0@!=rel@)
                && rows@==snapshot.relations_spec()[i].1@;
            assert forall|j:int| 0<=j<rows@.len() implies env_rat_wf(#[trigger] rows@[j]@) by {
                assert forall|k:int| 0<=k<rows@[j]@.len() implies (#[trigger] rows@[j]@[k]).wf() by {
                    assert(rows@[j]@[k]==snapshot.relations_spec()[i].1@[j]@[k]);
                }
            }
            assert forall|e:Seq<real>| #[trigger] lra_rows_match(args@,rows@,e)
                == lra_relation_spec(*snapshot,rel@,args@,e) by {
                lemma_instantiate_lra_relation(*snapshot,rel@,args@,rows@,i,e);
            }
        } else {
            assert forall|e:Seq<real>| #[trigger] lra_rows_match(args@,rows@,e)
                == lra_relation_spec(*snapshot,rel@,args@,e) by {}
        }
    }
    instantiate_lra_rows(args,rows)
}


spec fn lra_instantiate_eval(q: QueryPlan, trace: IndexedTrace, i: int, env: Seq<real>) -> bool {
    lra_eval_tree(lra_affine_eval_tree(q),trace,i,env,0,trace.ts_spec().len() as int)
}

spec fn lra_instantiate_need(q: QueryPlan, d: nat, cap: nat) -> nat {
    lra_eval_tree_need(lra_affine_eval_tree(q),d,cap)
}

spec fn lra_instantiated(q: QueryPlan, f: QFLinearFormula, t:IndexedTrace, i:int) -> bool {
    &&& lra_qf_wf(f)
    &&& (forall|e:Seq<real>| #[trigger] lra_qf_eval(f,e)==lra_instantiate_eval(q,t,i,e))
    &&& (forall|d:nat, cap:nat| #[trigger] lra_qf_need(f,d,cap)<=lra_instantiate_need(q,d,cap))
}

#[verifier::spinoff_prover]
fn instantiate_lra_tp(trace: &IndexedTrace, i: usize, v: VarId) -> (out:QFLinearFormula)
    requires i<trace.ts_spec().len(), trace.base_idx_spec()+trace.ts_spec().len()<=usize::MAX,
    ensures lra_instantiated(QueryPlan::Tp(v),out,*trace,i as int),
{
    let idx = trace.base_idx()+i;
    let r = ExactRat::from_i128(idx as i128);
    let out = QFLinearFormula::Atom(ConstAffineAtom {
        op:CmpOp::Eq, lhs:ConstAffineExpr::Var(v), rhs:ConstAffineExpr::Const(r),
    });
    proof {
        assert(lra_rat_value(r.view_rat()) == (idx as int) as real) by (nonlinear_arith)
            requires r.view_rat()==(idx as int,1int);
    }
    out
}

#[verifier::spinoff_prover]
fn instantiate_lra_leaf(q: &QueryPlan, trace: &IndexedTrace, i: usize) -> (out:QFLinearFormula)
    requires trace.wf_spec(), i<trace.ts_spec().len(), trace.base_idx_spec()+trace.ts_spec().len()<=usize::MAX,
        lra_eval_tree_wf(lra_affine_eval_tree(*q)),
        *q is Atom || *q is Tp || *q is Rel,
    ensures lra_instantiated(*q,out,*trace,i as int),
{
    match q {
        QueryPlan::Atom(a)=>{
            QFLinearFormula::Atom(clone_lra_affine_atom(a))
        },
        QueryPlan::Tp(v)=>instantiate_lra_tp(trace,i,*v),
        QueryPlan::Rel{rel,args}=>{
            let av=args.as_slice();
            let snap=&trace.snapshots()[i];
            let ghost avs=av@;
            let ghost n=lra_affine_eval_tree(*q);
            let ghost arg_models=Seq::new(avs.len(),|j:int| lra_affine_poly_view(avs[j]));
            proof {
                assert forall|j:int| 0<=j<avs.len() implies #[trigger] lra_poly_wf(lra_affine_poly_view(avs[j])) by {
                    assert(lra_poly_wf(arg_models[j]));
                }
            }
            let out=instantiate_lra_relation(snap,rel.as_str(),av);
            proof {
                assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_instantiate_eval(*q,*trace,i as int,e) by {
                    let vals=lra_expr_values(avs,e);
                    assert forall|j:int| 0<=j<avs.len() implies #[trigger] vals[j]
                        == #[trigger] lra_real_poly_eval(arg_models[j],e) by {}
                    assert(Seq::new(avs.len(),|j:int| vals[j].unwrap())
                        =~= Seq::new(avs.len(),|j:int| lra_real_poly_eval(arg_models[j],e).unwrap()));
                    if forall|j:int| 0<=j<avs.len() ==> #[trigger] lra_real_poly_eval(arg_models[j],e).is_some() {
                        assert forall|j:int| 0<=j<avs.len() implies #[trigger] vals[j].is_some() by {
                            assert(lra_real_poly_eval(arg_models[j],e).is_some());
                        }
                    }
                    if forall|j:int| 0<=j<avs.len() ==> #[trigger] vals[j].is_some() {
                        assert forall|j:int| 0<=j<avs.len() implies #[trigger] lra_real_poly_eval(arg_models[j],e).is_some() by {
                            assert(vals[j].is_some());
                        }
                    }
                }
                assert forall|d:nat,cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_instantiate_need(*q,d,cap) by {
                    assert(lra_expr_needs(avs,d,cap) =~= Seq::new(arg_models.len(),
                        |k:int| lra_poly_need(arg_models[k],d,cap)));
                }
            }
            out
        },
        _=>unreachable!(),
    }
}

spec fn lra_affine_subst_model(p:ConstAffineExpr,z:ExactRat) -> ConstAffineExpr
    decreases p,
{
    match p {
        ConstAffineExpr::Const(v) => p,
        ConstAffineExpr::Var(v) => if v==0 { ConstAffineExpr::Const(z) } else { ConstAffineExpr::Var((v-1) as usize) },
        ConstAffineExpr::Add(l,r) => ConstAffineExpr::Add(Box::new(lra_affine_subst_model(*l,z)),Box::new(lra_affine_subst_model(*r,z))),
        ConstAffineExpr::Sub(l,r) => ConstAffineExpr::Sub(Box::new(lra_affine_subst_model(*l,z)),Box::new(lra_affine_subst_model(*r,z))),
        ConstAffineExpr::Smul(c,p) => ConstAffineExpr::Smul(c,Box::new(lra_affine_subst_model(*p,z))),
    }
}

spec fn lra_affine_subst_apply(frame:LraAffineCloneFrame,value:ConstAffineExpr,z:ExactRat) -> ConstAffineExpr {
    match frame {
        LraAffineCloneFrame::Left(true,r) => ConstAffineExpr::Add(Box::new(value),Box::new(lra_affine_subst_model(*r,z))),
        LraAffineCloneFrame::Left(false,r) => ConstAffineExpr::Sub(Box::new(value),Box::new(lra_affine_subst_model(*r,z))),
        _ => lra_affine_clone_combine(frame,value),
    }
}

spec fn lra_affine_subst_context(stack:Seq<LraAffineCloneFrame>,value:ConstAffineExpr,z:ExactRat) -> ConstAffineExpr
    decreases stack.len(),
{
    if stack.len()==0 { value } else {
        lra_affine_subst_context(stack.drop_last(),lra_affine_subst_apply(stack.last(),value,z),z)
    }
}

proof fn lemma_lra_affine_subst_push(stack:Seq<LraAffineCloneFrame>,frame:LraAffineCloneFrame,value:ConstAffineExpr,z:ExactRat)
    ensures
        lra_affine_subst_context(stack.push(frame),value,z)==lra_affine_subst_context(stack,lra_affine_subst_apply(frame,value,z),z),
        lra_affine_clone_pending(stack.push(frame))==lra_affine_clone_pending(stack)+lra_affine_clone_step_size(frame),
{
    assert(stack.push(frame).drop_last() =~= stack);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(15)]
proof fn lemma_lra_affine_subst_model(p:ConstAffineExpr,z:ExactRat,e:Seq<real>,d:nat,cap:nat)
    requires z.wf(),
    ensures
        z.wf() && lra_poly_wf(lra_affine_poly_view(p)) ==> lra_poly_wf(lra_affine_poly_view(lra_affine_subst_model(p,z))),
        lra_real_poly_eval(lra_affine_poly_view(lra_affine_subst_model(p,z)),e)
            == lra_real_poly_eval(lra_affine_poly_view(p),seq![lra_rat_value(z.view_rat())]+e),
        lra_poly_need(lra_affine_poly_view(lra_affine_subst_model(p,z)),d,cap)
            <= lra_poly_need(lra_affine_poly_view(p),d+1,cap),
    decreases p,
{
    reveal_with_fuel(lra_affine_poly_view,2);
    reveal_with_fuel(lra_real_poly_eval,3);
    reveal_with_fuel(lra_poly_need,3);
    match p {
        ConstAffineExpr::Var(v)=>{
            let env=seq![lra_rat_value(z.view_rat())]+e;
            if v==0 { assert(env[0]==lra_rat_value(z.view_rat())); }
            else if v<env.len() { assert(env[v as int]==e[v as int-1]); }
        },
        ConstAffineExpr::Add(l,r) | ConstAffineExpr::Sub(l,r)=>{
            lemma_lra_affine_subst_model(*l,z,e,d,cap);
            lemma_lra_affine_subst_model(*r,z,e,d,cap);
        },
        ConstAffineExpr::Smul(c, p)=>{
            lemma_lra_affine_subst_model(*p,z,e,d,cap);
            assert(lra_poly_need(lra_affine_poly_view(ConstAffineExpr::Const(c)),d,cap)==0);
        },
        ConstAffineExpr::Const(_)=>{},
    }
}

fn lra_subst_affine_expr(p:&ConstAffineExpr, z:&ExactRat) -> (out:ConstAffineExpr)
    ensures out==lra_affine_subst_model(*p,*z),
{
    let mut stack=Vec::new();
    let mut next=Some(p);
    let mut value=ConstAffineExpr::Var(0);
    loop
        invariant lra_affine_subst_context(stack@,match next { Some(n)=>lra_affine_subst_model(*n,*z),None=>value },*z)==lra_affine_subst_model(*p,*z),
        decreases lra_affine_clone_pending(stack@)+match next { Some(n)=>lra_affine_clone_size(*n),None=>0nat },
    {
        if let Some(node)=next {
            next=None;
            match node {
                ConstAffineExpr::Const(c)=>value=ConstAffineExpr::Const(c.clone_rat()),
                ConstAffineExpr::Var(v)=>value=if *v==0 {ConstAffineExpr::Const(z.clone_rat())} else {ConstAffineExpr::Var(*v-1)},
                ConstAffineExpr::Add(l,r) | ConstAffineExpr::Sub(l,r)=>{
                    let frame=LraAffineCloneFrame::Left(matches!(node,ConstAffineExpr::Add(..)),&**r);
                    proof { lemma_lra_affine_subst_push(stack@,frame,lra_affine_subst_model(**l,*z),*z); }
                    stack.push(frame);
                    next=Some(l);
                },
                ConstAffineExpr::Smul(c,inner)=>{
                    let frame=LraAffineCloneFrame::Scale(c);
                    proof { lemma_lra_affine_subst_push(stack@,frame,lra_affine_subst_model(**inner,*z),*z); }
                    stack.push(frame);
                    next=Some(inner);
                },
            }
        } else if stack.len()==0 {
            return value;
        } else {
            let ghost before=stack@;
            let frame=stack.pop().unwrap();
            assert(before =~= stack@.push(frame));
            proof { lemma_lra_affine_subst_push(stack@,frame,value,*z); }
            match frame {
                LraAffineCloneFrame::Left(add,r)=>{
                    let right=LraAffineCloneFrame::Right(add,value);
                    proof { lemma_lra_affine_subst_push(stack@,right,lra_affine_subst_model(*r,*z),*z); }
                    stack.push(right);
                    next=Some(r);
                    value=ConstAffineExpr::Var(0);
                },
                LraAffineCloneFrame::Right(true,l)=>value=ConstAffineExpr::Add(Box::new(l),Box::new(value)),
                LraAffineCloneFrame::Right(false,l)=>value=ConstAffineExpr::Sub(Box::new(l),Box::new(value)),
                LraAffineCloneFrame::Scale(c)=>value=ConstAffineExpr::Smul(c.clone_rat(),Box::new(value)),
            }
        }
    }
}


spec fn lra_qf_subst_model(f: QFLinearFormula, r: ExactRat) -> QFLinearFormula
    decreases f,
{
    match f {
        QFLinearFormula::Atom(a) => QFLinearFormula::Atom(ConstAffineAtom {
            op:a.op, lhs:lra_affine_subst_model(a.lhs,r), rhs:lra_affine_subst_model(a.rhs,r),
        }),
        QFLinearFormula::Neg(p) => QFLinearFormula::Neg(Box::new(lra_qf_subst_model(*p,r))),
        QFLinearFormula::Conj(p,q) => QFLinearFormula::Conj(Box::new(lra_qf_subst_model(*p,r)),Box::new(lra_qf_subst_model(*q,r))),
        QFLinearFormula::Disj(p,q) => QFLinearFormula::Disj(Box::new(lra_qf_subst_model(*p,r)),Box::new(lra_qf_subst_model(*q,r))),
    }
}

proof fn lemma_lra_qf_subst_model(f: QFLinearFormula, r: ExactRat, env:Seq<real>,d:nat,cap:nat)
    requires r.wf(),
    ensures
        lra_qf_wf(f) && r.wf() ==> lra_qf_wf(lra_qf_subst_model(f,r)),
        lra_qf_eval(lra_qf_subst_model(f,r),env) == lra_qf_eval(f,seq![lra_rat_value(r.view_rat())]+env),
        lra_qf_need(lra_qf_subst_model(f,r),d,cap) <= lra_qf_need(f,d+1,cap),
    decreases f,
{
    match f {
        QFLinearFormula::Atom(a) => {
            lemma_lra_affine_subst_model(a.lhs,r,env,d,cap);
            lemma_lra_affine_subst_model(a.rhs,r,env,d,cap);
        },
        QFLinearFormula::Neg(p) => lemma_lra_qf_subst_model(*p,r,env,d,cap),
        QFLinearFormula::Conj(p,q) | QFLinearFormula::Disj(p,q) => {
            lemma_lra_qf_subst_model(*p,r,env,d,cap);
            lemma_lra_qf_subst_model(*q,r,env,d,cap);
        },
    }
}

enum LraQfSubstFrame<'a> {
    Neg,
    Left(bool, &'a QFLinearFormula),
    Right(bool, QFLinearFormula),
}

spec fn lra_qf_subst_apply(frame:LraQfSubstFrame, f:QFLinearFormula, r:ExactRat) -> QFLinearFormula {
    match frame {
        LraQfSubstFrame::Neg => QFLinearFormula::Neg(Box::new(f)),
        LraQfSubstFrame::Left(true,q) => QFLinearFormula::Conj(Box::new(f),Box::new(lra_qf_subst_model(*q,r))),
        LraQfSubstFrame::Left(false,q) => QFLinearFormula::Disj(Box::new(f),Box::new(lra_qf_subst_model(*q,r))),
        LraQfSubstFrame::Right(true,p) => QFLinearFormula::Conj(Box::new(p),Box::new(f)),
        LraQfSubstFrame::Right(false,p) => QFLinearFormula::Disj(Box::new(p),Box::new(f)),
    }
}

spec fn lra_qf_subst_continue(stack:Seq<LraQfSubstFrame>,f:QFLinearFormula,r:ExactRat) -> QFLinearFormula
    decreases stack.len(),
{
    if stack.len()==0 { f }
    else { lra_qf_subst_continue(stack.drop_last(),lra_qf_subst_apply(stack.last(),f,r),r) }
}

spec fn lra_qf_subst_size(f:QFLinearFormula) -> nat
    decreases f,
{
    match f {
        QFLinearFormula::Atom(_) => 1,
        QFLinearFormula::Neg(p) => 2+lra_qf_subst_size(*p),
        QFLinearFormula::Conj(p,q) | QFLinearFormula::Disj(p,q) => 3+lra_qf_subst_size(*p)+lra_qf_subst_size(*q),
    }
}

spec fn lra_qf_subst_frame_cost(frame:LraQfSubstFrame) -> nat {
    match frame { LraQfSubstFrame::Left(_,q) => 2+lra_qf_subst_size(*q), _=>1 }
}

spec fn lra_qf_subst_cost(stack:Seq<LraQfSubstFrame>) -> nat
    decreases stack.len(),
{
    if stack.len()==0 { 0 }
    else { lra_qf_subst_cost(stack.drop_last())+lra_qf_subst_frame_cost(stack.last()) }
}

proof fn lemma_lra_qf_subst_push(stack:Seq<LraQfSubstFrame>, frame:LraQfSubstFrame, f:QFLinearFormula,r:ExactRat)
    ensures
        lra_qf_subst_continue(stack.push(frame),f,r)==lra_qf_subst_continue(stack,lra_qf_subst_apply(frame,f,r),r),
        lra_qf_subst_cost(stack.push(frame))==lra_qf_subst_cost(stack)+lra_qf_subst_frame_cost(frame),
{
    assert(stack.push(frame).drop_last() =~= stack);
}

#[verifier::spinoff_prover]
fn lra_subst_qf_const(root:&QFLinearFormula, r:&ExactRat) -> (out:QFLinearFormula)
    ensures out==lra_qf_subst_model(*root,*r),
{
    let mut stack=Vec::new();
    let mut next=Some(root);
    let mut value=None;
    loop
        invariant
            next.is_none() ==> value.is_some(),
            lra_qf_subst_continue(stack@,match next { Some(n)=>lra_qf_subst_model(*n,*r), None=>value.unwrap() },*r)
                ==lra_qf_subst_model(*root,*r),
        decreases lra_qf_subst_cost(stack@)+match next { Some(n)=>lra_qf_subst_size(*n), None=>0nat },
    {
        if let Some(node)=next {
            next=None;
            match node {
                QFLinearFormula::Atom(a)=>{
                    value=Some(QFLinearFormula::Atom(ConstAffineAtom {
                        op:a.op, lhs:lra_subst_affine_expr(&a.lhs,r), rhs:lra_subst_affine_expr(&a.rhs,r),
                    }));
                },
                QFLinearFormula::Neg(p)=>{
                    let f=LraQfSubstFrame::Neg;
                    proof { lemma_lra_qf_subst_push(stack@,f,lra_qf_subst_model(**p,*r),*r); }
                    stack.push(f);
                    next=Some(&**p);
                },
                QFLinearFormula::Conj(p,q)|QFLinearFormula::Disj(p,q)=>{
                    let f=LraQfSubstFrame::Left(matches!(node,QFLinearFormula::Conj(..)),&**q);
                    proof { lemma_lra_qf_subst_push(stack@,f,lra_qf_subst_model(**p,*r),*r); }
                    stack.push(f);
                    next=Some(&**p);
                },
            }
        } else {
            let f=value.unwrap();
            if stack.len()==0 { return f; }
            let ghost before=stack@;
            let frame=stack.pop().unwrap();
            proof {
                assert(before =~= stack@.push(frame));
                lemma_lra_qf_subst_push(stack@,frame,f,*r);
            }
            match frame {
                LraQfSubstFrame::Neg=>value=Some(QFLinearFormula::Neg(Box::new(f))),
                LraQfSubstFrame::Left(and,q)=>{
                    let right=LraQfSubstFrame::Right(and,f);
                    proof { lemma_lra_qf_subst_push(stack@,right,lra_qf_subst_model(*q,*r),*r); }
                    stack.push(right);
                    next=Some(q);
                    value=None;
                },
                LraQfSubstFrame::Right(true,p)=>value=Some(QFLinearFormula::Conj(Box::new(p),Box::new(f))),
                LraQfSubstFrame::Right(false,p)=>value=Some(QFLinearFormula::Disj(Box::new(p),Box::new(f))),
            }
        }
    }
}

spec fn lra_adom_subst_semantic(f:QFLinearFormula,vals:Seq<ExactRat>,e:Seq<real>) -> bool {
    exists|k:int| 0<=k<vals.len() && #[trigger] lra_qf_eval(f,seq![lra_rat_value(vals[k].view_rat())]+e)
}

#[verifier::spinoff_prover]
fn instantiate_lra_adom_choices(f:&QFLinearFormula, vals:&[ExactRat]) -> (out:QFLinearFormula)
    requires lra_qf_wf(*f), env_rat_wf(vals@),
    ensures lra_qf_wf(out),
        forall|d:nat,cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_qf_need(*f,d+1,cap),
        forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_adom_subst_semantic(*f,vals@,e),
{
    let mut choices=Vec::with_capacity(vals.len());
    let mut i=0usize;
    while i<vals.len()
        invariant
            i==choices@.len()<=vals@.len(),
            lra_qf_wf(*f),env_rat_wf(vals@), lra_qf_pack_wf(choices@),
            forall|d:nat,cap:nat| #[trigger] lra_qf_fold_bound(choices@,d,cap,lra_qf_need(*f,d+1,cap)),
            forall|j:int| 0<=j<i ==> #[trigger] choices@[j]==lra_qf_subst_model(*f,vals@[j]),
        decreases vals@.len()-i,
    {
        let ghost prior=choices@;
        let r=&vals[i];
        let next=lra_subst_qf_const(f,r);
        proof {
            assert(r.wf());
            lemma_lra_qf_subst_model(*f,*r,Seq::empty(),0,0);
        }
        choices.push(next);
        i+=1;
        proof {
            assert forall|d:nat,cap:nat| #[trigger] lra_qf_fold_bound(choices@,d,cap,lra_qf_need(*f,d+1,cap)) by {
                let lim=lra_qf_need(*f,d+1,cap);
                assert(lra_qf_fold_bound(prior,d,cap,lim));
                lemma_lra_qf_subst_model(*f,*r,Seq::empty(),d,cap);
                assert(lra_qf_need(next,d,cap)<=lim);
                assert forall|j:int| 0<=j<i implies #[trigger] lra_qf_need(choices@[j],d,cap)<=lim by {
                    if j<i-1 {
                        assert(choices@[j]==prior[j]);
                        assert(lra_qf_need(prior[j],d,cap)<=lim);
                    } else { assert(choices@[j]==next); }
                }
            }
        }
    }
    proof {
        assert forall|e:Seq<real>| #[trigger] lra_qf_fold_truth(choices@,false,e)==lra_adom_subst_semantic(*f,vals@,e) by {
            if lra_qf_fold_truth(choices@,false,e) {
                let j=choose|j:int| 0<=j<choices@.len() && #[trigger] lra_qf_eval(choices@[j],e);
                lemma_lra_qf_subst_model(*f,vals@[j],e,0,0);
                assert(lra_qf_eval(*f,seq![lra_rat_value(vals@[j].view_rat())]+e));
            }
            if lra_adom_subst_semantic(*f,vals@,e) {
                let j=choose|j:int| 0<=j<vals@.len() && #[trigger] lra_qf_eval(*f,seq![lra_rat_value(vals@[j].view_rat())]+e);
                lemma_lra_qf_subst_model(*f,vals@[j],e,0,0);
                assert(lra_qf_eval(choices@[j],e));
            }
        }
    }
    let ghost forms=choices@;
    let out=lra_qf_pack_simplified(choices,false);
    proof {
        assert forall|d:nat,cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_qf_need(*f,d+1,cap) by {
            assert(lra_qf_fold_bound(forms,d,cap,lra_qf_need(*f,d+1,cap)));
        }
    }
    out
}


spec fn lra_constant_atom(a: ConstAffineAtom) -> Option<bool> {
    match (lra_real_poly_eval(lra_affine_poly_view(a.lhs),Seq::empty()),
        lra_real_poly_eval(lra_affine_poly_view(a.rhs),Seq::empty())) {
        (Some(l),Some(r))=>Some(lra_real_cmp(a.op,l,r)),
        _=>None,
    }
}

proof fn lemma_lra_ground_env(p:LraPoly,env:Seq<real>)
    ensures lra_real_poly_eval(p,Seq::empty()).is_some() ==>
        lra_real_poly_eval(p,env)==lra_real_poly_eval(p,Seq::empty()),
    decreases p,
{
    match p {
        LraPoly::Add(l,r) | LraPoly::Sub(l,r) | LraPoly::Mul(l,r) => {
            lemma_lra_ground_env(*l,env);
            lemma_lra_ground_env(*r,env);
        },
        _=>{},
    }
}

fn lra_detect_constant_atom(a:&ConstAffineAtom) -> (out:Option<bool>)
    requires lra_qf_wf(QFLinearFormula::Atom(*a)),
    ensures out==lra_constant_atom(*a),
{
    let env: &[ExactRat] = &[];
    let l=dual_expression(&a.lhs,env,false);
    let r=dual_expression(&a.rhs,env,false);
    proof {
        let empty=core_lra_real_env(env@);
        assert(empty =~= Seq::<real>::empty());
        assert(dual_result(l,0real)==dual_model(a.lhs,empty,false,0real));
        assert(dual_result(r,0real)==dual_model(a.rhs,empty,false,0real));
    }
    match (l,r) {
        (Some(lhs),Some(rhs))=>{
            proof {
                crate::locality::lemma_real_fraction_order(lhs.base.view_rat(),rhs.base.view_rat());
                crate::locality::lemma_real_fraction_order(rhs.base.view_rat(),lhs.base.view_rat());
            }
            Some(a.op.eval_rat(&lhs.base,&rhs.base))
        },
        _=>None,
    }
}

spec fn lra_partial_bool(and:bool,left:Option<bool>,right:Option<bool>) -> Option<bool> {
    if left == Some(!and) || right == Some(!and) {
        Some(!and)
    } else if left == Some(and) && right == Some(and) {
        Some(and)
    } else {
        None
    }
}

spec fn lra_constant_qf(f:QFLinearFormula) -> Option<bool>
    decreases f,
{
    match f {
        QFLinearFormula::Atom(a)=>lra_constant_atom(a),
        QFLinearFormula::Neg(p)=>match lra_constant_qf(*p) {Some(x)=>Some(!x),None=>None},
        QFLinearFormula::Conj(p,q)=>lra_partial_bool(true,lra_constant_qf(*p),lra_constant_qf(*q)),
        QFLinearFormula::Disj(p,q)=>lra_partial_bool(false,lra_constant_qf(*p),lra_constant_qf(*q)),
    }
}

proof fn lemma_lra_constant_qf_sound(f:QFLinearFormula,e:Seq<real>)
    ensures lra_constant_qf(f).is_some() ==> lra_qf_eval(f,e)==lra_constant_qf(f).unwrap(),
    decreases f,
{
    match f {
        QFLinearFormula::Atom(a)=>{
            lemma_lra_ground_env(lra_affine_poly_view(a.lhs),e);
            lemma_lra_ground_env(lra_affine_poly_view(a.rhs),e);
        },
        QFLinearFormula::Neg(p)=>lemma_lra_constant_qf_sound(*p,e),
        QFLinearFormula::Conj(p,q)|QFLinearFormula::Disj(p,q)=>{
            lemma_lra_constant_qf_sound(*p,e); lemma_lra_constant_qf_sound(*q,e);
        },
    }
}

enum LraConstantFrame<'a> {
    Neg,
    Left(bool,&'a QFLinearFormula),
    Right(bool,Option<bool>),
}

spec fn lra_constant_frame_ok(frame:LraConstantFrame) -> bool {
    match frame { LraConstantFrame::Left(_,q) => lra_qf_wf(*q), _=>true }
}

spec fn lra_constant_stack_ok(s:Seq<LraConstantFrame>) -> bool
    decreases s.len(),
{
    s.len()==0 || (lra_constant_frame_ok(s.last()) && lra_constant_stack_ok(s.drop_last()))
}

spec fn lra_constant_frame_cost(frame:LraConstantFrame) -> nat {
    match frame { LraConstantFrame::Left(_,q) => 2+lra_qf_subst_size(*q), _=>1 }
}

spec fn lra_constant_cost(s:Seq<LraConstantFrame>) -> nat
    decreases s.len(),
{
    if s.len()==0 {0} else {lra_constant_cost(s.drop_last())+lra_constant_frame_cost(s.last())}
}

spec fn lra_constant_apply(f:LraConstantFrame,v:Option<bool>) -> Option<bool> {
    match f {
        LraConstantFrame::Neg=>if let Some(v)=v {Some(!v)} else {None},
        LraConstantFrame::Left(and,q)=>lra_partial_bool(and,v,lra_constant_qf(*q)),
        LraConstantFrame::Right(and,a)=>lra_partial_bool(and,a,v),
    }
}

spec fn lra_constant_continue(s:Seq<LraConstantFrame>,v:Option<bool>) -> Option<bool>
    decreases s.len(),
{
    if s.len()==0 {v} else {lra_constant_continue(s.drop_last(),lra_constant_apply(s.last(),v))}
}

proof fn lemma_lra_constant_push(s:Seq<LraConstantFrame>,f:LraConstantFrame,v:Option<bool>)
    ensures
        lra_constant_stack_ok(s.push(f)) == (lra_constant_stack_ok(s) && lra_constant_frame_ok(f)),
        lra_constant_cost(s.push(f))==lra_constant_cost(s)+lra_constant_frame_cost(f),
        lra_constant_continue(s.push(f),v)==lra_constant_continue(s,lra_constant_apply(f,v)),
{
    assert(s.push(f).drop_last() =~= s);
}

#[verifier::spinoff_prover]
fn lra_detect_constant_qf(root:&QFLinearFormula) -> (out:Option<bool>)
    requires lra_qf_wf(*root),
    ensures out==lra_constant_qf(*root),
{
    let mut stack=Vec::new();
    let mut next=Some(root);
    let mut result=None;
    loop
        invariant
            lra_constant_stack_ok(stack@), match next {Some(p)=>lra_qf_wf(*p),None=>true},
            lra_constant_continue(stack@,match next {Some(p)=>lra_constant_qf(*p),None=>result})==lra_constant_qf(*root),
        decreases lra_constant_cost(stack@)+match next {Some(p)=>lra_qf_subst_size(*p),None=>0nat},
    {
        if let Some(node)=next {
            next=None;
            match node {
                QFLinearFormula::Atom(a)=>result=lra_detect_constant_atom(a),
                QFLinearFormula::Neg(p)=>{
                    let f=LraConstantFrame::Neg;
                    proof { lemma_lra_constant_push(stack@,f,lra_constant_qf(**p)); }
                    stack.push(f);
                    next=Some(&**p);
                },
                QFLinearFormula::Conj(p,q)|QFLinearFormula::Disj(p,q)=>{
                    let f=LraConstantFrame::Left(matches!(node,QFLinearFormula::Conj(..)),&**q);
                    proof { lemma_lra_constant_push(stack@,f,lra_constant_qf(**p)); }
                    stack.push(f);
                    next=Some(&**p);
                },
            }
        } else {
            if stack.len()==0 { return result; }
            let ghost prior=stack@;
            let f=stack.pop().unwrap();
            proof { assert(prior =~= stack@.push(f)); lemma_lra_constant_push(stack@,f,result); }
            match f {
                LraConstantFrame::Neg=>result=if let Some(b)=result { Some(!b) } else {None},
                LraConstantFrame::Left(and,q)=>{
                    if result!=Some(!and) {
                        let f=LraConstantFrame::Right(and,result);
                        proof { lemma_lra_constant_push(stack@,f,lra_constant_qf(*q)); }
                        stack.push(f);
                        next=Some(q);
                    }
                },
                LraConstantFrame::Right(and,a)=>{
                    result=if a==Some(!and) || result==Some(!and) {Some(!and)}
                        else if a==Some(and) && result==Some(and) {Some(and)} else {None};
                },
            }
        }
    }
}


spec fn lra_qf_const_pending_ok(work:Seq<&QFLinearFormula>) -> bool
    decreases work.len(),
{
    work.len()==0 || (lra_qf_wf(*work.last()) && lra_qf_const_pending_ok(work.drop_last()))
}

spec fn lra_qf_const_pending_size(work:Seq<&QFLinearFormula>) -> nat
    decreases work.len(),
{
    if work.len()==0 {0} else {lra_qf_subst_size(*work.last())+lra_qf_const_pending_size(work.drop_last())}
}

proof fn lemma_qf_const_pending_push(work:Seq<&QFLinearFormula>,f:&QFLinearFormula)
    ensures
        lra_qf_const_pending_ok(work.push(f)) == (lra_qf_const_pending_ok(work) && lra_qf_wf(*f)),
        lra_qf_const_pending_size(work.push(f)) == lra_qf_const_pending_size(work)+lra_qf_subst_size(*f),
{
    assert(work.push(f).drop_last() =~= work);
}

fn lra_qf_wf_check(root:&QFLinearFormula) -> (ok:bool)
    ensures ok == lra_qf_wf(*root),
{
    let mut work=Vec::new();
    proof { lemma_qf_const_pending_push(work@,root); }
    work.push(root);
    while work.len()>0
        invariant lra_qf_const_pending_ok(work@)==lra_qf_wf(*root),
        decreases lra_qf_const_pending_size(work@),
    {
        let ghost prior=work@;
        let f=work.pop().unwrap();
        let ghost rest=work@;
        proof { assert(prior =~= rest.push(f)); lemma_qf_const_pending_push(rest,f); }
        match f {
            QFLinearFormula::Atom(a)=>{
                if !affine_rats_wf_check(&a.lhs) || !affine_rats_wf_check(&a.rhs) { return false; }
            },
            QFLinearFormula::Neg(p)=>{
                let p=&**p;
                proof { lemma_qf_const_pending_push(rest,p); }
                work.push(p);
            },
            QFLinearFormula::Conj(p,q)|QFLinearFormula::Disj(p,q)=>{
                let p=&**p; let q=&**q;
                proof { lemma_qf_const_pending_push(rest,q); lemma_qf_const_pending_push(rest.push(q),p); }
                work.push(q); work.push(p);
            },
        }
    }
    true
}

proof fn lemma_qf_filtered_step(orig:Seq<QFLinearFormula>,k:int,kept:Seq<QFLinearFormula>,and:bool,e:Seq<real>)
    requires 0<=k<orig.len(),
        lra_qf_fold_truth(kept,and,e)==lra_qf_fold_truth(orig.take(k),and,e),
    ensures
        lra_qf_eval(orig[k],e)==and ==> lra_qf_fold_truth(kept,and,e)==lra_qf_fold_truth(orig.take(k+1),and,e),
        lra_qf_fold_truth(kept.push(orig[k]),and,e)==lra_qf_fold_truth(orig.take(k+1),and,e),
{
    let prefix=orig.take(k+1);
    let add=seq![orig[k]];
    assert(prefix.take(k) =~= orig.take(k));
    assert(prefix.skip(k) =~= add);
    lemma_qf_pack_split(prefix,k,and,e);
    lemma_qf_pack_single(orig[k],and,e);
    assert(kept.push(orig[k]).take(kept.len() as int) =~= kept);
    assert(kept.push(orig[k]).skip(kept.len() as int) =~= add);
    lemma_qf_pack_split(kept.push(orig[k]),kept.len() as int,and,e);
}

proof fn lemma_qf_absorbing(orig:Seq<QFLinearFormula>,k:int,and:bool,e:Seq<real>)
    requires 0<=k<orig.len(), lra_qf_eval(orig[k],e)!=and,
    ensures lra_qf_fold_truth(orig,and,e)==!and,
{
    if and {
        if lra_qf_fold_truth(orig,true,e) { assert(lra_qf_eval(orig[k],e)); }
    } else {
        assert(lra_qf_eval(orig[k],e));
    }
}

spec fn lra_pack_correct(forms:Seq<QFLinearFormula>,and:bool,out:QFLinearFormula) -> bool {
    &&& (lra_qf_pack_wf(forms) ==> lra_qf_wf(out))
    &&& (forall|d:nat,cap:nat,lim:nat| #[trigger] lra_qf_fold_bound(forms,d,cap,lim)
            ==> lra_qf_need(out,d,cap)<=lim)
    &&& (forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_qf_fold_truth(forms,and,e))
}

#[verifier::spinoff_prover]
fn lra_qf_absorbing_formula(and:bool,Ghost(tuple):Ghost<(Seq<QFLinearFormula>,int)>) -> (out:QFLinearFormula)
    requires 0<=tuple.1<tuple.0.len(), lra_constant_qf(tuple.0[tuple.1])==Some(!and),
    ensures lra_pack_correct(tuple.0,and,out),
{
    let out=lra_qf_bool(!and);
    proof {
        assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_qf_fold_truth(tuple.0,and,e) by {
            lemma_lra_constant_qf_sound(tuple.0[tuple.1],e);
            lemma_qf_absorbing(tuple.0,tuple.1,and,e);
        }
    }
    out
}

// Reduce ground guards before building the balanced tree. Retain the raw
// structure for malformed input so its invalid rationals remain observable.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
fn lra_qf_pack_simplified(forms:Vec<QFLinearFormula>,and:bool) -> (out:QFLinearFormula)
    ensures lra_pack_correct(forms@,and,out),
{
    #[cfg(verus_keep_ghost)]
    use vstd::std_specs::iter::IteratorSpec;
    let ghost orig=forms@;
    let length=forms.len();
    let mut k=0usize;
    while k<length
        invariant
            k<=length==forms@.len(), forms@==orig,
            forall|i:int| 0<=i<k ==> #[trigger] lra_qf_wf(forms@[i]),
        decreases length-k,
    {
        if !lra_qf_wf_check(&forms[k]) { return lra_qf_pack(forms,and); }
        k+=1;
    }
    let mut kept=Vec::new();
    let mut scan=forms.into_iter();
    let mut absorbing: Option<usize> = None;
    k=0;
    while k<length && absorbing.is_none()
        invariant
            k<=length==orig.len(), lra_qf_pack_wf(orig), lra_qf_pack_wf(kept@),
            scan.remaining() =~= orig.skip(k as int),
            match absorbing {
                None=>forall|e:Seq<real>| #[trigger] lra_qf_fold_truth(kept@,and,e)
                    == lra_qf_fold_truth(orig.take(k as int),and,e),
                Some(j)=>0<=j<orig.len() && lra_constant_qf(orig[j as int])==Some(!and),
            },
            forall|d:nat,cap:nat,lim:nat| #[trigger] lra_qf_fold_bound(orig,d,cap,lim) ==> lra_qf_fold_bound(kept@,d,cap,lim),
        decreases length-k,
    {
        let ghost before=kept@;
        let term=scan.next().unwrap();
        assert(term==orig[k as int]);
        let constant=lra_detect_constant_qf(&term);
        if constant == Some(!and) { absorbing=Some(k); }
        if constant.is_none() { kept.push(term); }
        proof {
            if absorbing.is_none() {
            assert forall|e:Seq<real>| #[trigger] lra_qf_fold_truth(kept@,and,e)==lra_qf_fold_truth(orig.take((k+1) as int),and,e) by {
                assert(lra_qf_fold_truth(before,and,e)==lra_qf_fold_truth(orig.take(k as int),and,e));
                lemma_qf_filtered_step(orig,k as int,before,and,e);
                if constant==Some(and) {
                    lemma_lra_constant_qf_sound(term,e);
                }
            }
            }
            assert forall|d:nat,cap:nat,lim:nat| #[trigger] lra_qf_fold_bound(orig,d,cap,lim)
                implies lra_qf_fold_bound(kept@,d,cap,lim) by {
                assert(lra_qf_fold_bound(before,d,cap,lim));
                assert(lra_qf_need(term,d,cap)<=lim);
                assert forall|i:int| 0<=i<kept@.len() implies #[trigger] lra_qf_need(kept@[i],d,cap)<=lim by {
                    if i<before.len() { assert(kept@[i]==before[i]); }
                }
            }
            assert(scan.remaining() =~= orig.skip((k+1) as int));
        }
        k+=1;
    }
    if let Some(_j)=absorbing {
        let out=lra_qf_absorbing_formula(and,Ghost((orig,_j as int)));
        assert(lra_pack_correct(orig,and,out));
        return out;
    }
    let ghost ready=kept@;
    let out=lra_qf_pack(kept,and);
    proof {
        assert(orig.take(length as int) =~= orig);
        assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_qf_fold_truth(orig,and,e) by {
            assert(lra_qf_fold_truth(ready,and,e)==lra_qf_fold_truth(orig,and,e));
        }
        assert forall|d:nat,cap:nat,lim:nat| #[trigger] lra_qf_fold_bound(orig,d,cap,lim)
            implies lra_qf_need(out,d,cap)<=lim by {
            assert(lra_qf_fold_bound(ready,d,cap,lim));
        }
    }
    out
}


#[derive(Clone, Copy)]
enum LraInstTask<'a> {
    At(&'a QueryPlan, usize),
    Witness { left: &'a QueryPlan, right: &'a QueryPlan, anchor: usize, event: usize, past: bool },
}

#[derive(Clone, Copy)]
enum LraInstUnary { Copy, Not, Adom, Project }

#[derive(Clone, Copy)]
enum LraInstExpansion<'a> {
    Leaf(&'a QueryPlan,usize),
    False,
    Unary(LraInstUnary,LraInstTask<'a>),
    Binary(bool,LraInstTask<'a>,LraInstTask<'a>),
    Points(&'a QueryPlan,usize,usize),
    Witnesses { left:&'a QueryPlan, right:&'a QueryPlan, anchor:usize, lo:usize, hi:usize, past:bool },
    Between { left:&'a QueryPlan, right:&'a QueryPlan, lo:usize, hi:usize, event:usize },
}

spec fn lra_inst_task_wf(task:LraInstTask,t:IndexedTrace) -> bool {
    match task {
        LraInstTask::At(p,i)=>i<t.ts_spec().len() && lra_eval_tree_wf(lra_affine_eval_tree(*p)),
        LraInstTask::Witness{left,right,anchor,event,past} =>
            anchor<t.ts_spec().len() && event<t.ts_spec().len()
            && (if past {event<=anchor} else {anchor<=event})
            && lra_eval_tree_wf(lra_affine_eval_tree(*left)) && lra_eval_tree_wf(lra_affine_eval_tree(*right)),
    }
}

spec fn lra_inst_task_sem(task:LraInstTask,t:IndexedTrace,e:Seq<real>) -> bool {
    match task {
        LraInstTask::At(p,i)=>lra_instantiate_eval(*p,t,i as int,e),
        LraInstTask::Witness{left,right,anchor,event,past} =>
            lra_instantiate_eval(*right,t,event as int,e)
            && (forall|k:int| #[trigger] lra_eval_in_range(k,0,t.ts_spec().len() as int) ==>
                ((if past {event<k<=anchor} else {anchor<=k<event}) ==> lra_instantiate_eval(*left,t,k,e))),
    }
}

spec fn lra_inst_task_width(task:LraInstTask,d:nat,cap:nat) -> nat {
    match task {
        LraInstTask::At(p,_)=>lra_instantiate_need(*p,d,cap),
        LraInstTask::Witness{left,right,..}=>lra_need_max(lra_instantiate_need(*left,d,cap),lra_instantiate_need(*right,d,cap)),
    }
}

spec fn lra_inst_result(task:LraInstTask,out:QFLinearFormula,t:IndexedTrace) -> bool {
    &&& lra_qf_wf(out)
    &&& (forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_inst_task_sem(task,t,e))
    &&& (forall|d:nat,cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_inst_task_width(task,d,cap))
}

spec fn lra_inst_recipe_count(r:LraInstExpansion) -> nat {
    match r {
        LraInstExpansion::Leaf(..) | LraInstExpansion::False => 0,
        LraInstExpansion::Unary(..)=>1,
        LraInstExpansion::Binary(..)=>2,
        LraInstExpansion::Points(_,lo,hi) | LraInstExpansion::Witnesses{lo,hi,..} => (hi-lo) as nat,
        LraInstExpansion::Between{lo,hi,..}=>(hi-lo+1) as nat,
    }
}

spec fn lra_inst_recipe_child<'a>(r:LraInstExpansion<'a>,k:nat) -> LraInstTask<'a> {
    // All references originate in the caller's immutable query.
    match r {
        LraInstExpansion::Unary(_,p)=>p,
        LraInstExpansion::Binary(_,p,q)=>if k==0 { p } else { q },
        LraInstExpansion::Points(p,lo,_)=>LraInstTask::At(p,(lo+k) as usize),
        LraInstExpansion::Witnesses{left,right,anchor,lo,past,..} => LraInstTask::Witness{left,right,anchor,event:(lo+k) as usize,past},
        LraInstExpansion::Between{left,right,lo,event,..} => if k==0 { LraInstTask::At(right,event) }
            else {LraInstTask::At(left,(lo+k-1) as usize)},
        _=>arbitrary(),
    }
}

spec fn lra_inst_recipe_and(r:LraInstExpansion) -> bool {
    match r {
        LraInstExpansion::Binary(and,_,_)=>and,
        LraInstExpansion::Between{..}=>true,
        _=>false,
    }
}

spec fn lra_inst_recipe_sem(r:LraInstExpansion,t:IndexedTrace,e:Seq<real>) -> bool {
    match r {
        LraInstExpansion::Leaf(p,i)=>lra_instantiate_eval(*p,t,i as int,e),
        LraInstExpansion::False=>false,
        LraInstExpansion::Unary(op,p)=>match op {
            LraInstUnary::Copy=>lra_inst_task_sem(p,t,e),
            LraInstUnary::Not=>!lra_inst_task_sem(p,t,e),
            LraInstUnary::Adom=>exists|z:real| #![trigger seq![z]]
                lra_eval_active_domain(t,z,0,t.ts_spec().len() as int) && lra_inst_task_sem(p,t,seq![z]+e),
            LraInstUnary::Project=>exists|z:real| #![trigger seq![z]] lra_inst_task_sem(p,t,seq![z]+e),
        },
        _=>{
            if lra_inst_recipe_and(r) {
                forall|k:nat| k<lra_inst_recipe_count(r) ==> #[trigger] lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e)
            } else {
                exists|k:nat| k<lra_inst_recipe_count(r) && #[trigger] lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e)
            }
        },
    }
}

spec fn lra_inst_recipe_width(r:LraInstExpansion,task:LraInstTask,k:nat,d:nat,cap:nat) -> bool {
    let depth=match r { LraInstExpansion::Unary(LraInstUnary::Adom|LraInstUnary::Project,_)=>d+1, _=>d };
    lra_inst_task_width(lra_inst_recipe_child(r,k),depth,cap)<=lra_inst_task_width(task,d,cap)
}

spec fn lra_inst_task_rank(task:LraInstTask) -> nat {
    match task {
        LraInstTask::At(p,_)=>2*affine_query_wf_size(*p),
        LraInstTask::Witness{left,right,..}=>2*(affine_query_wf_size(*left)+affine_query_wf_size(*right))+1,
    }
}

spec fn lra_inst_recipe_valid(r:LraInstExpansion,task:LraInstTask,t:IndexedTrace) -> bool {
    &&& (match r {
        LraInstExpansion::Leaf(p,i) =>
            task==LraInstTask::At(p,i) && (*p is Atom || *p is Rel || *p is Tp),
        LraInstExpansion::Points(_,lo,hi)|LraInstExpansion::Witnesses{lo,hi,..} => lo<=hi<=t.ts_spec().len(),
        LraInstExpansion::Between{lo,hi,event,..} => lo<=hi<=t.ts_spec().len() && hi-lo<usize::MAX && event<t.ts_spec().len(),
        _=>true,
    })
    &&& lra_inst_recipe_count(r)<=t.ts_spec().len()+1
    &&& (forall|k:nat| k<lra_inst_recipe_count(r) ==> #[trigger] lra_inst_task_rank(lra_inst_recipe_child(r,k))<lra_inst_task_rank(task))
    &&& (forall|k:nat| k<lra_inst_recipe_count(r) ==> #[trigger] lra_inst_task_wf(lra_inst_recipe_child(r,k),t))
    &&& (forall|e:Seq<real>| #[trigger] lra_inst_recipe_sem(r,t,e)==lra_inst_task_sem(task,t,e))
    &&& (forall|k:nat,d:nat,cap:nat| k<lra_inst_recipe_count(r) ==>
        #[trigger] lra_inst_recipe_width(r,task,k,d,cap))
}

fn lra_inst_count(r:LraInstExpansion) -> (n:usize)
    requires match r {
        LraInstExpansion::Points(_,lo,hi) | LraInstExpansion::Witnesses{lo,hi,..} => lo<=hi,
        LraInstExpansion::Between{lo,hi,..} => lo<=hi && hi-lo<usize::MAX,
        _=>true,
    },
    ensures n==lra_inst_recipe_count(r),
{
    match r {
        LraInstExpansion::Leaf(..) | LraInstExpansion::False => 0,
        LraInstExpansion::Unary(..)=>1,
        LraInstExpansion::Binary(..)=>2,
        LraInstExpansion::Points(_,lo,hi) | LraInstExpansion::Witnesses{lo,hi,..} => hi-lo,
        LraInstExpansion::Between{lo,hi,..}=>hi-lo+1,
    }
}

fn lra_inst_child<'a>(r:LraInstExpansion<'a>,k:usize) -> (out:LraInstTask<'a>)
    requires k<lra_inst_recipe_count(r),
        match r {
            LraInstExpansion::Points(_,lo,hi) | LraInstExpansion::Witnesses{lo,hi,..}
                | LraInstExpansion::Between{lo,hi,..} => lo<=hi,
            _=>true,
        },
    ensures out==lra_inst_recipe_child(r,k as nat),
{
    match r {
        LraInstExpansion::Unary(_,p)=>p,
        LraInstExpansion::Binary(_,p,q)=>if k==0 {p} else {q},
        LraInstExpansion::Points(p,lo,_)=>LraInstTask::At(p,lo+k),
        LraInstExpansion::Witnesses{left,right,anchor,lo,past,..} =>
            LraInstTask::Witness{left,right,anchor,event:lo+k,past},
        LraInstExpansion::Between{left,right,lo,event,..} => if k==0 {LraInstTask::At(right,event)}
            else {LraInstTask::At(left,lo+(k-1))},
        _=>unreachable!(),
    }
}


#[verifier::spinoff_prover]
proof fn lemma_lra_inst_point_window(r:LraInstExpansion,task:LraInstTask,t:IndexedTrace,iv:Interval,past:bool,lo:usize,hi:usize,anchor:usize)
    requires t.wf_spec(),lra_inst_task_wf(task,t),
        match (task,r) {
            (LraInstTask::At(p,i), LraInstExpansion::Points(q,a,b)) =>
                i==anchor && a==lo && b==hi && (if past { *p==QueryPlan::Once(iv,Box::new(*q)) }
                    else { *p==QueryPlan::Eventually(iv,Box::new(*q)) }),
            _=>false,
        },
        0<=lo<=hi<=t.ts_spec().len(),
        forall|j:int| 0<=j<t.ts_spec().len() ==> (lo<=j<hi)==
            #[trigger] crate::ast_macros::time_window_member(t.ts_spec(),iv,anchor as int,j,past),
    ensures lra_inst_recipe_valid(r,task,t),
{
    let (p,i)=match task {LraInstTask::At(p,i)=>(p,i), _=>{assert(false); (arbitrary(),0usize)}};
    let q=match r {LraInstExpansion::Points(q,_,_)=>q, _=>{assert(false); arbitrary()}};
    assert forall|k:nat| k<lra_inst_recipe_count(r) implies
        #[trigger] lra_inst_task_rank(lra_inst_recipe_child(r,k))<lra_inst_task_rank(task) by {}
    assert forall|k:nat| k<lra_inst_recipe_count(r) implies #[trigger] lra_inst_task_wf(lra_inst_recipe_child(r,k),t) by {}
    assert forall|k:nat,d:nat,cap:nat| k<lra_inst_recipe_count(r) implies
        #[trigger] lra_inst_recipe_width(r,task,k,d,cap) by {
        if past { assert(*p==QueryPlan::Once(iv,Box::new(*q))); }
        else { assert(*p==QueryPlan::Eventually(iv,Box::new(*q))); }
    }
    assert forall|e:Seq<real>| #[trigger] lra_inst_recipe_sem(r,t,e)==lra_inst_task_sem(task,t,e) by {
        reveal_with_fuel(lra_affine_eval_tree,2);
        reveal_with_fuel(lra_eval_tree,2);
        let ts=t.ts_spec();
        let allowed=|j:int| crate::ast_macros::time_window_member(ts,iv,i as int,j,past);
        if lra_inst_recipe_sem(r,t,e) {
            let k=choose|k:nat| k<lra_inst_recipe_count(r) && #[trigger] lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e);
            let j=lo as int+k as int;
            assert(lra_inst_task_sem(LraInstTask::At(q,j as usize),t,e));
            assert(crate::ast_macros::time_window_member(ts,iv,i as int,j,past));
            assert(lra_instantiate_eval(*p,t,i as int,e));
        }
        if lra_inst_task_sem(task,t,e) {
            let j=choose|j:int| #![trigger ts[j]] 0<=j<ts.len()
                && allowed(j) && lra_instantiate_eval(*q,t,j,e);
            assert(0<=j<ts.len());
            assert(crate::ast_macros::time_window_member(ts,iv,i as int,j,past));
            assert(lo<=j<hi);
            let k=(j-lo as int) as nat;
            assert(lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lra_inst_witness_window(r:LraInstExpansion,task:LraInstTask,t:IndexedTrace,iv:Interval)
    requires t.wf_spec(),lra_inst_task_wf(task,t),
        match (task,r) {
            (LraInstTask::At(p,i), LraInstExpansion::Witnesses{left,right,anchor,lo,hi,past}) =>
                anchor==i && lo<=hi<=t.ts_spec().len()
                && (if past {hi<=anchor+1 && *p==QueryPlan::Since(iv,Box::new(*left),Box::new(*right))}
                    else {anchor<=lo && *p==QueryPlan::Until(iv,Box::new(*left),Box::new(*right))})
                && (forall|j:int| 0<=j<t.ts_spec().len() ==> (lo<=j<hi)==
                    #[trigger] crate::ast_macros::time_window_member(t.ts_spec(),iv,i as int,j,past)),
            _=>false,
        },
    ensures lra_inst_recipe_valid(r,task,t),
{
    let (p,i)=match task {LraInstTask::At(p,i)=>(p,i), _=>{assert(false); (arbitrary(),0usize)}};
    let (left,right,anchor,lo,hi,past)=match r {LraInstExpansion::Witnesses{left,right,anchor,lo,hi,past}=>(left,right,anchor,lo,hi,past), _=>{assert(false); arbitrary()}};
    assert forall|k:nat| k<lra_inst_recipe_count(r) implies
        #[trigger] lra_inst_task_rank(lra_inst_recipe_child(r,k))<lra_inst_task_rank(task) by {}
    assert forall|k:nat| k<lra_inst_recipe_count(r) implies #[trigger] lra_inst_task_wf(lra_inst_recipe_child(r,k),t) by {
        let j=lo as int+k as int;
        assert(lo<=j<hi);
        if past { assert(j<=i); } else { assert(i<=j); }
    }
    assert forall|k:nat,d:nat,cap:nat| k<lra_inst_recipe_count(r) implies
        #[trigger] lra_inst_recipe_width(r,task,k,d,cap) by {
        if past { assert(*p==QueryPlan::Since(iv,Box::new(*left),Box::new(*right))); }
        else { assert(*p==QueryPlan::Until(iv,Box::new(*left),Box::new(*right))); }
    }
    assert forall|e:Seq<real>| #[trigger] lra_inst_recipe_sem(r,t,e)==lra_inst_task_sem(task,t,e) by {
        reveal_with_fuel(lra_affine_eval_tree,2);
        reveal_with_fuel(lra_eval_tree,2);
        let ts=t.ts_spec();
        let allowed=|j:int| crate::ast_macros::time_window_member(ts,iv,i as int,j,past);
        let witness=|j:usize| LraInstTask::Witness{left,right,anchor,event:j,past};
        if lra_inst_recipe_sem(r,t,e) {
            let k=choose|k:nat| k<lra_inst_recipe_count(r) && #[trigger] lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e);
            let j=lo as int+k as int;
            assert(lra_inst_task_sem(witness(j as usize),t,e));
            assert(crate::ast_macros::time_window_member(ts,iv,i as int,j,past));
            assert(lra_instantiate_eval(*p,t,i as int,e));
        }
        if lra_inst_task_sem(task,t,e) {
            let horizon=ts.len() as int;
            let qr=lra_affine_eval_tree(*right);
            let pl=lra_affine_eval_tree(*left);
            let clock=|k:int| lra_rat_value(ts[k].view_rat());
            let j=if past {
                let j=choose|j:int| #![trigger ts[j]] 0<=j<horizon && j<=i
                    && lra_real_interval(iv,clock(i as int)-clock(j))
                    && lra_eval_tree(qr,t,j,e,0,horizon)
                    && (forall|k:int| #[trigger] lra_eval_in_range(k,0,horizon) ==> j<k ==> k<=i ==> lra_eval_tree(pl,t,k,e,0,horizon));
                assert(lra_inst_task_sem(witness(j as usize),t,e));
                j
            } else {
                let j=choose|j:int| #![trigger ts[j]] 0<=j<horizon && i<=j
                    && lra_real_interval(iv,clock(j)-clock(i as int))
                    && lra_eval_tree(qr,t,j,e,0,horizon)
                    && (forall|k:int| #[trigger] lra_eval_in_range(k,0,horizon) ==> i<=k ==> k<j ==> lra_eval_tree(pl,t,k,e,0,horizon));
                assert(lra_inst_task_sem(witness(j as usize),t,e));
                j
            };
            assert(0<=j<ts.len());
            assert(crate::ast_macros::time_window_member(ts,iv,i as int,j,past));
            assert(lo<=j<hi);
            let k=(j-lo as int) as nat;
            assert(lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lra_inst_between(r:LraInstExpansion,task:LraInstTask,t:IndexedTrace)
    requires t.wf_spec(),lra_inst_task_wf(task,t),
        match (task,r) {
            (LraInstTask::Witness{left,right,anchor,event,past},LraInstExpansion::Between{left:l,right:q,lo,hi,event:j}) =>
                left==l && right==q && event==j
                && (if past {lo==event+1 && hi==anchor+1} else {lo==anchor && hi==event}),
            _=>false,
        },
    ensures lra_inst_recipe_valid(r,task,t),
{
    let (left,right,anchor,event,past)=match task {LraInstTask::Witness{left,right,anchor,event,past}=>(left,right,anchor,event,past), _=>{assert(false); arbitrary()}};
    let (lo,hi)=match r {LraInstExpansion::Between{lo,hi,..}=>(lo,hi), _=>{assert(false); arbitrary()}};
    assert(lo<=hi<=t.ts_spec().len());
    assert(hi-lo<usize::MAX);
    assert(event<t.ts_spec().len());
    assert(lra_inst_recipe_count(r)<=t.ts_spec().len()+1);
    assert forall|k:nat| k<lra_inst_recipe_count(r) implies
        #[trigger] lra_inst_task_rank(lra_inst_recipe_child(r,k))<lra_inst_task_rank(task) by {}
    assert forall|k:nat| k<lra_inst_recipe_count(r) implies #[trigger] lra_inst_task_wf(lra_inst_recipe_child(r,k),t) by {}
    assert forall|k:nat,d:nat,cap:nat| k<lra_inst_recipe_count(r) implies
        #[trigger] lra_inst_recipe_width(r,task,k,d,cap) by {}
    assert forall|e:Seq<real>| #[trigger] lra_inst_recipe_sem(r,t,e)==lra_inst_task_sem(task,t,e) by {
        reveal_with_fuel(lra_affine_eval_tree,2);
        reveal_with_fuel(lra_eval_tree,2);
        if lra_inst_recipe_sem(r,t,e) {
            assert(lra_inst_recipe_count(r)>0);
            assert(lra_inst_task_sem(lra_inst_recipe_child(r,0),t,e));
            assert(lra_instantiate_eval(*right,t,event as int,e));
            assert forall|j:int| #[trigger] lra_eval_in_range(j,0,t.ts_spec().len() as int)
                && lo<=j<hi implies lra_instantiate_eval(*left,t,j,e) by {
                let k=(j-lo+1) as nat;
                assert(k<lra_inst_recipe_count(r));
                assert(lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e));
                assert(lra_instantiate_eval(*left,t,j,e));
            }
        }
        if lra_inst_task_sem(task,t,e) {
            assert forall|k:nat| k<lra_inst_recipe_count(r) implies #[trigger] lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e) by {
                if k>0 {
                    let j=lo as int +k as int-1;
                    assert(lra_eval_in_range(j,0,t.ts_spec().len() as int));
                    assert(lra_instantiate_eval(*left,t,j,e));
                }
            }
        }
    }
}

fn lra_inst_adjacent(ts:&[ExactRat], iv:&Interval, i:usize, past:bool) -> (out:Option<usize>)
    requires i<ts@.len(), crate::trace::monotone_times_spec(ts@), iv.wf(),
    ensures
        match out {
            Some(j)=>j<ts@.len() && (if past {j+1==i} else {i+1==j}),
            None=>true,
        },
        out.is_some() == (if past {
            0<i && crate::ast_macros::time_window_member(ts@,*iv,i as int,i as int-1,true)
        } else {
            i+1<ts@.len() && crate::ast_macros::time_window_member(ts@,*iv,i as int,i as int+1,false)
        }),
{
    let j=if past {
        if i==0 { return None; }
        i-1
    } else {
        if i>=ts.len()-1 { return None; }
        i+1
    };
    let a=if past { &ts[i] } else { &ts[j] };
    let b=if past { &ts[j] } else { &ts[i] };
    let d=a.sub(b);
    proof {
        use crate::num::rat_sub;
        let raw=rat_sub(a.view_rat(),b.view_rat());
        crate::locality::lemma_time_shift(a.view_rat(),b.view_rat());
        crate::locality::lemma_real_fraction_order(d.view_rat(),raw);
        let rv=lra_rat_value(d.view_rat());
        crate::locality::lemma_real_fraction_order(iv.left.view_rat(),d.view_rat());
        if let RightBound::Finite(r)=&iv.right {
            crate::locality::lemma_real_fraction_order(d.view_rat(),r.view_rat());
        }
        assert(iv.contains_rat_spec(d.view_rat())==lra_real_interval(*iv,rv));
    }
    if iv.contains(&d) { Some(j) } else { None }
}

#[verifier::spinoff_prover]
proof fn lemma_lra_inst_boolean(p:&QueryPlan,q:&QueryPlan,root:&QueryPlan,t:IndexedTrace,i:usize,and:bool)
    requires
        t.wf_spec(), lra_inst_task_wf(LraInstTask::At(root,i),t),
        *root==(if and { QueryPlan::Conj(Box::new(*p),Box::new(*q)) }
            else { QueryPlan::Disj(Box::new(*p),Box::new(*q)) }),
    ensures lra_inst_recipe_valid(LraInstExpansion::Binary(and,LraInstTask::At(p,i),LraInstTask::At(q,i)),LraInstTask::At(root,i),t),
{
    let l=LraInstTask::At(p,i);
    let r=LraInstTask::At(q,i);
    let root=LraInstTask::At(root,i);
    let out=LraInstExpansion::Binary(and,l,r);
    assert forall|k:nat| k<lra_inst_recipe_count(out) implies
        #[trigger] lra_inst_task_wf(lra_inst_recipe_child(out,k),t) by {}
    assert forall|k:nat| k<lra_inst_recipe_count(out) implies
        #[trigger] lra_inst_task_rank(lra_inst_recipe_child(out,k))<lra_inst_task_rank(root) by {}
    assert forall|k:nat,d:nat,cap:nat| k<lra_inst_recipe_count(out) implies
        #[trigger] lra_inst_recipe_width(out,root,k,d,cap) by {}
    assert forall|e:Seq<real>| #[trigger] lra_inst_recipe_sem(out,t,e)==lra_inst_task_sem(root,t,e) by {
        assert(lra_inst_recipe_child(out,0)==l);
        assert(lra_inst_recipe_child(out,1)==r);
        if and && lra_inst_recipe_sem(out,t,e) {
            assert(lra_inst_task_sem(l,t,e));
            assert(lra_inst_task_sem(r,t,e));
        }
        if and && lra_inst_task_sem(root,t,e) {
            assert forall|k:nat| k<2 implies #[trigger] lra_inst_task_sem(lra_inst_recipe_child(out,k),t,e) by {
                if k==0 { assert(lra_inst_recipe_child(out,k)==l); } else { assert(lra_inst_recipe_child(out,k)==r); }
            }
        }
        if !and && lra_inst_recipe_sem(out,t,e) {
            let k=choose|k:nat| k<2 && #[trigger] lra_inst_task_sem(lra_inst_recipe_child(out,k),t,e);
            if k==0 { assert(lra_inst_recipe_child(out,k)==l); } else { assert(lra_inst_recipe_child(out,k)==r); }
        }
        if !and && lra_inst_task_sem(root,t,e) {
            if lra_inst_task_sem(l,t,e) { assert(lra_inst_recipe_sem(out,t,e)); }
            else { assert(lra_inst_task_sem(r,t,e)); assert(lra_inst_recipe_sem(out,t,e)); }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lra_inst_unary(root:&QueryPlan,child:&QueryPlan,t:IndexedTrace,i:usize,op:LraInstUnary)
    requires
        t.wf_spec(),lra_inst_task_wf(LraInstTask::At(root,i),t),
        match op {
            LraInstUnary::Not=>*root==QueryPlan::Neg(Box::new(*child)),
            LraInstUnary::Adom=>*root==QueryPlan::Adom(Box::new(*child)),
            LraInstUnary::Project=>*root==QueryPlan::Project(Box::new(*child)),
            _=>false,
        },
    ensures lra_inst_recipe_valid(LraInstExpansion::Unary(op,LraInstTask::At(child,i)),LraInstTask::At(root,i),t),
{
    let child=LraInstTask::At(child,i);
    let root=LraInstTask::At(root,i);
    let out=LraInstExpansion::Unary(op,child);
    assert forall|k:nat| k<lra_inst_recipe_count(out) implies
        #[trigger] lra_inst_task_wf(lra_inst_recipe_child(out,k),t) by {}
    assert forall|k:nat| k<lra_inst_recipe_count(out) implies
        #[trigger] lra_inst_task_rank(lra_inst_recipe_child(out,k))<lra_inst_task_rank(root) by {}
    assert forall|k:nat,d:nat,cap:nat| k<lra_inst_recipe_count(out) implies
        #[trigger] lra_inst_recipe_width(out,root,k,d,cap) by {}
    assert forall|e:Seq<real>| #[trigger] lra_inst_recipe_sem(out,t,e)==lra_inst_task_sem(root,t,e) by {
        reveal_with_fuel(lra_affine_eval_tree,2);
        reveal_with_fuel(lra_eval_tree,2);
        match op { LraInstUnary::Not | LraInstUnary::Project | LraInstUnary::Adom => {}, _=>assert(false) }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lra_inst_adjacent(root:&QueryPlan,child:&QueryPlan,t:IndexedTrace,i:usize,iv:Interval,past:bool,at:Option<usize>)
    requires
        t.wf_spec(),lra_inst_task_wf(LraInstTask::At(root,i),t),
        *root==(if past {QueryPlan::Prev(iv,Box::new(*child))} else {QueryPlan::Next(iv,Box::new(*child))}),
        match at {
            Some(j)=>j<t.ts_spec().len() && (if past {j+1==i} else {i+1==j}),
            None=>true,
        },
        at.is_some() == (if past {
            0<i && crate::ast_macros::time_window_member(t.ts_spec(),iv,i as int,i as int-1,true)
        } else {
            i+1<t.ts_spec().len() && crate::ast_macros::time_window_member(t.ts_spec(),iv,i as int,i as int+1,false)
        }),
    ensures lra_inst_recipe_valid(
        match at {Some(j)=>LraInstExpansion::Unary(LraInstUnary::Copy,LraInstTask::At(child,j)),None=>LraInstExpansion::False},
        LraInstTask::At(root,i),t),
{
    let root=LraInstTask::At(root,i);
    let out=match at {Some(j)=>LraInstExpansion::Unary(LraInstUnary::Copy,LraInstTask::At(child,j)),None=>LraInstExpansion::False};
    assert forall|k:nat| k<lra_inst_recipe_count(out) implies
        #[trigger] lra_inst_task_wf(lra_inst_recipe_child(out,k),t) by {}
    assert forall|k:nat| k<lra_inst_recipe_count(out) implies
        #[trigger] lra_inst_task_rank(lra_inst_recipe_child(out,k))<lra_inst_task_rank(root) by {}
    assert forall|k:nat,d:nat,cap:nat| k<lra_inst_recipe_count(out) implies
        #[trigger] lra_inst_recipe_width(out,root,k,d,cap) by {}
    assert forall|e:Seq<real>| #[trigger] lra_inst_recipe_sem(out,t,e)==lra_inst_task_sem(root,t,e) by {
        reveal_with_fuel(lra_affine_eval_tree,2);
        reveal_with_fuel(lra_eval_tree,2);
        if past { assert(lra_inst_recipe_sem(out,t,e)==lra_inst_task_sem(root,t,e)); }
        else { assert(lra_inst_recipe_sem(out,t,e)==lra_inst_task_sem(root,t,e)); }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn lra_inst_expand<'a>(task:LraInstTask<'a>,t:&IndexedTrace) -> (out:LraInstExpansion<'a>)
    requires t.wf_spec(), lra_inst_task_wf(task,*t),
    ensures lra_inst_recipe_valid(out,task,*t),
{
    let ts=t.ts();
    let out=match task {
        LraInstTask::At(p,i)=>match p {
            QueryPlan::Atom(_) | QueryPlan::Tp(_) | QueryPlan::Rel{..} => LraInstExpansion::Leaf(p,i),
            QueryPlan::Neg(q)=>{
                proof { lemma_lra_inst_unary(p,&**q,*t,i,LraInstUnary::Not); }
                LraInstExpansion::Unary(LraInstUnary::Not,LraInstTask::At(&**q,i))
            },
            QueryPlan::Adom(q)=>{
                proof { lemma_lra_inst_unary(p,&**q,*t,i,LraInstUnary::Adom); }
                LraInstExpansion::Unary(LraInstUnary::Adom,LraInstTask::At(&**q,i))
            },
            QueryPlan::Project(q)=>{
                proof { lemma_lra_inst_unary(p,&**q,*t,i,LraInstUnary::Project); }
                LraInstExpansion::Unary(LraInstUnary::Project,LraInstTask::At(&**q,i))
            },
            QueryPlan::Conj(q,r)|QueryPlan::Disj(q,r)=>{
                let and=matches!(p,QueryPlan::Conj(..));
                proof { lemma_lra_inst_boolean(&**q,&**r,p,*t,i,and); }
                LraInstExpansion::Binary(and,LraInstTask::At(&**q,i),LraInstTask::At(&**r,i))
            },
            QueryPlan::Prev(iv,q)|QueryPlan::Next(iv,q)=>{
                let past=matches!(p,QueryPlan::Prev(..));
                let j=lra_inst_adjacent(ts,iv,i,past);
                proof { lemma_lra_inst_adjacent(p,&**q,*t,i,*iv,past,j); }
                match j {
                    Some(j)=>LraInstExpansion::Unary(LraInstUnary::Copy,LraInstTask::At(&**q,j)),
                    None=>LraInstExpansion::False,
                }
            },
            QueryPlan::Once(iv,q)|QueryPlan::Eventually(iv,q)=>{
                let past=matches!(p,QueryPlan::Once(..));
                let range=if past {crate::ast_macros::verified_past_window_range(ts,iv,i)}
                    else {crate::ast_macros::verified_future_window_range(ts,iv,i)};
                let r=LraInstExpansion::Points(&**q,range.start,range.end);
                proof { lemma_lra_inst_point_window(r,task,*t,*iv,past,range.start,range.end,i); }
                r
            },
            QueryPlan::Since(iv,l,q)|QueryPlan::Until(iv,l,q)=>{
                let past=matches!(p,QueryPlan::Since(..));
                let range=if past {crate::ast_macros::verified_past_window_range(ts,iv,i)}
                    else {crate::ast_macros::verified_future_window_range(ts,iv,i)};
                let r=LraInstExpansion::Witnesses{left:&**l,right:&**q,anchor:i,lo:range.start,hi:range.end,past};
                proof { lemma_lra_inst_witness_window(r,task,*t,*iv); }
                r
            },
        },
        LraInstTask::Witness{left,right,anchor,event,past}=>{
            let (lo,hi)=if past {(event+1,anchor+1)} else {(anchor,event)};
            let out=LraInstExpansion::Between{left,right,lo,hi,event};
            proof { lemma_lra_inst_between(out,task,*t); }
            out
        },
    };
    out
}

spec fn lra_inst_value_at(r:LraInstExpansion,values:Seq<QFLinearFormula>,t:IndexedTrace,k:int) -> bool {
    lra_inst_result(lra_inst_recipe_child(r,k as nat),values[k],t)
}

spec fn lra_inst_values_refine(r:LraInstExpansion,values:Seq<QFLinearFormula>,t:IndexedTrace) -> bool {
    values.len()<=lra_inst_recipe_count(r) && forall|k:int| 0<=k<values.len() ==>
        #[trigger] lra_inst_value_at(r,values,t,k)
}

proof fn lemma_lra_inst_value_at(r:LraInstExpansion,values:Seq<QFLinearFormula>,t:IndexedTrace,k:int)
    requires lra_inst_values_refine(r,values,t),0<=k<values.len(),
    ensures lra_inst_result(lra_inst_recipe_child(r,k as nat),values[k],t),
{
    assert(lra_inst_value_at(r,values,t,k));
}

// Projection normalizes each atom to z op b(e) or 0 op b(e).
// Keep the full support of b even at slope zero. A missing slot makes
// the atom false, including when a coefficient happens to cancel.
spec fn proj_slope(p:ConstAffineExpr) -> real
    decreases p,
{
    match p {
        ConstAffineExpr::Const(_)=>0real,
        ConstAffineExpr::Var(i)=>if i==0 {1real} else {0real},
        ConstAffineExpr::Add(l,r)=>proj_slope(*l)+proj_slope(*r),
        ConstAffineExpr::Sub(l,r)=>proj_slope(*l)-proj_slope(*r),
        ConstAffineExpr::Smul(c,p)=>lra_rat_value(c.view_rat())*proj_slope(*p),
    }
}

spec fn proj_val(p:ConstAffineExpr,e:Seq<real>) -> Option<real> {
    lra_real_poly_eval(lra_affine_poly_view(p),e)
}

proof fn lemma_proj_slope(p:ConstAffineExpr,e:Seq<real>,z:real)
    ensures proj_val(p,seq![z]+e)==match proj_val(p,seq![0real]+e) {
        Some(b)=>Some(proj_slope(p)*z+b),None=>None,
    },
    decreases p,
{
    reveal_with_fuel(lra_real_poly_eval,3);
    match p {
        ConstAffineExpr::Const(_)=>{},
        ConstAffineExpr::Var(i)=>{
            if i==0 {assert((seq![z]+e)[0]==z);assert((seq![0real]+e)[0]==0real);}
            else if i<=e.len() {
                assert((seq![z]+e)[i as int]==e[i as int-1]);
                assert((seq![0real]+e)[i as int]==e[i as int-1]);
            }
        },
        ConstAffineExpr::Add(l,r)|ConstAffineExpr::Sub(l,r)=>{
            lemma_proj_slope(*l,e,z);lemma_proj_slope(*r,e,z);
            let a=proj_slope(*l);
            let b=proj_slope(*r);
            assert((a+b)*z==a*z+b*z && (a-b)*z==a*z-b*z) by (nonlinear_arith);
        },
        ConstAffineExpr::Smul(c,r)=>{
            lemma_proj_slope(*r,e,z);
            let a=lra_rat_value(c.view_rat());
            let m=proj_slope(*r);
            let b=proj_val(*r,seq![0real]+e).unwrap();
            assert(a*(m*z+b)==a*m*z+a*b) by (nonlinear_arith);
        },
    }
}

enum ProjFrame<'a> {
    Scale(&'a ExactRat),
    Left(bool, &'a ConstAffineExpr),
    Right(bool, ExactRat),
}

spec fn proj_frame_ok(f:ProjFrame) -> bool {
    match f {
        ProjFrame::Scale(q)=>q.wf(),
        ProjFrame::Left(_,p)=>lra_poly_wf(lra_affine_poly_view(*p)),
        ProjFrame::Right(_,v)=>v.wf(),
    }
}

spec fn proj_stack_ok(s:Seq<ProjFrame>) -> bool
    decreases s.len(),
{
    s.len()==0 || (proj_frame_ok(s.last()) && proj_stack_ok(s.drop_last()))
}

spec fn proj_budget(s:Seq<ProjFrame>) -> nat
    decreases s.len(),
{
    if s.len()==0 {0} else {proj_budget(s.drop_last())+match s.last() {
        ProjFrame::Left(_,q)=>3*affine_rats_wf_size(*q)+2,
        _=>1nat,
    }}
}

spec fn proj_apply(f:ProjFrame,v:real) -> real {
    match f {
        ProjFrame::Scale(q)=>lra_rat_value(q.view_rat())*v,
        ProjFrame::Left(sub,p)=>if sub {v-proj_slope(*p)} else {v+proj_slope(*p)},
        ProjFrame::Right(sub,q)=>if sub {lra_rat_value(q.view_rat())-v} else {lra_rat_value(q.view_rat())+v},
    }
}

spec fn proj_finish(s:Seq<ProjFrame>,v:real) -> real
    decreases s.len(),
{
    if s.len()==0 {v} else {proj_finish(s.drop_last(),proj_apply(s.last(),v))}
}

proof fn lemma_proj_push(s:Seq<ProjFrame>,f:ProjFrame)
    ensures proj_stack_ok(s.push(f))==(proj_stack_ok(s)&&proj_frame_ok(f)),
        proj_budget(s.push(f))==proj_budget(s)+match f {
            ProjFrame::Left(_,q)=>3*affine_rats_wf_size(*q)+2,
            _=>1nat,
        },
        forall|v:real| #[trigger] proj_finish(s.push(f),v)==proj_finish(s,proj_apply(f,v)),
{
    assert(s.push(f).drop_last() =~= s);
}

proof fn lemma_proj_zero_one()
    ensures lra_rat_value((0int,1int))==0real,lra_rat_value((1int,1int))==1real,
{
    assert(0real/1real==0real && 1real/1real==1real) by (nonlinear_arith);
}

fn proj_coefficient(root:&ConstAffineExpr) -> (out:ExactRat)
    requires lra_poly_wf(lra_affine_poly_view(*root)),
    ensures out.wf(),lra_rat_value(out.view_rat())==proj_slope(*root),
{
    let mut stack:Vec<ProjFrame> = Vec::new();
    let mut next=Some(root);
    let mut result=ExactRat::zero();
    loop
        invariant
            proj_stack_ok(stack@),
            match next {Some(m)=>lra_poly_wf(lra_affine_poly_view(*m)),None=>result.wf()},
            proj_finish(stack@,match next {Some(m)=>proj_slope(*m),None=>lra_rat_value(result.view_rat())})==proj_slope(*root),
        decreases proj_budget(stack@)+match next {Some(m)=>3*affine_rats_wf_size(*m),None=>0nat},
    {
        let ghost prior=stack@;
        proof {lemma_proj_zero_one();}
        if let Some(node)=next {
            next=None;
            match node {
                ConstAffineExpr::Const(_)=>result=ExactRat::zero(),
                ConstAffineExpr::Var(i)=>result=if *i==0 {ExactRat::one()} else {ExactRat::zero()},
                ConstAffineExpr::Smul(c,p)=>{
                    proof { reveal_with_fuel(lra_poly_wf,2); }
                    let f=ProjFrame::Scale(c);
                    proof {lemma_proj_push(stack@,f);}
                    stack.push(f);
                    next=Some(&**p);
                },
                ConstAffineExpr::Add(p,q)|ConstAffineExpr::Sub(p,q)=>{
                    let f=ProjFrame::Left(matches!(node,ConstAffineExpr::Sub(..)),q);
                    proof {lemma_proj_push(stack@,f);}
                    stack.push(f);
                    next=Some(&**p);
                },
            }
        } else {
            if stack.len()==0 { return result; }
            let f=stack.pop().unwrap();
            proof {assert(prior =~= stack@.push(f)); lemma_proj_push(stack@,f);}
            match f {
                ProjFrame::Scale(c)=>result=dual_mul(c,&result),
                ProjFrame::Left(sub,q)=>{
                    let r=ProjFrame::Right(sub,result);
                    proof {lemma_proj_push(stack@,r);}
                    stack.push(r);
                    next=Some(q);
                    result=ExactRat::zero();
                },
                ProjFrame::Right(sub,l)=>result=dual_add(&l,&result,sub),
            }
        }
    }
}

fn proj_inverse(q: &ExactRat) -> (inverse: Option<ExactRat>)
    requires q.wf(), lra_rat_value(q.view_rat()) != 0real,
    ensures
        inverse.is_some(),
        inverse.unwrap().wf(),
        lra_rat_value(inverse.unwrap().view_rat()) == 1real / lra_rat_value(q.view_rat()),
{
    let ghost a = q.view_rat();
    proof {
        assert(a.0 as real / a.1 as real == 0real <==> a.0 == 0)
            by (nonlinear_arith) requires a.1 > 0;
    }
    let one = ExactRat::one();
    let result = one.div_checked(q);
    proof {
        assert(result.is_some());
        let b = result.unwrap().view_rat();
        assert(b.0 * a.0 == a.1 * b.1);
        assert(b.0 as real / b.1 as real == 1real / (a.0 as real / a.1 as real))
            by (nonlinear_arith)
                requires a.1 > 0, b.1 > 0, a.0 != 0, b.0 * a.0 == a.1 * b.1;
    }
    result
}

spec fn proj_unit(a:ConstAffineAtom) -> bool {
    a.lhs==ConstAffineExpr::Var(0)
}

spec fn proj_eval(f:QFLinearFormula,e:Seq<real>,z:real) -> bool
    decreases f,
{
    match f {
        QFLinearFormula::Atom(a)=>match proj_val(a.rhs,e) {
            Some(b)=>lra_real_cmp(a.op,if proj_unit(a) {z} else {0real},b),
            None=>false,
        },
        QFLinearFormula::Neg(p)=>!proj_eval(*p,e,z),
        QFLinearFormula::Conj(p,q)=>proj_eval(*p,e,z)&&proj_eval(*q,e,z),
        QFLinearFormula::Disj(p,q)=>proj_eval(*p,e,z)||proj_eval(*q,e,z),
    }
}

spec fn proj_need(f:QFLinearFormula,d:nat,cap:nat) -> nat
    decreases f,
{
    match f {
        QFLinearFormula::Atom(a)=>lra_poly_need(lra_affine_poly_view(a.rhs),d,cap),
        QFLinearFormula::Neg(p)=>proj_need(*p,d,cap),
        QFLinearFormula::Conj(p,q)|QFLinearFormula::Disj(p,q)=>lra_need_max(proj_need(*p,d,cap),proj_need(*q,d,cap)),
    }
}

spec fn proj_normalized(p:QFLinearFormula,q:QFLinearFormula) -> bool {
    &&& lra_qf_wf(q)
    &&& forall|e:Seq<real>,z:real| #[trigger] proj_eval(q,e,z)==lra_qf_eval(p,seq![z]+e)
    &&& forall|d:nat,c:nat| #[trigger] proj_need(q,d,c)<=lra_qf_need(p,d+1,c)
}

proof fn lemma_proj_divide(op:CmpOp,m:real,z:real,b:real)
    requires m!=0real,
    ensures lra_real_cmp(op,m*z,b)==lra_real_cmp(if m<0real {op.rev_spec()} else {op},z,(1real/m)*b),
{
    assert((m*z<b)==(if m>0real {z<(1real/m)*b} else {z>(1real/m)*b}) &&
        (m*z==b)==(z==(1real/m)*b)) by (nonlinear_arith) requires m!=0real;
    match op {
        CmpOp::Eq=>{},CmpOp::Ne=>{},CmpOp::Lt=>{},CmpOp::Gt=>{},CmpOp::Le=>{},CmpOp::Ge=>{},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_proj_atom(a:ConstAffineAtom,v:ConstAffineAtom,zero:ExactRat,inverse:ExactRat)
    requires lra_qf_wf(QFLinearFormula::Atom(a)),zero.wf(),lra_rat_value(zero.view_rat())==0real,
        ({
            let m=proj_slope(a.lhs)-proj_slope(a.rhs);
            let b=ConstAffineExpr::Sub(Box::new(lra_affine_subst_model(a.rhs,zero)),Box::new(lra_affine_subst_model(a.lhs,zero)));
            if m==0real {
                v.op==a.op && v.lhs==ConstAffineExpr::Const(zero) && v.rhs==b
            } else {
                &&& v.op==(if m<0real {a.op.rev_spec()} else {a.op})
                &&& v.lhs==ConstAffineExpr::Var(0)
                &&& inverse.wf() && lra_rat_value(inverse.view_rat())==1real/m
                &&& v.rhs==ConstAffineExpr::Smul(inverse,Box::new(b))
            }
        }),
    ensures proj_normalized(QFLinearFormula::Atom(a),QFLinearFormula::Atom(v)),
{
    let m=proj_slope(a.lhs)-proj_slope(a.rhs);
    lemma_lra_affine_subst_model(a.rhs,zero,seq![],0,0);
    lemma_lra_affine_subst_model(a.lhs,zero,seq![],0,0);
    reveal_with_fuel(lra_affine_poly_view,3);
    reveal_with_fuel(lra_poly_wf,3);
    assert(lra_qf_wf(QFLinearFormula::Atom(v)));
    assert forall|d:nat,c:nat| #[trigger] proj_need(QFLinearFormula::Atom(v),d,c)<=lra_qf_need(QFLinearFormula::Atom(a),d+1,c) by {
        lemma_lra_affine_subst_model(a.rhs,zero,seq![],d,c);
        lemma_lra_affine_subst_model(a.lhs,zero,seq![],d,c);
        reveal_with_fuel(lra_poly_need,3);
    }
    assert forall|e:Seq<real>,z:real| #[trigger] proj_eval(QFLinearFormula::Atom(v),e,z)==lra_qf_eval(QFLinearFormula::Atom(a),seq![z]+e) by {
        lemma_lra_affine_subst_model(a.rhs,zero,e,0,0);
        lemma_lra_affine_subst_model(a.lhs,zero,e,0,0);
        lemma_proj_slope(a.lhs,e,z);
        lemma_proj_slope(a.rhs,e,z);
        reveal_with_fuel(lra_real_poly_eval,3);
        match (proj_val(a.lhs,seq![0real]+e),proj_val(a.rhs,seq![0real]+e)) {
            (Some(l),Some(r))=>{
                lemma_dual_difference(proj_slope(a.lhs),l,proj_slope(a.rhs),r,z,a.op);
                if m!=0real {lemma_proj_divide(a.op,m,z,r-l);}
            },
            _=>{},
        }
    }
}

fn proj_atom(a:&ConstAffineAtom) -> (out:QFLinearFormula)
    requires lra_qf_wf(QFLinearFormula::Atom(*a)),
    ensures proj_normalized(QFLinearFormula::Atom(*a),out),
{
    let m=dual_add(&proj_coefficient(&a.lhs),&proj_coefficient(&a.rhs),true);
    let zero=ExactRat::zero();
    let b=ConstAffineExpr::Sub(Box::new(lra_subst_affine_expr(&a.rhs,&zero)),Box::new(lra_subst_affine_expr(&a.lhs,&zero)));
    proof {
        lemma_proj_zero_one();
        let k=m.view_rat();
        assert((k.0 as real/k.1 as real==0real)==(k.0==0) && ((k.0 as real/k.1 as real) < 0real)==(k.0<0))
            by (nonlinear_arith) requires k.1>0;
    }
    if m.is_zero() {
        let v=ConstAffineAtom{op:a.op,lhs:ConstAffineExpr::Const(zero.clone_rat()),rhs:b};
        proof {lemma_proj_atom(*a,v,zero,zero);}
        QFLinearFormula::Atom(v)
    } else {
        let op=if m.lt_rat(&zero) {a.op.rev()} else {a.op};
        let inv=proj_inverse(&m).unwrap();
        let ghost g=inv;
        let v=ConstAffineAtom{op,lhs:ConstAffineExpr::Var(0),rhs:ConstAffineExpr::Smul(inv,Box::new(b))};
        proof {lemma_proj_atom(*a,v,zero,g);}
        QFLinearFormula::Atom(v)
    }
}

#[derive(Clone,Copy)]
enum ProjPass<'a> {
    Normalize,
    Below,
    At(&'a ConstAffineExpr, bool),
}

spec fn proj_pass_wf(s:ProjPass) -> bool {
    match s {ProjPass::At(b,_)=>lra_poly_wf(lra_affine_poly_view(*b)),_=>true}
}

spec fn proj_pass_need(s:ProjPass,d:nat,c:nat) -> nat {
    match s {ProjPass::At(b,_)=>lra_poly_need(lra_affine_poly_view(*b),d,c),_=>0}
}

spec fn proj_in_cell(s:ProjPass,e:Seq<real>,z:real,x:real) -> bool {
    match s {
        ProjPass::Normalize=>false,
        ProjPass::Below=>z<x,
        ProjPass::At(b,after)=>match proj_val(*b,e) {
            None=>false,
            Some(y)=>if after {y<z && (y<x ==> z<x)} else {z==y},
        },
    }
}

spec fn proj_region(p:QFLinearFormula,s:ProjPass,e:Seq<real>,z:real) -> bool
    decreases p,
{
    match p {
        QFLinearFormula::Atom(a)=>proj_unit(a) ==> match proj_val(a.rhs,e) {
            None=>true,Some(x)=>proj_in_cell(s,e,z,x),
        },
        QFLinearFormula::Neg(f)=>proj_region(*f,s,e,z),
        QFLinearFormula::Conj(f,g)|QFLinearFormula::Disj(f,g)=>proj_region(*f,s,e,z)&&proj_region(*g,s,e,z),
    }
}

spec fn proj_map_ok(p:QFLinearFormula,q:QFLinearFormula,s:ProjPass) -> bool {
    if s is Normalize {proj_normalized(p,q)} else {
        &&& lra_qf_wf(q)
        &&& forall|e:Seq<real>,z:real| #[trigger] proj_region(p,s,e,z) ==> lra_qf_eval(q,e)==proj_eval(p,e,z)
        &&& forall|d:nat,c:nat| #[trigger] lra_qf_need(q,d,c)<=lra_need_max(proj_need(p,d,c),proj_pass_need(s,d,c))
    }
}

fn proj_map_atom(a:&ConstAffineAtom,s:ProjPass) -> (out:QFLinearFormula)
    requires lra_qf_wf(QFLinearFormula::Atom(*a)),proj_pass_wf(s),
    ensures proj_map_ok(QFLinearFormula::Atom(*a),out,s),
{
    if let ProjPass::Normalize=s {return proj_atom(a);}
    let rhs=clone_lra_affine_expr(&a.rhs);
    let zero=ExactRat::zero();
    proof {lemma_proj_zero_one();}
    let (lhs,op)=if !matches!(a.lhs,ConstAffineExpr::Var(0)) {
        (ConstAffineExpr::Const(zero),a.op)
    } else {
        match s {
            ProjPass::At(b,false)=>(clone_lra_affine_expr(b),a.op),
            ProjPass::At(b,true)=>match a.op {
                CmpOp::Eq=>(clone_lra_affine_expr(&rhs),CmpOp::Ne),
                CmpOp::Ne=>(clone_lra_affine_expr(&rhs),CmpOp::Eq),
                CmpOp::Le|CmpOp::Lt=>(clone_lra_affine_expr(b),CmpOp::Lt),
                CmpOp::Ge|CmpOp::Gt=>(clone_lra_affine_expr(b),CmpOp::Ge),
            },
            _=>{
                let cmp=match a.op {
                    CmpOp::Eq|CmpOp::Gt|CmpOp::Ge=>CmpOp::Ne,
                    _=>CmpOp::Eq,
                };
                (clone_lra_affine_expr(&rhs),cmp)
            },
        }
    };
    let q=QFLinearFormula::Atom(ConstAffineAtom{lhs,op,rhs});
    assert forall|e:Seq<real>,z:real| #[trigger] proj_region(QFLinearFormula::Atom(*a),s,e,z)
        implies lra_qf_eval(q,e)==proj_eval(QFLinearFormula::Atom(*a),e,z) by {
        match a.op {
            CmpOp::Eq=>{},CmpOp::Ne=>{},CmpOp::Le=>{},CmpOp::Lt=>{},CmpOp::Ge=>{},CmpOp::Gt=>{},
        }
    }
    q
}

proof fn lemma_proj_map_neg(p:QFLinearFormula,q:QFLinearFormula,s:ProjPass)
    requires proj_map_ok(p,q,s),
    ensures proj_map_ok(QFLinearFormula::Neg(Box::new(p)),QFLinearFormula::Neg(Box::new(q)),s),
{
    let f=QFLinearFormula::Neg(Box::new(p));
    let g=QFLinearFormula::Neg(Box::new(q));
    if s is Normalize {
        assert(lra_qf_wf(g));
        assert forall|d:nat,c:nat| #[trigger] proj_need(g,d,c)<=lra_qf_need(f,d+1,c) by {
            assert(proj_need(q,d,c)<=lra_qf_need(p,d+1,c));
        }
        assert forall|e:Seq<real>,z:real| #[trigger] proj_eval(g,e,z)==lra_qf_eval(f,seq![z]+e) by {
            assert(proj_eval(q,e,z)==lra_qf_eval(p,seq![z]+e));
        }
    } else {
        assert forall|d:nat,c:nat| #[trigger] lra_qf_need(g,d,c)<=lra_need_max(proj_need(f,d,c),proj_pass_need(s,d,c)) by {
            assert(lra_qf_need(q,d,c)<=lra_need_max(proj_need(p,d,c),proj_pass_need(s,d,c)));
        }
        assert forall|e:Seq<real>,z:real| #[trigger] proj_region(f,s,e,z)
            implies !lra_qf_eval(q,e)==proj_eval(f,e,z) by {assert(proj_region(p,s,e,z));}
    }
}

spec fn proj_binary(l:QFLinearFormula,r:QFLinearFormula,and:bool) -> QFLinearFormula {
    if and {QFLinearFormula::Conj(Box::new(l),Box::new(r))}
    else {QFLinearFormula::Disj(Box::new(l),Box::new(r))}
}

proof fn lemma_proj_map_bin(p:QFLinearFormula,q:QFLinearFormula,l:QFLinearFormula,r:QFLinearFormula,and:bool,s:ProjPass)
    requires proj_map_ok(p,l,s),proj_map_ok(q,r,s),
    ensures proj_map_ok(proj_binary(p,q,and),proj_binary(l,r,and),s),
{
    let f=proj_binary(p,q,and);
    let g=proj_binary(l,r,and);
    assert(lra_qf_wf(g));
    if s is Normalize {
        assert forall|d:nat,c:nat| #[trigger] proj_need(g,d,c)<=lra_qf_need(f,d+1,c) by {
            assert(proj_need(l,d,c)<=lra_qf_need(p,d+1,c));
            assert(proj_need(r,d,c)<=lra_qf_need(q,d+1,c));
        }
        assert forall|e:Seq<real>,z:real| #[trigger] proj_eval(g,e,z)==lra_qf_eval(f,seq![z]+e) by {
            assert(proj_eval(l,e,z)==lra_qf_eval(p,seq![z]+e));
            assert(proj_eval(r,e,z)==lra_qf_eval(q,seq![z]+e));
        }
    } else {
        assert forall|d:nat,c:nat| #[trigger] lra_qf_need(g,d,c)<=lra_need_max(proj_need(f,d,c),proj_pass_need(s,d,c)) by {
            assert(lra_qf_need(l,d,c)<=lra_need_max(proj_need(p,d,c),proj_pass_need(s,d,c)));
            assert(lra_qf_need(r,d,c)<=lra_need_max(proj_need(q,d,c),proj_pass_need(s,d,c)));
        }
        assert forall|e:Seq<real>,z:real| #[trigger] proj_region(f,s,e,z)
            implies lra_qf_eval(g,e)==proj_eval(f,e,z) by {
            assert(proj_region(p,s,e,z)); assert(proj_region(q,s,e,z));
        }
    }
}

enum ProjMapFrame<'a> {
    Neg(&'a QFLinearFormula),
    Left(bool,&'a QFLinearFormula,&'a QFLinearFormula),
    Right(bool,&'a QFLinearFormula,&'a QFLinearFormula,QFLinearFormula),
}

spec fn proj_map_stack(stack:Seq<ProjMapFrame>,p:QFLinearFormula,root:QFLinearFormula,s:ProjPass) -> bool
    decreases stack.len(),
{
    if stack.len()==0 {p==root} else {
        match stack.last() {
            ProjMapFrame::Neg(f)=>p==*f && proj_map_stack(stack.drop_last(),QFLinearFormula::Neg(Box::new(*f)),root,s),
            ProjMapFrame::Left(a,l,r)=>p==*l && lra_qf_wf(*r) && proj_map_stack(stack.drop_last(),proj_binary(*l,*r,a),root,s),
            ProjMapFrame::Right(a,l,r,v)=>p==*r && proj_map_ok(*l,v,s) && proj_map_stack(stack.drop_last(),proj_binary(*l,*r,a),root,s),
        }
    }
}

spec fn proj_map_cost(stack:Seq<ProjMapFrame>) -> nat
    decreases stack.len(),
{
    if stack.len()==0 {0} else {proj_map_cost(stack.drop_last())+match stack.last() {
        ProjMapFrame::Left(_,_,r)=>2+lra_qf_subst_size(*r),_=>1nat,
    }}
}

proof fn lemma_proj_map_push(stack:Seq<ProjMapFrame>,f:ProjMapFrame,p:QFLinearFormula,root:QFLinearFormula,s:ProjPass)
    ensures
        proj_map_stack(stack.push(f),p,root,s)==match f {
            ProjMapFrame::Neg(x)=>p==*x && proj_map_stack(stack,QFLinearFormula::Neg(Box::new(*x)),root,s),
            ProjMapFrame::Left(a,l,r)=>p==*l && lra_qf_wf(*r) && proj_map_stack(stack,proj_binary(*l,*r,a),root,s),
            ProjMapFrame::Right(a,l,r,v)=>p==*r && proj_map_ok(*l,v,s) && proj_map_stack(stack,proj_binary(*l,*r,a),root,s),
        },
        proj_map_cost(stack.push(f))==proj_map_cost(stack)+match f {
            ProjMapFrame::Left(_,_,r)=>2+lra_qf_subst_size(*r),_=>1nat,
        },
{
    assert(stack.push(f).drop_last() =~= stack);
}

#[verifier::spinoff_prover]
fn proj_map(root:&QFLinearFormula,s:ProjPass) -> (out:QFLinearFormula)
    requires lra_qf_wf(*root),proj_pass_wf(s),
    ensures proj_map_ok(*root,out,s),
{
    let mut stack:Vec<ProjMapFrame> = Vec::new();
    let mut next=Some(root);
    let mut v=lra_qf_bool(false);
    let ghost mut p=*root;
    loop
        invariant
            proj_pass_wf(s),proj_map_stack(stack@,p,*root,s),
            match next {Some(x)=>p==*x && lra_qf_wf(*x),None=>proj_map_ok(p,v,s)},
        decreases proj_map_cost(stack@)+match next {Some(x)=>lra_qf_subst_size(*x),None=>0nat},
    {
        if let Some(node)=next {
            next=None;
            match node {
                QFLinearFormula::Atom(a)=>v=proj_map_atom(a,s),
                QFLinearFormula::Neg(x)=>{
                    let f=ProjMapFrame::Neg(x);
                    proof {lemma_proj_map_push(stack@,f,**x,*root,s);p=**x;}
                    stack.push(f);
                    next=Some(&**x);
                },
                QFLinearFormula::Conj(l,r)|QFLinearFormula::Disj(l,r)=>{
                    let f=ProjMapFrame::Left(matches!(node,QFLinearFormula::Conj(..)),l,r);
                    proof {lemma_proj_map_push(stack@,f,**l,*root,s);p=**l;}
                    stack.push(f);
                    next=Some(&**l);
                },
            }
        } else {
            if stack.len()==0 {return v;}
            let ghost prior=stack@;
            let f=stack.pop().unwrap();
            proof {assert(prior =~= stack@.push(f));lemma_proj_map_push(stack@,f,p,*root,s);}
            match f {
                ProjMapFrame::Neg(_x)=>{
                    proof {lemma_proj_map_neg(*_x,v,s);p=QFLinearFormula::Neg(Box::new(*_x));}
                    v=QFLinearFormula::Neg(Box::new(v));
                },
                ProjMapFrame::Left(a,l,r)=>{
                    let g=ProjMapFrame::Right(a,l,r,v);
                    proof {lemma_proj_map_push(stack@,g,*r,*root,s);p=*r;}
                    stack.push(g);
                    next=Some(r);
                    v=lra_qf_bool(false);
                },
                ProjMapFrame::Right(a,_l,_r,w)=>{
                    proof {lemma_proj_map_bin(*_l,*_r,w,v,a,s);p=proj_binary(*_l,*_r,a);}
                    v=if a {QFLinearFormula::Conj(Box::new(w),Box::new(v))}
                        else {QFLinearFormula::Disj(Box::new(w),Box::new(v))};
                },
            }
        }
    }
}

spec fn proj_pending(todo:Seq<&QFLinearFormula>,s:ProjPass,e:Seq<real>,z:real) -> bool
    decreases todo.len(),
{
    todo.len()==0 || (proj_region(*todo.last(),s,e,z) && proj_pending(todo.drop_last(),s,e,z))
}

spec fn proj_subtree(p:QFLinearFormula,root:QFLinearFormula) -> bool {
    lra_qf_wf(p) && forall|d:nat,c:nat| #[trigger] proj_need(p,d,c)<=proj_need(root,d,c)
}

spec fn proj_cut_ok(b:ConstAffineExpr,root:QFLinearFormula) -> bool {
    lra_poly_wf(lra_affine_poly_view(b)) && forall|d:nat,c:nat|
        #[trigger] lra_poly_need(lra_affine_poly_view(b),d,c)<=proj_need(root,d,c)
}

spec fn proj_tasks(todo:Seq<&QFLinearFormula>,root:QFLinearFormula) -> bool
    decreases todo.len(),
{
    todo.len()==0 || (proj_subtree(*todo.last(),root) && proj_tasks(todo.drop_last(),root))
}

spec fn proj_work(todo:Seq<&QFLinearFormula>) -> nat
    decreases todo.len(),
{
    if todo.len()==0 {0} else {lra_qf_subst_size(*todo.last())+proj_work(todo.drop_last())}
}

spec fn proj_covered(cuts:Seq<&ConstAffineExpr>,s:ProjPass,e:Seq<real>,z:real) -> bool {
    forall|i:int| 0<=i<cuts.len() ==> match proj_val(*(#[trigger] cuts[i]),e) {
        Some(x)=>proj_in_cell(s,e,z,x),None=>true,
    }
}

proof fn lemma_proj_todo(todo:Seq<&QFLinearFormula>,p:&QFLinearFormula,root:QFLinearFormula)
    ensures
        proj_tasks(todo.push(p),root)==(proj_tasks(todo,root) && proj_subtree(*p,root)),
        proj_work(todo.push(p))==proj_work(todo)+lra_qf_subst_size(*p),
        forall|s:ProjPass,e:Seq<real>,z:real| #[trigger] proj_pending(todo.push(p),s,e,z)==
            (proj_pending(todo,s,e,z) && proj_region(*p,s,e,z)),
{
    assert(todo.push(p).drop_last() =~= todo);
}

proof fn lemma_proj_add_cut(cuts:Seq<&ConstAffineExpr>,b:&ConstAffineExpr,s:ProjPass,e:Seq<real>,z:real)
    ensures proj_covered(cuts.push(b),s,e,z)==(proj_covered(cuts,s,e,z) &&
        match proj_val(*b,e) {Some(x)=>proj_in_cell(s,e,z,x),None=>true}),
{
    let next=cuts.push(b);
    if proj_covered(cuts,s,e,z) && (match proj_val(*b,e) {Some(x)=>proj_in_cell(s,e,z,x),None=>true}) {
        assert forall|i:int| 0<=i<next.len() implies (match proj_val(*(#[trigger] next[i]),e) {
            Some(x)=>proj_in_cell(s,e,z,x),None=>true,
        }) by {if i<cuts.len() {assert(next[i]==cuts[i]);} else {assert(next[i]==b);}}
    }
    if proj_covered(next,s,e,z) {
        assert(next[cuts.len() as int]==b);
        assert forall|i:int| 0<=i<cuts.len() implies (match proj_val(*(#[trigger] cuts[i]),e) {
            Some(x)=>proj_in_cell(s,e,z,x),None=>true,
        }) by {assert(next[i]==cuts[i]);}
    }
}

#[verifier::spinoff_prover]
fn proj_collect(root:&QFLinearFormula) -> (out:Vec<&ConstAffineExpr>)
    requires lra_qf_wf(*root),
    ensures
        forall|i:int| 0<=i<out@.len() ==> proj_cut_ok(*(#[trigger] out@[i]),*root),
        forall|s:ProjPass,e:Seq<real>,z:real| #[trigger] proj_covered(out@,s,e,z) ==> proj_region(*root,s,e,z),
{
    let mut todo=Vec::new();
    let mut cuts:Vec<&ConstAffineExpr> = Vec::new();
    proof {lemma_proj_todo(todo@,root,*root);}
    todo.push(root);
    while todo.len()>0
        invariant
            proj_tasks(todo@,*root),
            forall|i:int| 0<=i<cuts@.len() ==> proj_cut_ok(*(#[trigger] cuts@[i]),*root),
            forall|s:ProjPass,e:Seq<real>,z:real| #[trigger] proj_covered(cuts@,s,e,z) && proj_pending(todo@,s,e,z)
                ==> proj_region(*root,s,e,z),
        decreases proj_work(todo@),
    {
        let ghost prior=todo@;
        let ghost prev=cuts@;
        let p=todo.pop().unwrap();
        proof {assert(prior =~= todo@.push(p));lemma_proj_todo(todo@,p,*root);}
        match p {
            QFLinearFormula::Atom(a)=>{
                if matches!(a.lhs,ConstAffineExpr::Var(0)) {
                    assert forall|d:nat,c:nat| #[trigger] lra_poly_need(lra_affine_poly_view(a.rhs),d,c)<=proj_need(*root,d,c) by {
                        assert(proj_need(*p,d,c)<=proj_need(*root,d,c));
                    }
                    cuts.push(&a.rhs);
                }
            },
            QFLinearFormula::Neg(x)=>{
                assert forall|d:nat,c:nat| #[trigger] proj_need(**x,d,c)<=proj_need(*root,d,c) by {
                    assert(proj_need(*p,d,c)<=proj_need(*root,d,c));
                }
                proof {lemma_proj_todo(todo@,&**x,*root);}
                todo.push(&**x);
            },
            QFLinearFormula::Conj(x,y)|QFLinearFormula::Disj(x,y)=>{
                assert forall|d:nat,c:nat| #[trigger] proj_need(**x,d,c)<=proj_need(*root,d,c) by {
                    assert(proj_need(*p,d,c)<=proj_need(*root,d,c));
                }
                assert forall|d:nat,c:nat| #[trigger] proj_need(**y,d,c)<=proj_need(*root,d,c) by {
                    assert(proj_need(*p,d,c)<=proj_need(*root,d,c));
                }
                proof {lemma_proj_todo(todo@,&**y,*root);}
                todo.push(&**y);
                proof {lemma_proj_todo(todo@,&**x,*root);}
                todo.push(&**x);
            },
        }
        assert forall|s:ProjPass,e:Seq<real>,z:real| #[trigger] proj_covered(cuts@,s,e,z) && proj_pending(todo@,s,e,z)
            implies proj_region(*root,s,e,z) by {
            if let QFLinearFormula::Atom(a)=p {
                if proj_unit(*a) {lemma_proj_add_cut(prev,&a.rhs,s,e,z);}
            }
            assert(proj_covered(prev,s,e,z));
            assert(proj_pending(prior,s,e,z));
        }
    }
    cuts
}

// The virtual point at negative infinity and the right-hand limit of a
// cut are realized by actual reals. Only defined cuts constrain a cell.
proof fn lemma_proj_realize(cuts:Seq<&ConstAffineExpr>,s:ProjPass,e:Seq<real>) -> (z:real)
    requires match s {ProjPass::Below=>true,ProjPass::At(b,_)=>proj_val(*b,e).is_some(),_=>false},
    ensures proj_covered(cuts,s,e,z),
        match s {ProjPass::At(b,after)=>if after {proj_val(*b,e).unwrap()<z} else {proj_val(*b,e).unwrap()==z},_=>true},
    decreases cuts.len(),
{
    if cuts.len()==0 {
        match s {
            ProjPass::At(b,after)=>proj_val(*b,e).unwrap()+if after {1real} else {0real},
            _=>0real,
        }
    } else {
        let prev=cuts.drop_last();
        let b=cuts.last();
        let z=lemma_proj_realize(prev,s,e);
        assert(cuts =~= prev.push(b));
        if let Some(x)=proj_val(*b,e) {
            if !proj_in_cell(s,e,z,x) {
                let w=match s {
                    ProjPass::Below=>x-1real,
                    ProjPass::At(p,_)=>{
                        let y=proj_val(*p,e).unwrap();
                        let mid=(y+x)/2real;
                        assert(y<mid<x) by (nonlinear_arith) requires y<x,mid==(y+x)/2real;
                        mid
                    },
                    _=>0real,
                };
                assert(w<=z);
                assert forall|i:int| 0<=i<prev.len() implies (match proj_val(*(#[trigger] prev[i]),e) {
                    Some(r)=>proj_in_cell(s,e,w,r),None=>true,
                }) by {
                    if let Some(r)=proj_val(*prev[i],e) {assert(proj_in_cell(s,e,z,r));}
                }
                lemma_proj_add_cut(prev,b,s,e,w);
                return w;
            }
        }
        lemma_proj_add_cut(prev,b,s,e,z);
        z
    }
}

proof fn lemma_proj_floor(cuts:Seq<&ConstAffineExpr>,e:Seq<real>,z:real) -> (k:Option<int>)
    ensures match k {
        None=>proj_covered(cuts,ProjPass::Below,e,z),
        Some(i)=>0<=i<cuts.len() && proj_val(*cuts[i],e).is_some() && proj_val(*cuts[i],e).unwrap()<=z &&
            proj_covered(cuts,ProjPass::At(cuts[i],proj_val(*cuts[i],e).unwrap()<z),e,z),
    },
    decreases cuts.len(),
{
    if cuts.len()==0 {return None;}
    let prev=cuts.drop_last();
    let b=cuts.last();
    let k=lemma_proj_floor(prev,e,z);
    assert(cuts =~= prev.push(b));
    let s=match k {
        None=>ProjPass::Below,
        Some(i)=>ProjPass::At(prev[i],proj_val(*prev[i],e).unwrap()<z),
    };
    if let Some(x)=proj_val(*b,e) {
        if !proj_in_cell(s,e,z,x) {
            assert(x<=z);
            let u=ProjPass::At(b,x<z);
            assert forall|i:int| 0<=i<prev.len() implies (match proj_val(*(#[trigger] prev[i]),e) {
                Some(r)=>proj_in_cell(u,e,z,r),None=>true,
            }) by {
                if let Some(r)=proj_val(*prev[i],e) {assert(proj_in_cell(s,e,z,r));}
            }
            lemma_proj_add_cut(prev,b,u,e,z);
            assert(cuts[prev.len() as int]==b);
            return Some(prev.len() as int);
        }
    }
    lemma_proj_add_cut(prev,b,s,e,z);
    if let Some(i)=k {assert(cuts[i]==prev[i]);}
    k
}

spec fn proj_truth(p:QFLinearFormula,e:Seq<real>) -> bool {
    exists|z:real| #[trigger] proj_eval(p,e,z)
}

spec fn proj_samples(p:QFLinearFormula,b:Option<&ConstAffineExpr>,e:Seq<real>,z:real) -> bool {
    match b {
        None=>proj_region(p,ProjPass::Below,e,z),
        Some(t)=>match proj_val(*t,e) {
            None=>false,
            Some(y)=>y<=z && proj_region(p,ProjPass::At(t,y<z),e,z),
        },
    }
}

spec fn proj_choice_ok(p:QFLinearFormula,q:QFLinearFormula,b:Option<&ConstAffineExpr>) -> bool {
    &&& lra_qf_wf(q)
    &&& forall|d:nat,c:nat| #[trigger] lra_qf_need(q,d,c)<=proj_need(p,d,c)
    &&& forall|e:Seq<real>| #[trigger] lra_qf_eval(q,e) ==> proj_truth(p,e)
    &&& forall|e:Seq<real>,z:real| #[trigger] proj_samples(p,b,e,z) && proj_eval(p,e,z) ==> lra_qf_eval(q,e)
}

spec fn proj_complete(p:QFLinearFormula,cuts:Seq<&ConstAffineExpr>) -> bool {
    forall|s:ProjPass,e:Seq<real>,z:real| #[trigger] proj_covered(cuts,s,e,z) ==> proj_region(p,s,e,z)
}

proof fn lemma_proj_below(p:QFLinearFormula,q:QFLinearFormula,cuts:Seq<&ConstAffineExpr>)
    requires proj_complete(p,cuts),proj_map_ok(p,q,ProjPass::Below),
    ensures proj_choice_ok(p,q,None),
{
    assert forall|e:Seq<real>| #[trigger] lra_qf_eval(q,e) implies proj_truth(p,e) by {
        let z=lemma_proj_realize(cuts,ProjPass::Below,e);
        assert(proj_region(p,ProjPass::Below,e,z));
        assert(proj_eval(p,e,z));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_proj_pair(p:QFLinearFormula,cuts:Seq<&ConstAffineExpr>,t:&ConstAffineExpr,at:QFLinearFormula,after:QFLinearFormula)
    requires proj_complete(p,cuts),proj_cut_ok(*t,p),
        proj_map_ok(p,at,ProjPass::At(t,false)),proj_map_ok(p,after,ProjPass::At(t,true)),
    ensures proj_choice_ok(p,proj_binary(
        QFLinearFormula::Atom(ConstAffineAtom{lhs:*t,rhs:*t,op:CmpOp::Eq}),proj_binary(at,after,false),true),Some(t)),
{
    let test=QFLinearFormula::Atom(ConstAffineAtom{lhs:*t,rhs:*t,op:CmpOp::Eq});
    let q=proj_binary(test,proj_binary(at,after,false),true);
    reveal_with_fuel(lra_qf_wf,3);
    assert forall|d:nat,c:nat| #[trigger] lra_qf_need(q,d,c)<=proj_need(p,d,c) by {
        reveal_with_fuel(lra_qf_need,3);
        assert(lra_poly_need(lra_affine_poly_view(*t),d,c)<=proj_need(p,d,c));
        assert(lra_qf_need(at,d,c)<=proj_need(p,d,c));
        assert(lra_qf_need(after,d,c)<=proj_need(p,d,c));
    }
    assert forall|e:Seq<real>| #[trigger] lra_qf_eval(q,e) implies proj_truth(p,e) by {
        reveal_with_fuel(lra_qf_eval,3);
        assert(proj_val(*t,e).is_some());
        if lra_qf_eval(at,e) {
            let z=lemma_proj_realize(cuts,ProjPass::At(t,false),e);
            assert(proj_region(p,ProjPass::At(t,false),e,z));
            assert(proj_eval(p,e,z));
        } else {
            let z=lemma_proj_realize(cuts,ProjPass::At(t,true),e);
            assert(proj_region(p,ProjPass::At(t,true),e,z));
            assert(proj_eval(p,e,z));
        }
    }
    assert forall|e:Seq<real>,z:real| #[trigger] proj_samples(p,Some(t),e,z) && proj_eval(p,e,z)
        implies lra_qf_eval(q,e) by {
        reveal_with_fuel(lra_qf_eval,3);
        if proj_val(*t,e).unwrap()<z {
            assert(proj_region(p,ProjPass::At(t,true),e,z));
        } else {
            assert(proj_region(p,ProjPass::At(t,false),e,z));
        }
    }
}

fn proj_pair(p:&QFLinearFormula,t:&ConstAffineExpr,Ghost(cuts):Ghost<Seq<&ConstAffineExpr>>) -> (out:QFLinearFormula)
    requires lra_qf_wf(*p),proj_complete(*p,cuts),proj_cut_ok(*t,*p),
    ensures proj_choice_ok(*p,out,Some(t)),
{
    let at=proj_map(p,ProjPass::At(t,false));
    let after=proj_map(p,ProjPass::At(t,true));
    proof {lemma_proj_pair(*p,cuts,t,at,after);}
    let test=QFLinearFormula::Atom(ConstAffineAtom{
        lhs:clone_lra_affine_expr(t),rhs:clone_lra_affine_expr(t),op:CmpOp::Eq,
    });
    let either=QFLinearFormula::Disj(Box::new(at),Box::new(after));
    QFLinearFormula::Conj(Box::new(test),Box::new(either))
}

spec fn proj_ready(p:QFLinearFormula,cuts:Seq<&ConstAffineExpr>,qs:Seq<QFLinearFormula>,k:int) -> bool {
    &&& qs.len()==k+1
    &&& proj_choice_ok(p,qs[0],None)
    &&& forall|i:int| 0<=i<k ==> proj_choice_ok(p,qs[i+1],Some(#[trigger] cuts[i]))
}

#[verifier::spinoff_prover]
proof fn lemma_proj_done(f:QFLinearFormula,p:QFLinearFormula,cuts:Seq<&ConstAffineExpr>,qs:Seq<QFLinearFormula>,out:QFLinearFormula)
    requires proj_normalized(f,p),proj_complete(p,cuts),proj_ready(p,cuts,qs,cuts.len() as int),lra_pack_correct(qs,false,out),
    ensures lra_projection_refines(f,out),
{
    assert forall|i:int| 0<=i<qs.len() implies #[trigger] lra_qf_wf(qs[i]) by {
        if i>0 {assert(proj_choice_ok(p,qs[i],Some(cuts[i-1])));}
    }
    assert(lra_qf_pack_wf(qs));
    assert forall|d:nat,c:nat| #[trigger] lra_qf_need(out,d,c)<=lra_qf_need(f,d+1,c) by {
        let lim=proj_need(p,d,c);
        assert forall|i:int| 0<=i<qs.len() implies #[trigger] lra_qf_need(qs[i],d,c)<=lim by {
            if i>0 {assert(proj_choice_ok(p,qs[i],Some(cuts[i-1])));}
        }
        assert(lra_qf_fold_bound(qs,d,c,lim));
    }
    assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==
        (exists|z:real| #![trigger seq![z]] lra_qf_eval(f,seq![z]+e)) by {
        if lra_qf_eval(out,e) {
            let i=choose|i:int| 0<=i<qs.len() && #[trigger] lra_qf_eval(qs[i],e);
            if i>0 {assert(proj_choice_ok(p,qs[i],Some(cuts[i-1])));}
            assert(proj_truth(p,e));
            let z=choose|z:real| #[trigger] proj_eval(p,e,z);
            assert(lra_qf_eval(f,seq![z]+e));
        }
        if exists|z:real| #![trigger seq![z]] lra_qf_eval(f,seq![z]+e) {
            let z=choose|z:real| #![trigger seq![z]] lra_qf_eval(f,seq![z]+e);
            assert(proj_eval(p,e,z));
            match lemma_proj_floor(cuts,e,z) {
                None=>{
                    assert(proj_samples(p,None,e,z));
                    assert(lra_qf_eval(qs[0],e));
                },
                Some(i)=>{
                    assert(proj_samples(p,Some(cuts[i]),e,z));
                    assert(proj_choice_ok(p,qs[i+1],Some(cuts[i])));
                    assert(lra_qf_eval(qs[i+1],e));
                },
            }
            assert(lra_qf_fold_truth(qs,false,e));
        }
    }
}

fn proj_eliminate(f:QFLinearFormula) -> (out:QFLinearFormula)
    requires lra_qf_wf(f),
    ensures lra_projection_refines(f,out),
{
    let p=proj_map(&f,ProjPass::Normalize);
    let cuts=proj_collect(&p);
    let below=proj_map(&p,ProjPass::Below);
    proof {lemma_proj_below(p,below,cuts@);}
    let mut qs=Vec::new();
    qs.push(below);
    let mut k=0;
    while k<cuts.len()
        invariant k<=cuts.len(),proj_normalized(f,p),proj_complete(p,cuts@),
            forall|i:int| 0<=i<cuts@.len() ==> proj_cut_ok(*(#[trigger] cuts@[i]),p),
            proj_ready(p,cuts@,qs@,k as int),
        decreases cuts.len()-k,
    {
        let v=proj_pair(&p,cuts[k],Ghost(cuts@));
        let ghost prior=qs@;
        qs.push(v);
        assert forall|i:int| 0<=i<=k implies proj_choice_ok(p,#[trigger] qs@[i+1],Some(cuts@[i])) by {
            if i<k {assert(qs@[i+1]==prior[i+1]);}
        }
        k+=1;
    }
    let ghost choices=qs@;
    let out=lra_qf_pack_simplified(qs,false);
    proof {lemma_proj_done(f,p,cuts@,choices,out);}
    out
}

spec fn lra_projection_refines(before:QFLinearFormula,out:QFLinearFormula) -> bool {
    &&& lra_qf_wf(out)
    &&& (forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==
        (exists|z:real| #![trigger seq![z]] lra_qf_eval(before,seq![z]+e)))
    &&& (forall|d:nat,cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_qf_need(before,d+1,cap))
}

spec fn lra_verified_project<E:Fn(QFLinearFormula)->QFLinearFormula>(eliminate:E) -> bool {
    &&& forall|f:QFLinearFormula| lra_qf_wf(f) ==> #[trigger] call_requires(eliminate,(f,))
    &&& forall|f:QFLinearFormula,out:QFLinearFormula|
        lra_qf_wf(f) && #[trigger] call_ensures(eliminate,(f,),out) ==> lra_projection_refines(f,out)
}

#[verifier::spinoff_prover]
proof fn lemma_lra_inst_adom_choices(
    t:IndexedTrace, vals:Seq<ExactRat>, f:QFLinearFormula, e:Seq<real>,
)
    requires
        t.wf_spec(),
        forall|k:int| 0<=k<vals.len() ==> (#[trigger] vals[k]).wf() && crate::trace::trace_active_domain_contains(t,vals[k].view_rat()),
        forall|r:(int,int)| crate::num::rat_wf(r) && #[trigger] crate::trace::trace_active_domain_contains(t,r)
            ==> exists|k:int| 0<=k<vals.len() && crate::num::rat_eq((#[trigger] vals[k]).view_rat(),r),
    ensures lra_adom_subst_semantic(f,vals,e) == (exists|z:real| #![trigger seq![z]]
        lra_eval_active_domain(t,z,0,t.ts_spec().len() as int) && lra_qf_eval(f,seq![z]+e)),
{
    if lra_adom_subst_semantic(f,vals,e) {
        let k=choose|k:int| 0<=k<vals.len() && #[trigger] lra_qf_eval(f,seq![lra_rat_value(vals[k].view_rat())]+e);
        let r=vals[k].view_rat();
        assert(crate::trace::trace_active_domain_contains(t,r));
        let p=choose|p:int| 0<=p<t.snapshots_spec().len() && #[trigger] crate::trace::snapshot_contains_rat(t.snapshots_spec()[p],r);
        assert(crate::trace::snapshot_contains_real(t.snapshots_spec()[p],lra_rat_value(r)));
        assert(lra_eval_active_domain(t,lra_rat_value(r),0,t.ts_spec().len() as int));
    }
    if exists|z:real| #![trigger seq![z]]
        lra_eval_active_domain(t,z,0,t.ts_spec().len() as int) && lra_qf_eval(f,seq![z]+e) {
        let z=choose|z:real| #![trigger seq![z]]
            lra_eval_active_domain(t,z,0,t.ts_spec().len() as int) && lra_qf_eval(f,seq![z]+e);
        let p=choose|p:int| 0<=p<t.ts_spec().len() && #[trigger] crate::trace::snapshot_contains_real(t.snapshots_spec()[p],z);
        let r=choose|r:(int,int)| #[trigger] crate::trace::snapshot_contains_rat(t.snapshots_spec()[p],r)
            && lra_rat_value(r)==z;
        assert(crate::trace::trace_active_domain_contains(t,r));
        let k=choose|k:int| 0<=k<vals.len() && crate::num::rat_eq((#[trigger] vals[k]).view_rat(),r);
        crate::locality::lemma_real_fraction_order(vals[k].view_rat(),r);
        assert(lra_qf_eval(f,seq![lra_rat_value(vals[k].view_rat())]+e));
    }
}

#[verifier::spinoff_prover]
fn lra_inst_adom(child:QFLinearFormula,t:&IndexedTrace) -> (out:QFLinearFormula)
    requires lra_qf_wf(child), t.wf_spec(),
    ensures
        lra_qf_wf(out),
        forall|d:nat,cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_qf_need(child,d+1,cap),
        forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==
            (exists|z:real| #![trigger seq![z]]
                lra_eval_active_domain(*t,z,0,t.ts_spec().len() as int) && lra_qf_eval(child,seq![z]+e)),
{
    let vals=t.active_domain_values();
    let out=instantiate_lra_adom_choices(&child,vals.as_slice());
    proof {
        assert forall|k:int| 0<=k<vals@.len() implies (#[trigger] vals@[k]).wf()
            && crate::trace::trace_active_domain_contains(*t,vals@[k].view_rat()) by {}
        assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==
            (exists|z:real| #![trigger seq![z]]
                lra_eval_active_domain(*t,z,0,t.ts_spec().len() as int) && lra_qf_eval(child,seq![z]+e)) by {
            lemma_lra_inst_adom_choices(*t,vals@,child,e);
        }
    }
    out
}

#[verifier::spinoff_prover]
proof fn lemma_lra_inst_pack(r:LraInstExpansion,task:LraInstTask,t:IndexedTrace,values:Seq<QFLinearFormula>)
    requires lra_inst_recipe_valid(r,task,t), lra_inst_values_refine(r,values,t), values.len()==lra_inst_recipe_count(r),
        !(r is Unary || r is False || r is Leaf),
    ensures lra_qf_pack_wf(values),
        forall|d:nat,cap:nat| lra_qf_fold_bound(values,d,cap,#[trigger] lra_inst_task_width(task,d,cap)),
        forall|e:Seq<real>| #[trigger] lra_qf_fold_truth(values,lra_inst_recipe_and(r),e)==lra_inst_task_sem(task,t,e),
{
    assert forall|k:int| 0<=k<values.len() implies #[trigger] lra_qf_wf(values[k]) by {
        lemma_lra_inst_value_at(r,values,t,k);
    }
    assert forall|d:nat,cap:nat| lra_qf_fold_bound(values,d,cap,#[trigger] lra_inst_task_width(task,d,cap)) by {
        assert forall|k:int| 0<=k<values.len() implies
            #[trigger] lra_qf_need(values[k],d,cap)<=lra_inst_task_width(task,d,cap) by {
            assert(lra_inst_recipe_width(r,task,k as nat,d,cap));
            lemma_lra_inst_value_at(r,values,t,k);
        }
    }
    assert forall|e:Seq<real>| #[trigger] lra_qf_fold_truth(values,lra_inst_recipe_and(r),e)==lra_inst_task_sem(task,t,e) by {
        assert(lra_inst_recipe_sem(r,t,e)==lra_inst_task_sem(task,t,e));
        assert forall|k:int| 0<=k<values.len() implies
            #[trigger] lra_qf_eval(values[k],e)==#[trigger] lra_inst_task_sem(lra_inst_recipe_child(r,k as nat),t,e) by {
            lemma_lra_inst_value_at(r,values,t,k);
        }
        let and=lra_inst_recipe_and(r);
        if and {
            if lra_qf_fold_truth(values,true,e) {
                assert forall|k:nat| k<lra_inst_recipe_count(r) implies #[trigger] lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e) by {
                    assert(0<=(k as int)<values.len());
                    lemma_lra_inst_value_at(r,values,t,k as int);
                    assert(lra_qf_eval(values[k as int],e));
                    assert(lra_qf_eval(values[k as int],e)==lra_inst_task_sem(lra_inst_recipe_child(r,k),t,e));
                }
            }
            if lra_inst_recipe_sem(r,t,e) {
                assert forall|k:int| 0<=k<values.len() implies #[trigger] lra_qf_eval(values[k],e) by {
                    assert(lra_inst_task_sem(lra_inst_recipe_child(r,k as nat),t,e));
                }
            }
        } else {
            if lra_qf_fold_truth(values,false,e) {
                let j=choose|j:int| 0<=j<values.len() && #[trigger] lra_qf_eval(values[j],e);
                assert(lra_inst_task_sem(lra_inst_recipe_child(r,j as nat),t,e));
            }
            if lra_inst_recipe_sem(r,t,e) {
                let j=choose|j:nat| j<lra_inst_recipe_count(r) && #[trigger] lra_inst_task_sem(lra_inst_recipe_child(r,j),t,e);
                assert(0<=(j as int)<values.len());
                lemma_lra_inst_value_at(r,values,t,j as int);
                assert(lra_qf_eval(values[j as int],e)==lra_inst_task_sem(lra_inst_recipe_child(r,j),t,e));
                assert(lra_qf_eval(values[j as int],e));
            }
        }
    }
}

#[verifier::spinoff_prover]
fn lra_inst_assemble<E:Fn(QFLinearFormula)->QFLinearFormula>(
    r:LraInstExpansion, Ghost(task):Ghost<LraInstTask>, t:&IndexedTrace, mut values:Vec<QFLinearFormula>, eliminate:&E,
) -> (out:QFLinearFormula)
    requires
        t.wf_spec(), t.base_idx_spec()+t.ts_spec().len()<=usize::MAX,
        lra_inst_task_wf(task,*t), lra_inst_recipe_valid(r,task,*t), lra_inst_values_refine(r,values@,*t),
        values@.len()==lra_inst_recipe_count(r), lra_verified_project(*eliminate),
    ensures lra_inst_result(task,out,*t),
{
    let ghost inputs=values@;
    assert(lra_inst_values_refine(r,inputs,*t));
    match r {
        LraInstExpansion::Leaf(p,i)=>{
            let out=instantiate_lra_leaf(p,t,i);
            assert(lra_inst_result(task,out,*t));
            out
        },
        LraInstExpansion::False=>{
            let out=lra_qf_bool(false);
            proof {
                assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_inst_task_sem(task,*t,e) by {
                    assert(lra_inst_recipe_sem(r,*t,e)==lra_inst_task_sem(task,*t,e));
                }
            }
            assert(lra_inst_result(task,out,*t));
            out
        },
        LraInstExpansion::Unary(op,_sub)=>{
            let ghost old=values@;
            let kid=values.pop().unwrap();
            assert(old.len()==1);
            assert(old[0]==kid);
            assert(lra_inst_recipe_child(r,0)==_sub);
            proof { lemma_lra_inst_value_at(r,old,*t,0); }
            assert(lra_inst_result(_sub,kid,*t));
            let out=match op {
                LraInstUnary::Copy=>kid,
                LraInstUnary::Not=>QFLinearFormula::Neg(Box::new(kid)),
                LraInstUnary::Adom=>lra_inst_adom(kid,t),
                LraInstUnary::Project=>{
                    let out=eliminate(kid);
                    assert(lra_projection_refines(kid,out));
                    out
                },
            };
            proof {
                assert forall|d:nat,cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_inst_task_width(task,d,cap) by {
                    assert(lra_inst_recipe_width(r,task,0,d,cap));
                    match op {
                        LraInstUnary::Adom | LraInstUnary::Project => {
                            assert(lra_qf_need(kid,d+1,cap)<=lra_inst_task_width(_sub,d+1,cap));
                        },
                        _=>{ assert(lra_qf_need(kid,d,cap)<=lra_inst_task_width(_sub,d,cap)); },
                    }
                }
                assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_inst_task_sem(task,*t,e) by {
                    assert(lra_inst_recipe_sem(r,*t,e)==lra_inst_task_sem(task,*t,e));
                    match op {
                        LraInstUnary::Adom | LraInstUnary::Project => {
                            assert forall|z:real| #![trigger seq![z]] lra_qf_eval(kid,seq![z]+e)
                                == lra_inst_task_sem(_sub,*t,seq![z]+e) by {
                                assert(lra_qf_eval(kid,seq![z]+e)==lra_inst_task_sem(_sub,*t,seq![z]+e));
                            }
                        },
                        _=>{ assert(lra_qf_eval(kid,e)==lra_inst_task_sem(_sub,*t,e)); },
                    }
                }
            }
            assert(lra_inst_result(task,out,*t));
            out
        },
        _=>{
            let and=matches!(r,LraInstExpansion::Between{..} | LraInstExpansion::Binary(true,_,_));
            assert(and==lra_inst_recipe_and(r));
            let ghost formulas=values@;
            proof { lemma_lra_inst_pack(r,task,*t,formulas); }
            let out=lra_qf_pack_simplified(values,and);
            proof {
                assert(lra_qf_wf(out));
                assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_inst_task_sem(task,*t,e) by {
                    assert(lra_qf_fold_truth(formulas,and,e)==lra_inst_task_sem(task,*t,e));
                    assert(lra_qf_eval(out,e)==lra_qf_fold_truth(formulas,and,e));
                }
                assert forall|d:nat,cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_inst_task_width(task,d,cap) by {
                    assert(lra_qf_fold_bound(formulas,d,cap,lra_inst_task_width(task,d,cap)));
                }
            }
            assert(lra_inst_result(task,out,*t));
            out
        },
    }
}


struct LraInstFrame<'a> {
    #[allow(dead_code)] // Only read by frame invariants.
    task: Ghost<LraInstTask<'a>>,
    recipe: LraInstExpansion<'a>,
    children: Vec<QFLinearFormula>,
    next: usize,
    count: usize,
}

spec fn lra_inst_frame_ok(f:LraInstFrame,t:IndexedTrace) -> bool {
    lra_inst_task_wf(f.task@,t)
        && lra_inst_recipe_valid(f.recipe,f.task@,t)
        && lra_inst_values_refine(f.recipe,f.children@,t)
        && f.count==lra_inst_recipe_count(f.recipe)
        && f.children@.len()<=f.next<=f.count
        && f.next<=f.children@.len()+1
}

spec fn lra_inst_stack_link_at(stack:Seq<LraInstFrame>,j:int) -> bool {
    let f=stack[j];
    let child=stack[j+1];
    f.next==f.children@.len()+1 && child.task@==lra_inst_recipe_child(f.recipe,f.children@.len())
}

proof fn lemma_lra_inst_stack_link_at(stack:Seq<LraInstFrame>,root:LraInstTask,completed:Option<QFLinearFormula>,t:IndexedTrace,j:int)
    requires lra_inst_stack_ok(stack,root,completed,t), 0<=j<stack.len()-1,
    ensures lra_inst_stack_link_at(stack,j),
{
}

spec fn lra_inst_stack_ok(stack:Seq<LraInstFrame>,root:LraInstTask,completed:Option<QFLinearFormula>,t:IndexedTrace) -> bool {
    &&& stack.len()>0
    &&& stack[0].task@==root
    &&& (forall|i:int| 0<=i<stack.len() ==> #[trigger] lra_inst_frame_ok(stack[i],t))
    &&& (forall|i:int| 0<=i<stack.len()-1 ==> #[trigger] lra_inst_stack_link_at(stack,i))
    &&& (match completed {
        Some(out)=>stack.last().next==stack.last().children@.len()+1
            && lra_inst_result(lra_inst_recipe_child(stack.last().recipe,stack.last().children@.len()),out,t),
        None=>stack.last().next==stack.last().children@.len(),
    })
}

spec fn lra_inst_weight(rank:nat,n:nat) -> nat
    decreases rank,
{
    if rank==0 {1} else {1+(n+1)*(1+lra_inst_weight((rank-1) as nat,n))}
}

proof fn lemma_lra_inst_weight_monotone(a:nat,b:nat,n:nat)
    requires a<=b,
    ensures lra_inst_weight(a,n)<=lra_inst_weight(b,n),
    decreases b,
{
    if a<b {
        lemma_lra_inst_weight_monotone(a,(b-1) as nat,n);
        let x=lra_inst_weight((b-1) as nat,n);
        assert(x<1+(n+1)*(1+x)) by (nonlinear_arith);
    }
}

spec fn lra_inst_frame_cost(f:LraInstFrame,n:nat) -> nat {
    1+((f.count-f.next) as nat)*(1+lra_inst_weight((lra_inst_task_rank(f.task@)-1) as nat,n))
}

spec fn lra_inst_stack_cost(stack:Seq<LraInstFrame>,n:nat) -> nat
    decreases stack.len(),
{
    if stack.len()==0 {0}
    else {lra_inst_stack_cost(stack.drop_last(),n)+lra_inst_frame_cost(stack.last(),n)}
}

proof fn lemma_lra_inst_stack_push(stack:Seq<LraInstFrame>,f:LraInstFrame,n:nat)
    ensures lra_inst_stack_cost(stack.push(f),n)==lra_inst_stack_cost(stack,n)+lra_inst_frame_cost(f,n),
{
    assert(stack.push(f).drop_last() =~= stack);
}

fn lra_inst_frame<'a>(task:LraInstTask<'a>,t:&IndexedTrace) -> (frame:LraInstFrame<'a>)
    requires t.wf_spec(),lra_inst_task_wf(task,*t),
    ensures lra_inst_frame_ok(frame,*t),frame.task@==task,frame.next==0,frame.children@.len()==0,
        lra_inst_frame_cost(frame,t.ts_spec().len())<=lra_inst_weight(lra_inst_task_rank(task),t.ts_spec().len()),
{
    let recipe=lra_inst_expand(task,t);
    let count=lra_inst_count(recipe);
    let f=LraInstFrame{task:Ghost(task),recipe,count,children:Vec::new(),next:0};
    proof {
        let rank=lra_inst_task_rank(task);
        assert(rank>0);
        let n=t.ts_spec().len();
        let lower=lra_inst_weight((rank-1) as nat,n);
        assert(lra_inst_frame_cost(f,n)<=lra_inst_weight(rank,n)) by (nonlinear_arith)
            requires rank>0, count<=n+1,
            lra_inst_frame_cost(f,n)==1+count*(1+lower), lra_inst_weight(rank,n)==1+(n+1)*(1+lower);
    }
    f
}

#[verifier::spinoff_prover]
fn instantiate_lra_checked<E:Fn(QFLinearFormula)->QFLinearFormula>(
    f:&QueryPlan,t:&IndexedTrace,i:usize,eliminate:&E,
) -> (out:QFLinearFormula)
    requires t.wf_spec(),i<t.ts_spec().len(),
        lra_eval_tree_wf(lra_affine_eval_tree(*f)),lra_verified_project(*eliminate),
    ensures lra_instantiated(*f,out,*t,i as int),
{
    let task=LraInstTask::At(f,i);
    let first=lra_inst_frame(task,t);
    let mut stack=Vec::new();
    let mut completed:Option<QFLinearFormula> = None;
    stack.push(first);
    let ghost n=t.ts_spec().len();
    loop
        invariant
            n==t.ts_spec().len(), t.wf_spec(), lra_verified_project(*eliminate), task==LraInstTask::At(f,i),
            lra_inst_stack_ok(stack@,task,completed,*t),
        decreases lra_inst_stack_cost(stack@,n),
    {
        let ghost prior=stack@;
        let ghost prev_completed=completed;
        let mut frame=stack.pop().unwrap();
        let ghost rest=stack@;
        let ghost before=frame;
        proof {
            assert(prior =~= rest.push(before));
            lemma_lra_inst_stack_push(rest,before,n);
            assert(lra_inst_frame_ok(before,*t));
        }
        if let Some(q)=completed {
            frame.children.push(q);
            completed=None;
        }
        proof {
            assert(frame.recipe==before.recipe && frame.task@==before.task@ && frame.count==before.count && frame.next==before.next);
            assert forall|k:int| 0<=k<frame.children@.len() implies
                #[trigger] lra_inst_value_at(frame.recipe,frame.children@,*t,k) by {
                if k<before.children@.len() {
                    lemma_lra_inst_value_at(before.recipe,before.children@,*t,k);
                    assert(frame.children@[k]==before.children@[k]);
                } else {
                    assert(prev_completed.is_some());
                    assert(k==before.children@.len());
                    assert(frame.children@[k]==prev_completed.unwrap());
                    assert(lra_inst_result(lra_inst_recipe_child(before.recipe,before.children@.len()),prev_completed.unwrap(),*t));
                }
            }
            assert(lra_inst_frame_ok(frame,*t));
            assert(frame.next==frame.children@.len());
            assert(lra_inst_frame_cost(frame,n)==lra_inst_frame_cost(before,n));
        }
        if frame.next<frame.count {
            let at=frame.next;
            let kid=lra_inst_child(frame.recipe,at);
            proof {
                assert(lra_inst_task_wf(kid,*t));
                assert(lra_inst_task_rank(kid)<lra_inst_task_rank(frame.task@));
            }
            let child=lra_inst_frame(kid,t);
            let ghost parent=frame;
            frame.next+=1;
            proof {
                assert(lra_inst_frame_ok(frame,*t));
                lemma_lra_inst_weight_monotone(lra_inst_task_rank(kid),(lra_inst_task_rank(frame.task@)-1) as nat,n);
                let w=lra_inst_weight((lra_inst_task_rank(frame.task@)-1) as nat,n);
                assert(lra_inst_frame_cost(frame,n)+lra_inst_frame_cost(child,n)<lra_inst_frame_cost(parent,n)) by (nonlinear_arith)
                    requires lra_inst_frame_cost(child,n)<=w, parent.next<parent.count,
                        lra_inst_frame_cost(frame,n)==1+((parent.count-parent.next-1) as nat)*(1+w),
                        lra_inst_frame_cost(parent,n)==1+((parent.count-parent.next) as nat)*(1+w);
                lemma_lra_inst_stack_push(rest,frame,n);
                lemma_lra_inst_stack_push(rest.push(frame),child,n);
            }
            let ghost waiting=frame;
            stack.push(frame);
            stack.push(child);
            proof {
                assert forall|j:int| 0<=j<stack@.len() implies #[trigger] lra_inst_frame_ok(stack@[j],*t) by {
                    if j<rest.len(){ assert(stack@[j]==prior[j]); }
                    else if j==rest.len(){assert(stack@[j]==waiting);}
                }
                assert forall|j:int| 0<=j<stack@.len()-1 implies #[trigger] lra_inst_stack_link_at(stack@,j) by {
                    if j+1<rest.len(){
                        lemma_lra_inst_stack_link_at(prior,task,prev_completed,*t,j);
                        assert(stack@[j+1]==prior[j+1]); assert(stack@[j]==prior[j]);
                    }
                    else if j+1==rest.len(){
                        lemma_lra_inst_stack_link_at(prior,task,prev_completed,*t,j);
                        assert(waiting.task@==before.task@); assert(stack@[j]==prior[j]); assert(stack@[j+1]==waiting);
                    }
                    else { assert(stack@[j]==waiting); assert(stack@[j+1]==child); }
                }
                assert(stack@[0].task@==task);
                assert(lra_inst_stack_ok(stack@,task,completed,*t));
            }
        } else {
            let out=lra_inst_assemble(frame.recipe,Ghost(before.task@),t,frame.children,eliminate);
            if stack.len()==0 {
                assert(before.task@==task);
                assert(lra_inst_result(task,out,*t));
                proof {
                    assert(lra_qf_wf(out));
                    assert forall|e:Seq<real>| #[trigger] lra_qf_eval(out,e)==lra_instantiate_eval(*f,*t,i as int,e) by {
                        assert(lra_qf_eval(out,e)==lra_inst_task_sem(task,*t,e));
                    }
                    assert forall|d:nat,cap:nat| #[trigger] lra_qf_need(out,d,cap)<=lra_instantiate_need(*f,d,cap) by {
                        assert(lra_qf_need(out,d,cap)<=lra_inst_task_width(task,d,cap));
                    }
                    assert(lra_instantiated(*f,out,*t,i as int));
                }
                return out;
            }
            proof {
                lemma_lra_inst_stack_link_at(prior,task,prev_completed,*t,(prior.len()-2) as int);
                assert(rest.last()==prior[(prior.len()-2) as int]);
                assert(before==prior.last());
                assert(lra_inst_result(lra_inst_recipe_child(rest.last().recipe,rest.last().children@.len()),out,*t));
                assert forall|j:int| 0<=j<rest.len() implies #[trigger] lra_inst_frame_ok(rest[j],*t) by {
                    assert(rest[j]==prior[j]);
                }
                assert forall|j:int| 0<=j<rest.len()-1 implies #[trigger] lra_inst_stack_link_at(rest,j) by {
                    lemma_lra_inst_stack_link_at(prior,task,prev_completed,*t,j);
                    assert(rest[j]==prior[j]); assert(rest[j+1]==prior[j+1]);
                }
            }
            completed=Some(out);
            assert(lra_inst_stack_ok(stack@,task,completed,*t));
        }
    }
}


pub open spec fn lra_real_poly_eval(p: LraPoly, env: Seq<real>) -> Option<real>
    decreases p,
{
    match p {
        LraPoly::Var(v) => if 0 <= v < env.len() { Some(env[v]) } else { None },
        LraPoly::Const(r) => Some(r),
        LraPoly::Add(l, r) => match (lra_real_poly_eval(*l, env), lra_real_poly_eval(*r, env)) {
            (Some(a), Some(b)) => Some(a + b),
            _ => None,
        },
        LraPoly::Sub(l, r) => match (lra_real_poly_eval(*l, env), lra_real_poly_eval(*r, env)) {
            (Some(a), Some(b)) => Some(a - b),
            _ => None,
        },
        LraPoly::Mul(l, r) => match (lra_real_poly_eval(*l, env), lra_real_poly_eval(*r, env)) {
            (Some(a), Some(b)) => Some(a * b),
            _ => None,
        },
        LraPoly::MalformedConst => None,
    }
}

pub open spec fn lra_real_cmp(op: CmpOp, l: real, r: real) -> bool {
    match op {
        CmpOp::Eq => l == r,
        CmpOp::Ne => l != r,
        CmpOp::Lt => l < r,
        CmpOp::Le => l <= r,
        CmpOp::Gt => r < l,
        CmpOp::Ge => r <= l,
    }
}

pub open spec fn lra_real_interval(i: Interval, d: real) -> bool {
    let l = lra_rat_value(i.left.view_rat());
    (if i.left_open { l < d } else { l <= d })
        && match i.right {
            RightBound::Infinite => true,
            RightBound::Finite(q) => {
                let r = lra_rat_value(q.view_rat());
                if i.right_open { d < r } else { d <= r }
            },
        }
}

pub open spec fn lra_real_matrix(m: ParametricMatrix, env: Seq<real>, z: real) -> bool
    decreases m,
{
    match m {
        ParametricMatrix::Atom(a) => {
            let slope = match a.slope {
                Some(p) => lra_real_poly_eval(lra_poly_view(p), env),
                None => Some(0 as real),
            };
            match (slope, lra_real_poly_eval(lra_poly_view(a.bound), env)) {
                (Some(s), Some(b)) => lra_real_cmp(a.op, s * z, b),
                _ => false,
            }
        },
        ParametricMatrix::Neg(p) => !lra_real_matrix(*p, env, z),
        ParametricMatrix::Conj(p, q) => lra_real_matrix(*p, env, z) && lra_real_matrix(*q, env, z),
        ParametricMatrix::Disj(p, q) => lra_real_matrix(*p, env, z) || lra_real_matrix(*q, env, z),
    }
}

/// Evaluation nodes shared by source formulas and the compiled query grammar.
/// Compiled relation arguments can be affine expressions rather than bare variables.
#[cfg(verus_keep_ghost)]
pub ghost enum LraEvalTree {
    Atom(CmpOp, LraPoly, LraPoly),
    Rel(Seq<char>, Seq<LraPoly>),
    Tp(int),
    Matrix(ParametricMatrix),
    Unary(LraUnary, Box<LraEvalTree>),
    Binary(LraBinary, Box<LraEvalTree>, Box<LraEvalTree>),
}

pub open spec fn lra_formula_eval_tree(f: LraFormula) -> LraEvalTree
    decreases f,
{
    match f {
        LraFormula::Atom(op, l, r) => LraEvalTree::Atom(op, l, r),
        LraFormula::Rel(rel, args) => LraEvalTree::Rel(rel, Seq::new(args.len(), |k: int| LraPoly::Var(args[k]))),
        LraFormula::Tp(v) => LraEvalTree::Tp(v),
        LraFormula::Unary(op, p) => LraEvalTree::Unary(op, Box::new(lra_formula_eval_tree(*p))),
        LraFormula::Binary(op, p, q) => LraEvalTree::Binary(op, Box::new(lra_formula_eval_tree(*p)), Box::new(lra_formula_eval_tree(*q))),
    }
}

pub open spec fn lra_eval_active_domain(t: IndexedTrace, a: real, lo: int, hi: int) -> bool {
    exists|j: int| lo <= j < hi && #[trigger] snapshot_contains_real(t.snapshots_spec()[j], a)
}

pub open spec fn lra_eval_in_range(k: int, lo: int, hi: int) -> bool {
    0 <= k < hi && lo <= k
}

pub open spec fn lra_eval_tree(
    f: LraEvalTree, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
) -> bool
    decreases f,
{
    let ts = t.ts_spec();
    let snapshots = t.snapshots_spec();
    let time = |j: int| lra_rat_value(ts[j].view_rat());
    match f {
        LraEvalTree::Atom(op, l, r) => match (lra_real_poly_eval(l, env), lra_real_poly_eval(r, env)) {
            (Some(x), Some(y)) => lra_real_cmp(op, x, y),
            _ => false,
        },
        LraEvalTree::Rel(rel, args) => (forall|k: int| 0 <= k < args.len() ==> #[trigger] lra_real_poly_eval(args[k], env).is_some())
                && snapshot_holds_spec(snapshots[i], rel, Seq::new(args.len(), |k: int|
                    lra_real_poly_eval(args[k], env).unwrap())),
        LraEvalTree::Tp(v) => 0 <= v < env.len() && ((t.base_idx_spec() as int + i) as real) == env[v],
        LraEvalTree::Unary(LraUnary::Neg, p) => !(lra_eval_tree(*p, t, i, env, lo, hi)),
        LraEvalTree::Binary(LraBinary::Conj, p, q) => (lra_eval_tree(*p, t, i, env, lo, hi) && lra_eval_tree(*q, t, i, env, lo, hi)),
        LraEvalTree::Binary(LraBinary::Disj, p, q) => (lra_eval_tree(*p, t, i, env, lo, hi) || lra_eval_tree(*q, t, i, env, lo, hi)),
        LraEvalTree::Unary(LraUnary::Prev(iv), p) => (lo < i && (lra_real_interval(iv, time(i) - time(i - 1)) && lra_eval_tree(*p, t, i - 1, env, lo, hi))),
        LraEvalTree::Unary(LraUnary::Once(iv), p) => (exists|j: int| #![trigger ts[j]] lo <= j < hi && ((j <= i) && (lra_real_interval(iv, time(i) - time(j)) && lra_eval_tree(*p, t, j, env, lo, hi)))),
        LraEvalTree::Binary(LraBinary::Since(iv), p, q) => (exists|j: int| #![trigger ts[j]] lo <= j < hi && ((j <= i) && (lra_real_interval(iv, time(i) - time(j)) && (lra_eval_tree(*q, t, j, env, lo, hi) && (forall|k: int| #[trigger] lra_eval_in_range(k, lo, hi) ==> ((j < k) ==> ((k <= i) ==> lra_eval_tree(*p, t, k, env, lo, hi)))))))),
        LraEvalTree::Unary(LraUnary::Next(iv), p) => (i + 1 < hi && (lra_real_interval(iv, time(i + 1) - time(i)) && lra_eval_tree(*p, t, i + 1, env, lo, hi))),
        LraEvalTree::Unary(LraUnary::Eventually(iv), p) => (exists|j: int| #![trigger ts[j]] lo <= j < hi && ((i <= j) && (lra_real_interval(iv, time(j) - time(i)) && lra_eval_tree(*p, t, j, env, lo, hi)))),
        LraEvalTree::Binary(LraBinary::Until(iv), p, q) => (exists|j: int| #![trigger ts[j]] lo <= j < hi && ((i <= j) && (lra_real_interval(iv, time(j) - time(i)) && (lra_eval_tree(*q, t, j, env, lo, hi) && (forall|k: int| #[trigger] lra_eval_in_range(k, lo, hi) ==> ((i <= k) ==> ((k < j) ==> lra_eval_tree(*p, t, k, env, lo, hi)))))))),
        LraEvalTree::Unary(LraUnary::ExAdom, p) => (exists|a: real| #![trigger Seq::<real>::empty().push(a)] (lra_eval_active_domain(t, a, lo, hi) && lra_eval_tree(*p, t, i, seq![a] + env, lo, hi))),
        LraEvalTree::Unary(LraUnary::ExR, p) => (exists|a: real| #![trigger Seq::<real>::empty().push(a)] lra_eval_tree(*p, t, i, seq![a] + env, lo, hi)),
        LraEvalTree::Matrix(m) => exists|z: real| lra_real_matrix(m, env, z),
    }
}

proof fn lemma_lra_domain_rebase(
    t: IndexedTrace, w: IndexedTrace, lo: int, hi: int, value: real,
)
    requires
        0 <= lo < hi <= t.snapshots_spec().len(),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
    ensures
        lra_eval_active_domain(t, value, lo, hi)
            == lra_eval_active_domain(w, value, 0, hi - lo),
{
    if lra_eval_active_domain(t, value, lo, hi) {
        let k = choose|k: int| lo <= k < hi
            && #[trigger] snapshot_contains_real(t.snapshots_spec()[k], value);
        assert(w.snapshots_spec()[k - lo] == t.snapshots_spec()[k]);
        assert(snapshot_contains_real(w.snapshots_spec()[k - lo], value));
        assert(lra_eval_active_domain(w, value, 0, hi - lo));
    }
    if lra_eval_active_domain(w, value, 0, hi - lo) {
        let k = choose|k: int| 0 <= k < hi - lo
            && #[trigger] snapshot_contains_real(w.snapshots_spec()[k], value);
        assert(w.snapshots_spec()[k] == t.snapshots_spec()[k + lo]);
        assert(snapshot_contains_real(t.snapshots_spec()[k + lo], value));
        assert(lra_eval_active_domain(t, value, lo, hi));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lra_tree_rebase(
    f: LraEvalTree, t: IndexedTrace, w: IndexedTrace, i: int, lo: int, hi: int, env: Seq<real>,
)
    requires
        t.wf_spec(),
        w.wf_spec(),
        0 <= lo <= i < hi <= t.ts_spec().len(),
        w.base_idx_spec() == t.base_idx_spec() + lo,
        w.ts_spec() == t.ts_spec().subrange(lo, hi),
        w.snapshots_spec() == t.snapshots_spec().subrange(lo, hi),
    ensures
        lra_eval_tree(f, t, i, env, lo, hi)
            == lra_eval_tree(f, w, i - lo, env, 0, hi - lo),
    decreases f,
{
    let base = i - lo;
    let n = hi - lo;
    assert(w.ts_spec()[base] == t.ts_spec()[i]);
    match f {
        LraEvalTree::Atom(..) | LraEvalTree::Matrix(_) => {},
        LraEvalTree::Rel(..) => {
            assert(w.snapshots_spec()[base] == t.snapshots_spec()[i]);
        },
        LraEvalTree::Tp(_) => {},
        LraEvalTree::Unary(LraUnary::Neg, p) => lemma_lra_tree_rebase(*p, t, w, i, lo, hi, env),
        LraEvalTree::Binary(LraBinary::Conj, p, q) | LraEvalTree::Binary(LraBinary::Disj, p, q) => {
            lemma_lra_tree_rebase(*p, t, w, i, lo, hi, env);
            lemma_lra_tree_rebase(*q, t, w, i, lo, hi, env);
        },
        LraEvalTree::Unary(LraUnary::Prev(_), p) => {
            if lo < i {
                assert(w.ts_spec()[base - 1] == t.ts_spec()[i - 1]);
                lemma_lra_tree_rebase(*p, t, w, i - 1, lo, hi, env);
            }
        },
        LraEvalTree::Unary(LraUnary::Next(_), p) => {
            if i + 1 < hi {
                assert(w.ts_spec()[base + 1] == t.ts_spec()[i + 1]);
                lemma_lra_tree_rebase(*p, t, w, i + 1, lo, hi, env);
            }
        },
        LraEvalTree::Unary(LraUnary::ExAdom, p) => {
            assert forall|a: real| #![trigger Seq::<real>::empty().push(a)]
                (lra_eval_active_domain(t, a, lo, hi) &&
                    lra_eval_tree(*p, t, i, seq![a] + env, lo, hi))
                == (lra_eval_active_domain(w, a, 0, n) &&
                    lra_eval_tree(*p, w, base, seq![a] + env, 0, n)) by {
                lemma_lra_domain_rebase(t, w, lo, hi, a);
                lemma_lra_tree_rebase(*p, t, w, i, lo, hi, seq![a] + env);
            }
        },
        LraEvalTree::Unary(LraUnary::ExR, p) => {
            assert forall|a: real| #![trigger Seq::<real>::empty().push(a)]
                lra_eval_tree(*p, t, i, seq![a] + env, lo, hi)
                == lra_eval_tree(*p, w, base, seq![a] + env, 0, n) by {
                lemma_lra_tree_rebase(*p, t, w, i, lo, hi, seq![a] + env);
            }
        },
        LraEvalTree::Unary(LraUnary::Once(iv), p) => {
            if lra_eval_tree(f, t, i, env, lo, hi) {
                let j = choose|j: int| #![trigger t.ts_spec()[j]] lo <= j < hi && j <= i
                    && lra_real_interval(iv, lra_rat_value(t.ts_spec()[i].view_rat()) - lra_rat_value(t.ts_spec()[j].view_rat()))
                    && lra_eval_tree(*p, t, j, env, lo, hi);
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lra_tree_rebase(*p, t, w, j, lo, hi, env);
                assert(lra_eval_in_range(j - lo, 0, n));
                assert(lra_eval_tree(f, w, base, env, 0, n));
            }
            if lra_eval_tree(f, w, base, env, 0, n) {
                let j = choose|j: int| #![trigger w.ts_spec()[j]] 0 <= j < n && j <= base
                    && lra_real_interval(iv, lra_rat_value(w.ts_spec()[base].view_rat()) - lra_rat_value(w.ts_spec()[j].view_rat()))
                    && lra_eval_tree(*p, w, j, env, 0, n);
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lra_tree_rebase(*p, t, w, j + lo, lo, hi, env);
                assert(lra_eval_in_range(j + lo, lo, hi));
                assert(lra_eval_tree(f, t, i, env, lo, hi));
            }
        },
        LraEvalTree::Unary(LraUnary::Eventually(iv), p) => {
            if lra_eval_tree(f, t, i, env, lo, hi) {
                let j = choose|j: int| #![trigger t.ts_spec()[j]] lo <= j < hi && i <= j
                    && lra_real_interval(iv, lra_rat_value(t.ts_spec()[j].view_rat()) - lra_rat_value(t.ts_spec()[i].view_rat()))
                    && lra_eval_tree(*p, t, j, env, lo, hi);
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lra_tree_rebase(*p, t, w, j, lo, hi, env);
                assert(lra_eval_in_range(j - lo, 0, n));
                assert(lra_eval_tree(f, w, base, env, 0, n));
            }
            if lra_eval_tree(f, w, base, env, 0, n) {
                let j = choose|j: int| #![trigger w.ts_spec()[j]] 0 <= j < n && base <= j
                    && lra_real_interval(iv, lra_rat_value(w.ts_spec()[j].view_rat()) - lra_rat_value(w.ts_spec()[base].view_rat()))
                    && lra_eval_tree(*p, w, j, env, 0, n);
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lra_tree_rebase(*p, t, w, j + lo, lo, hi, env);
                assert(lra_eval_in_range(j + lo, lo, hi));
                assert(lra_eval_tree(f, t, i, env, lo, hi));
            }
        },
        LraEvalTree::Binary(LraBinary::Since(iv), p, q) => {
            if lra_eval_tree(f, t, i, env, lo, hi) {
                let j = choose|j: int| #![trigger t.ts_spec()[j]] lo <= j < hi && j <= i
                    && lra_real_interval(iv, lra_rat_value(t.ts_spec()[i].view_rat()) - lra_rat_value(t.ts_spec()[j].view_rat()))
                    && lra_eval_tree(*q, t, j, env, lo, hi) && (forall|k: int| #[trigger] lra_eval_in_range(k, lo, hi) ==> j < k ==> k <= i ==> lra_eval_tree(*p, t, k, env, lo, hi));
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lra_tree_rebase(*q, t, w, j, lo, hi, env);
                let y = j - lo;
                assert forall|k: int| #[trigger] lra_eval_in_range(k, 0, n)
                    implies (!(y < k && k <= base) || lra_eval_tree(*p, w, k, env, 0, n)) by {
                    if y < k && k <= base {
                        let old_k = k + lo;
                        assert(lra_eval_in_range(old_k, lo, hi));
                        assert(j < old_k && old_k <= i);
                        assert(lra_eval_tree(*p, t, old_k, env, lo, hi));
                        lemma_lra_tree_rebase(*p, t, w, k + lo, lo, hi, env);
                    }
                }
                assert(lra_eval_in_range(j - lo, 0, n));
                assert(lra_eval_tree(f, w, base, env, 0, n));
            }
            if lra_eval_tree(f, w, base, env, 0, n) {
                let j = choose|j: int| #![trigger w.ts_spec()[j]] 0 <= j < n && j <= base
                    && lra_real_interval(iv, lra_rat_value(w.ts_spec()[base].view_rat()) - lra_rat_value(w.ts_spec()[j].view_rat()))
                    && lra_eval_tree(*q, w, j, env, 0, n) && (forall|k: int| #[trigger] lra_eval_in_range(k, 0, n) ==> j < k ==> k <= base ==> lra_eval_tree(*p, w, k, env, 0, n));
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lra_tree_rebase(*q, t, w, j + lo, lo, hi, env);
                let y = j + lo;
                assert forall|k: int| #[trigger] lra_eval_in_range(k, lo, hi)
                    implies (!(y < k && k <= i) || lra_eval_tree(*p, t, k, env, lo, hi)) by {
                    if y < k && k <= i {
                        let old_k = k - lo;
                        assert(lra_eval_in_range(old_k, 0, n));
                        assert(j < old_k && old_k <= base);
                        assert(lra_eval_tree(*p, w, old_k, env, 0, n));
                        lemma_lra_tree_rebase(*p, t, w, k, lo, hi, env);
                    }
                }
                assert(lra_eval_in_range(j + lo, lo, hi));
                assert(lra_eval_tree(f, t, i, env, lo, hi));
            }
        },
        LraEvalTree::Binary(LraBinary::Until(iv), p, q) => {
            if lra_eval_tree(f, t, i, env, lo, hi) {
                let j = choose|j: int| #![trigger t.ts_spec()[j]] lo <= j < hi && i <= j
                    && lra_real_interval(iv, lra_rat_value(t.ts_spec()[j].view_rat()) - lra_rat_value(t.ts_spec()[i].view_rat()))
                    && lra_eval_tree(*q, t, j, env, lo, hi) && (forall|k: int| #[trigger] lra_eval_in_range(k, lo, hi) ==> i <= k ==> k < j ==> lra_eval_tree(*p, t, k, env, lo, hi));
                assert(w.ts_spec()[j - lo] == t.ts_spec()[j]);
                lemma_lra_tree_rebase(*q, t, w, j, lo, hi, env);
                let y = j - lo;
                assert forall|k: int| #[trigger] lra_eval_in_range(k, 0, n)
                    implies (!(base <= k && k < y) || lra_eval_tree(*p, w, k, env, 0, n)) by {
                    if base <= k && k < y {
                        let old_k = k + lo;
                        assert(lra_eval_in_range(old_k, lo, hi));
                        assert(i <= old_k && old_k < j);
                        assert(lra_eval_tree(*p, t, old_k, env, lo, hi));
                        lemma_lra_tree_rebase(*p, t, w, k + lo, lo, hi, env);
                    }
                }
                assert(lra_eval_in_range(j - lo, 0, n));
                assert(lra_eval_tree(f, w, base, env, 0, n));
            }
            if lra_eval_tree(f, w, base, env, 0, n) {
                let j = choose|j: int| #![trigger w.ts_spec()[j]] 0 <= j < n && base <= j
                    && lra_real_interval(iv, lra_rat_value(w.ts_spec()[j].view_rat()) - lra_rat_value(w.ts_spec()[base].view_rat()))
                    && lra_eval_tree(*q, w, j, env, 0, n) && (forall|k: int| #[trigger] lra_eval_in_range(k, 0, n) ==> base <= k ==> k < j ==> lra_eval_tree(*p, w, k, env, 0, n));
                assert(w.ts_spec()[j] == t.ts_spec()[j + lo]);
                lemma_lra_tree_rebase(*q, t, w, j + lo, lo, hi, env);
                let y = j + lo;
                assert forall|k: int| #[trigger] lra_eval_in_range(k, lo, hi)
                    implies (!(i <= k && k < y) || lra_eval_tree(*p, t, k, env, lo, hi)) by {
                    if i <= k && k < y {
                        let old_k = k - lo;
                        assert(lra_eval_in_range(old_k, 0, n));
                        assert(base <= old_k && old_k < j);
                        assert(lra_eval_tree(*p, w, old_k, env, 0, n));
                        lemma_lra_tree_rebase(*p, t, w, k, lo, hi, env);
                    }
                }
                assert(lra_eval_in_range(j + lo, lo, hi));
                assert(lra_eval_tree(f, t, i, env, lo, hi));
            }
        },
    }
}

/// Satisfaction on a contiguous inclusive-exclusive range, in original trace coordinates.
pub open spec fn eval_lra_formula_bounds(
    f: LraFormula, t: IndexedTrace, i: int, env: Seq<real>, lo: int, hi: int,
) -> bool {
    0 <= lo <= i < hi <= t.ts_spec().len() && hi <= t.snapshots_spec().len()
        && lra_eval_tree(lra_formula_eval_tree(f), t, i, env, lo, hi)
}

pub open spec fn eval_lra_spec(f: CoreFormula, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool {
    eval_lra_formula_bounds(
        lra_formula_view(f), trace, i as int, core_lra_real_env(env), 0, trace.ts_spec().len() as int,
    )
}

pub open spec fn lra_affine_eval_tree(q: QueryPlan) -> LraEvalTree
    decreases q,
{
    match q {
        QueryPlan::Atom(a) => LraEvalTree::Atom(a.op, lra_affine_poly_view(a.lhs), lra_affine_poly_view(a.rhs)),
        QueryPlan::Rel { rel, args } => LraEvalTree::Rel(rel@, Seq::new(args@.len(), |k: int| lra_affine_poly_view(args@[k]))),
        QueryPlan::Tp(v) => LraEvalTree::Tp(v as int),
        QueryPlan::Neg(p) => LraEvalTree::Unary(LraUnary::Neg, Box::new(lra_affine_eval_tree(*p))),
        QueryPlan::Conj(p, q) => LraEvalTree::Binary(LraBinary::Conj, Box::new(lra_affine_eval_tree(*p)), Box::new(lra_affine_eval_tree(*q))),
        QueryPlan::Disj(p, q) => LraEvalTree::Binary(LraBinary::Disj, Box::new(lra_affine_eval_tree(*p)), Box::new(lra_affine_eval_tree(*q))),
        QueryPlan::Prev(iv, p) => LraEvalTree::Unary(LraUnary::Prev(iv), Box::new(lra_affine_eval_tree(*p))),
        QueryPlan::Once(iv, p) => LraEvalTree::Unary(LraUnary::Once(iv), Box::new(lra_affine_eval_tree(*p))),
        QueryPlan::Since(iv, p, q) => LraEvalTree::Binary(LraBinary::Since(iv), Box::new(lra_affine_eval_tree(*p)), Box::new(lra_affine_eval_tree(*q))),
        QueryPlan::Next(iv, p) => LraEvalTree::Unary(LraUnary::Next(iv), Box::new(lra_affine_eval_tree(*p))),
        QueryPlan::Eventually(iv, p) => LraEvalTree::Unary(LraUnary::Eventually(iv), Box::new(lra_affine_eval_tree(*p))),
        QueryPlan::Until(iv, p, q) => LraEvalTree::Binary(LraBinary::Until(iv), Box::new(lra_affine_eval_tree(*p)), Box::new(lra_affine_eval_tree(*q))),
        QueryPlan::Adom(p) => LraEvalTree::Unary(LraUnary::ExAdom, Box::new(lra_affine_eval_tree(*p))),
        QueryPlan::Project(p) => LraEvalTree::Unary(LraUnary::ExR, Box::new(lra_affine_eval_tree(*p))),
    }
}

pub open spec fn lra_query_eval_tree(q: ExecutableQuery) -> LraEvalTree
    decreases q,
{
    match q {
        ExecutableQuery::Affine(p) => lra_affine_eval_tree(p),
        ExecutableQuery::Parametric(m) => LraEvalTree::Matrix(m),
        ExecutableQuery::Neg(p) => LraEvalTree::Unary(LraUnary::Neg, Box::new(lra_query_eval_tree(*p))),
        ExecutableQuery::Adom(p) => LraEvalTree::Unary(LraUnary::ExAdom, Box::new(lra_query_eval_tree(*p))),
        ExecutableQuery::Prev(iv, p) => LraEvalTree::Unary(LraUnary::Prev(iv), Box::new(lra_query_eval_tree(*p))),
        ExecutableQuery::Next(iv, p) => LraEvalTree::Unary(LraUnary::Next(iv), Box::new(lra_query_eval_tree(*p))),
        ExecutableQuery::Once(iv, p) => LraEvalTree::Unary(LraUnary::Once(iv), Box::new(lra_query_eval_tree(*p))),
        ExecutableQuery::Eventually(iv, p) => LraEvalTree::Unary(LraUnary::Eventually(iv), Box::new(lra_query_eval_tree(*p))),
        ExecutableQuery::Conj(p, q) => LraEvalTree::Binary(LraBinary::Conj, Box::new(lra_query_eval_tree(*p)), Box::new(lra_query_eval_tree(*q))),
        ExecutableQuery::Disj(p, q) => LraEvalTree::Binary(LraBinary::Disj, Box::new(lra_query_eval_tree(*p)), Box::new(lra_query_eval_tree(*q))),
        ExecutableQuery::Since(iv, p, q) => LraEvalTree::Binary(LraBinary::Since(iv), Box::new(lra_query_eval_tree(*p)), Box::new(lra_query_eval_tree(*q))),
        ExecutableQuery::Until(iv, p, q) => LraEvalTree::Binary(LraBinary::Until(iv), Box::new(lra_query_eval_tree(*p)), Box::new(lra_query_eval_tree(*q))),
    }
}

pub open spec fn lra_matrix_wf(m: ParametricMatrix) -> bool
    decreases m,
{
    match m {
        ParametricMatrix::Atom(a) => lra_poly_wf(lra_poly_view(a.bound)) && match a.slope { Some(p) => lra_poly_wf(lra_poly_view(p)), None => true },
        ParametricMatrix::Neg(p) => lra_matrix_wf(*p),
        ParametricMatrix::Conj(p, q) | ParametricMatrix::Disj(p, q) => lra_matrix_wf(*p) && lra_matrix_wf(*q),
    }
}

pub open spec fn lra_rel_args_wf(args: Seq<LraPoly>) -> bool {
    forall|k: int| 0 <= k < args.len() ==> lra_poly_wf(#[trigger] args[k])
}

pub open spec fn lra_eval_tree_wf(f: LraEvalTree) -> bool
    decreases f,
{
    match f {
        LraEvalTree::Atom(_, l, r) => lra_poly_wf(l) && lra_poly_wf(r),
        LraEvalTree::Rel(_, args) => lra_rel_args_wf(args),
        LraEvalTree::Tp(_) => true,
        LraEvalTree::Matrix(m) => lra_matrix_wf(m),
        LraEvalTree::Unary(op, p) => lra_eval_tree_wf(*p) && match op {
            LraUnary::Prev(iv) | LraUnary::Once(iv) | LraUnary::Next(iv) | LraUnary::Eventually(iv) =>
                iv.well_formed_spec(),
            _ => true,
        },
        LraEvalTree::Binary(op, p, q) => lra_eval_tree_wf(*p) && lra_eval_tree_wf(*q) && match op {
            LraBinary::Since(iv) | LraBinary::Until(iv) => iv.well_formed_spec(),
            _ => true,
        },
    }
}

pub open spec fn eval_plan_spec(plan: CTRAPlan, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool {
    exists|lo: int, hi: int|
        #[trigger] window_bounds(trace.ts_spec(), i as int, plan.past_spec(), plan.future_spec(), lo, hi)
        && hi <= trace.snapshots_spec().len()
        && lra_eval_tree(lra_query_eval_tree(plan.body_spec()), trace, i as int, core_lra_real_env(env), lo, hi)
}

pub open spec fn lra_past_only(f: LraFormula) -> bool
    decreases f,
{
    match f {
        LraFormula::Atom(_, _, _)
            | LraFormula::Rel(_, _)
            | LraFormula::Tp(_) => true,
        LraFormula::Unary(LraUnary::Neg, p)
            | LraFormula::Unary(LraUnary::Prev(_), p)
            | LraFormula::Unary(LraUnary::Once(_), p)
            | LraFormula::Unary(LraUnary::ExAdom, p)
            | LraFormula::Unary(LraUnary::ExR, p) => lra_past_only(*p),
        LraFormula::Binary(LraBinary::Conj, p, q)
            | LraFormula::Binary(LraBinary::Disj, p, q)
            | LraFormula::Binary(LraBinary::Since(_), p, q) => lra_past_only(*p) && lra_past_only(*q),
        LraFormula::Unary(LraUnary::Next(_), _)
            | LraFormula::Unary(LraUnary::Eventually(_), _)
            | LraFormula::Binary(LraBinary::Until(_), _, _) => false,
    }
}

pub open spec fn formula_past_only_spec(f: CoreFormula) -> bool {
    lra_past_only(lra_formula_view(f))
}

pub open spec fn lra_var_need(v: int, depth: nat, cap: nat) -> nat {
    if v < depth {
        0
    } else if v - (depth as int) + 1 > cap {
        cap
    } else {
        (v - (depth as int) + 1) as nat
    }
}

pub open spec fn lra_need_max(a: nat, b: nat) -> nat {
    if a < b { b } else { a }
}

pub open spec fn lra_needs_max(args: Seq<nat>) -> nat
    decreases args.len(),
{
    if args.len() == 0 { 0 }
    else { lra_need_max(args[0], lra_needs_max(args.drop_first())) }
}

pub open spec fn lra_poly_need(p: LraPoly, depth: nat, cap: nat) -> nat
    decreases p,
{
    match p {
        LraPoly::Const(_) | LraPoly::MalformedConst => 0,
        LraPoly::Var(v) => lra_var_need(v, depth, cap),
        LraPoly::Add(l, r) | LraPoly::Sub(l, r) | LraPoly::Mul(l, r) => lra_need_max(lra_poly_need(*l, depth, cap), lra_poly_need(*r, depth, cap)),
    }
}

pub open spec fn lra_matrix_need(m: ParametricMatrix, depth: nat, cap: nat) -> nat
    decreases m,
{
    match m {
        ParametricMatrix::Atom(a) => lra_need_max(match a.slope { Some(p) => lra_poly_need(lra_poly_view(p), depth, cap), None => 0 }, lra_poly_need(lra_poly_view(a.bound), depth, cap)),
        ParametricMatrix::Neg(p) => lra_matrix_need(*p, depth, cap),
        ParametricMatrix::Conj(p, q) | ParametricMatrix::Disj(p, q) => lra_need_max(lra_matrix_need(*p, depth, cap), lra_matrix_need(*q, depth, cap)),
    }
}

pub open spec fn lra_eval_tree_need(f: LraEvalTree, depth: nat, cap: nat) -> nat
    decreases f,
{
    match f {
        LraEvalTree::Atom(_, l, r) => lra_need_max(lra_poly_need(l, depth, cap), lra_poly_need(r, depth, cap)),
        LraEvalTree::Rel(_, args) => lra_needs_max(Seq::new(args.len(), |k: int| lra_poly_need(args[k], depth, cap))),
        LraEvalTree::Tp(v) => lra_var_need(v, depth, cap),
        LraEvalTree::Matrix(m) => lra_matrix_need(m, depth, cap),
        LraEvalTree::Unary(op, p) => match op {
            LraUnary::ExAdom | LraUnary::ExR => lra_eval_tree_need(*p, depth + 1, cap),
            _ => lra_eval_tree_need(*p, depth, cap),
        },
        LraEvalTree::Binary(_, p, q) => lra_need_max(lra_eval_tree_need(*p, depth, cap), lra_eval_tree_need(*q, depth, cap)),
    }
}

pub open spec fn core_formula_min_env_spec(f: CoreFormula) -> nat {
    lra_eval_tree_need(lra_formula_eval_tree(lra_formula_view(f)), 0, usize::MAX as nat)
}

pub open spec fn core_formula_exact_env_spec(f: CoreFormula) -> nat {
    lra_eval_tree_need(lra_formula_eval_tree(lra_formula_view(f)), 0, (usize::MAX as nat) + 1)
}

pub open spec fn lra_query_min_env_spec(q: ExecutableQuery) -> nat {
    lra_eval_tree_need(lra_query_eval_tree(q), 0, usize::MAX as nat)
}

spec fn source_nodes(f: CoreFormula) -> nat
    decreases f,
{
    match f {
        CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => 1,
        CoreFormula::Neg(p) | CoreFormula::ExR(p) | CoreFormula::ExAdom(p)
        | CoreFormula::Prev(_, p) | CoreFormula::Next(_, p)
        | CoreFormula::Once(_, p) | CoreFormula::Eventually(_, p) => 1 + source_nodes(*p),
        CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) =>
            1 + source_nodes(*p) + source_nodes(*q),
    }
}

spec fn pending_source_wf(stack: Seq<&CoreFormula>) -> bool
    decreases stack.len(),
{
    stack.len() == 0 || (core_formula_all_wf_spec(*stack.last()) && pending_source_wf(stack.drop_last()))
}

spec fn pending_source_nodes(stack: Seq<&CoreFormula>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 }
    else { source_nodes(*stack.last()) + pending_source_nodes(stack.drop_last()) }
}

proof fn lemma_source_wf_push(stack: Seq<&CoreFormula>, f: &CoreFormula)
    ensures
        pending_source_wf(stack.push(f)) == (pending_source_wf(stack) && core_formula_all_wf_spec(*f)),
        pending_source_nodes(stack.push(f)) == pending_source_nodes(stack) + source_nodes(*f),
{
    assert(stack.push(f).drop_last() =~= stack);
}

pub(crate) fn lra_source_is_wf(formula: &CoreFormula) -> (ok: bool)
    ensures
        ok == core_formula_all_wf_spec(*formula),
{
    let mut stack = Vec::new();
    proof { lemma_source_wf_push(Seq::empty(), formula); }
    stack.push(formula);
    while stack.len() > 0
        invariant pending_source_wf(stack@) == core_formula_all_wf_spec(*formula),
        decreases pending_source_nodes(stack@),
    {
        let ghost prior = stack@;
        let f = stack.pop().unwrap();
        assert(f == prior.last());
        assert(stack@ == prior.drop_last());
        match f {
            CoreFormula::Atom(a) => {
                if !a.all_rats_wf() { return false; }
            },
            CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {},
            CoreFormula::Neg(p) | CoreFormula::ExR(p) | CoreFormula::ExAdom(p) => {
                proof { lemma_source_wf_push(stack@, &**p); }
                stack.push(p);
            },
            CoreFormula::Prev(iv, p) | CoreFormula::Next(iv, p)
            | CoreFormula::Once(iv, p) | CoreFormula::Eventually(iv, p) => {
                if !iv.is_well_formed() { return false; }
                proof { lemma_source_wf_push(stack@, &**p); }
                stack.push(p);
            },
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                proof {
                    lemma_source_wf_push(stack@, &**q);
                    lemma_source_wf_push(stack@.push(&**q), &**p);
                }
                stack.push(q);
                stack.push(p);
            },
            CoreFormula::Since(iv, p, q) | CoreFormula::Until(iv, p, q) => {
                if !iv.is_well_formed() { return false; }
                proof {
                    lemma_source_wf_push(stack@, &**q);
                    lemma_source_wf_push(stack@.push(&**q), &**p);
                }
                stack.push(q);
                stack.push(p);
            },
        }
    }
    true
}

spec fn source_bound(f: CoreFormula) -> ISet<usize> {
    ISet::new(|v: usize| lra_binds_where(lra_formula_view(f), v as int))
}

#[derive(Clone, Copy)]
enum GuardUnary { Negate, OuterBinder, DomainBinder }

#[derive(Clone, Copy)]
enum GuardBinary { Both, Either, Temporal }

enum GuardFrame<'a> {
    Unary(GuardUnary),
    Left(GuardBinary, &'a CoreFormula),
    Right(GuardBinary, BTreeSet<usize>),
}

// A missing set means an unguarded binder has already been found.
spec fn guard_summary(f: CoreFormula) -> Option<ISet<usize>> {
    if core_formula_guarded_adom_spec(f) { Some(source_bound(f)) } else { None }
}

spec fn guard_after_unary(kind: GuardUnary, child: Option<ISet<usize>>) -> Option<ISet<usize>> {
    match child {
        None => None,
        Some(s) => match kind {
            GuardUnary::Negate => Some(ISet::empty()),
            GuardUnary::DomainBinder if !s.contains(0) => None,
            _ => Some(ISet::new(|v: usize| v < usize::MAX && s.contains((v + 1) as usize))),
        },
    }
}

spec fn guard_after_binary(
    kind: GuardBinary, left: Option<ISet<usize>>, right: Option<ISet<usize>>,
) -> Option<ISet<usize>> {
    match (left, right) {
        (Some(l), Some(r)) => Some(match kind {
            GuardBinary::Both => l.union(r),
            GuardBinary::Either => l.intersect(r),
            GuardBinary::Temporal => r,
        }),
        _ => None,
    }
}

spec fn guard_finish(
    frames: Seq<GuardFrame>, value: Option<ISet<usize>>,
) -> Option<ISet<usize>>
    decreases frames.len(),
{
    if frames.len() == 0 { value } else {
        let v = match frames.last() {
            GuardFrame::Unary(k) => guard_after_unary(k, value),
            GuardFrame::Left(k, p) => guard_after_binary(k, value, guard_summary(*p)),
            GuardFrame::Right(k, l) => guard_after_binary(k, Some(l@.to_iset()), value),
        };
        guard_finish(frames.drop_last(), v)
    }
}

spec fn guard_work(frames: Seq<GuardFrame>) -> nat
    decreases frames.len(),
{
    if frames.len() == 0 { 0 }
    else { guard_work(frames.drop_last()) + match frames.last() {
        GuardFrame::Left(_, p) => 3 * source_nodes(*p) + 2,
        _ => 1,
    } }
}

proof fn guard_push(frames: Seq<GuardFrame>, frame: GuardFrame, value: Option<ISet<usize>>)
    ensures
        guard_finish(frames.push(frame), value) == guard_finish(frames, match frame {
            GuardFrame::Unary(k) => guard_after_unary(k, value),
            GuardFrame::Left(k, p) => guard_after_binary(k, value, guard_summary(*p)),
            GuardFrame::Right(k, l) => guard_after_binary(k, Some(l@.to_iset()), value),
        }),
        guard_work(frames.push(frame)) == guard_work(frames) + match frame {
            GuardFrame::Left(_, p) => 3 * source_nodes(*p) + 2,
            _ => 1,
        },
{
    assert(frames.push(frame).drop_last() =~= frames);
}

proof fn guard_failure(frames: Seq<GuardFrame>)
    ensures guard_finish(frames, None) == None,
    decreases frames.len(),
{
    if frames.len() > 0 { guard_failure(frames.drop_last()); }
}

proof fn guard_no_large_index(f: CoreFormula, v: int)
    requires v > usize::MAX,
    ensures !lra_binds_where(lra_formula_view(f), v),
    decreases f,
{
    match f {
        CoreFormula::Atom(_) | CoreFormula::Tp(_) | CoreFormula::Neg(_) => {},
        CoreFormula::Rel { args, .. } => {
            let vs = Seq::new(args@.len(), |k: int| args@[k] as int);
            if vs.contains(v) {
                let k = choose|k: int| 0 <= k < vs.len() && vs[k] == v;
                assert(args@[k] as int == v);
            }
        },
        CoreFormula::Prev(_, p) | CoreFormula::Next(_, p)
        | CoreFormula::Once(_, p) | CoreFormula::Eventually(_, p)
        | CoreFormula::Until(_, _, p) | CoreFormula::Since(_, _, p) => guard_no_large_index(*p, v),
        CoreFormula::ExR(p) | CoreFormula::ExAdom(p) => guard_no_large_index(*p, v + 1),
        CoreFormula::Disj(p, q) | CoreFormula::Conj(p, q) => {
            guard_no_large_index(*p, v);
            guard_no_large_index(*q, v);
        },
    }
}

proof fn guard_unary_model(f: CoreFormula, p: CoreFormula, k: GuardUnary)
    requires
        match k {
            GuardUnary::Negate => f == CoreFormula::Neg(Box::new(p)),
            GuardUnary::OuterBinder => f == CoreFormula::ExR(Box::new(p)),
            GuardUnary::DomainBinder => f == CoreFormula::ExAdom(Box::new(p)),
        },
    ensures guard_summary(f) == guard_after_unary(k, guard_summary(p)),
{
    if let Some(s) = guard_after_unary(k, guard_summary(p)) {
        assert forall|v: usize| #[trigger] s.contains(v) == source_bound(f).contains(v) by {
            if v == usize::MAX {
                guard_no_large_index(p, v as int + 1);
            }
        }
        assert(s =~= source_bound(f));
    }
}

proof fn guard_binary_model(f: CoreFormula, p: CoreFormula, q: CoreFormula, k: GuardBinary)
    requires
        match f {
            CoreFormula::Conj(x, y) => *x == p && *y == q && k == GuardBinary::Both,
            CoreFormula::Disj(x, y) => *x == p && *y == q && k == GuardBinary::Either,
            CoreFormula::Since(_, x, y) | CoreFormula::Until(_, x, y) =>
                *x == p && *y == q && k == GuardBinary::Temporal,
            _ => false,
        },
    ensures guard_summary(f) == guard_after_binary(k, guard_summary(p), guard_summary(q)),
{
    if let Some(s) = guard_after_binary(k, guard_summary(p), guard_summary(q)) {
        assert(s =~= source_bound(f));
    }
}

fn guard_insert_args(args: &[usize]) -> (s: BTreeSet<usize>)
    ensures s@ == args@.to_set(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    let mut s = BTreeSet::new();
    let mut i = 0;
    while i < args.len()
        invariant i <= args@.len(), s@ == args@.take(i as int).to_set(),
        decreases args@.len() - i,
    {
        s.insert(args[i]);
        proof {
            let prior = args@.take(i as int);
            let k = args@[i as int];
            assert(prior.push(k) =~= args@.take(i as int + 1));
            prior.lemma_push_to_set_commute(k);
        }
        i += 1;
    }
    assert(args@.take(i as int) =~= args@);
    s
}

proof fn guard_iterator_step(before: Seq<&usize>, after: Seq<&usize>, key: usize)
    requires 0 < before.len(), *before[0] == key, after == before.drop_first(),
    ensures before.unref().to_set() == after.unref().to_set().insert(key),
{
    broadcast use vstd::seq_lib::group_seq_properties;
    assert(before.unref().drop_first() =~= after.unref());
    assert forall|v: usize| #[trigger] before.unref().contains(v)
        == (v == key || after.unref().contains(v)) by {
        if v == key { assert(before.unref()[0] == v); }
        if before.unref().contains(v) {
            let j = choose|j: int| 0 <= j < before.len() && before.unref()[j] == v;
            if j > 0 { assert(after.unref()[j - 1] == v); }
        }
        if after.unref().contains(v) {
            let j = choose|j: int| 0 <= j < after.len() && after.unref()[j] == v;
            assert(before.unref()[j + 1] == v);
        }
    }
    assert(before.unref().to_set() =~= after.unref().to_set().insert(key));
}

fn guard_binary_set(
    kind: GuardBinary, original_left: BTreeSet<usize>, right: BTreeSet<usize>,
    Ghost(l): Ghost<Set<usize>>, Ghost(r): Ghost<Set<usize>>,
) -> (s: BTreeSet<usize>)
    requires original_left@ == l, right@ == r,
    ensures Some(s@.to_iset()) == guard_after_binary(kind, Some(l.to_iset()), Some(r.to_iset())),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    broadcast use vstd::iset::group_iset_lemmas;
    match kind {
        GuardBinary::Temporal => right,
        GuardBinary::Both => {
            let mut left = original_left;
            let mut keys = right.iter();
            loop
                invariant
                    keys.decrease() is Some,
                    kind == GuardBinary::Both,
                    left@.union(keys.remaining().unref().to_set()) =~= l.union(r),
                decreases keys.decrease().unwrap(),
            {
                let ghost before = keys.remaining();
                let Some(k) = keys.next() else {
                    assert(before.len() == 0);
                    assert(before.unref() =~= Seq::<usize>::empty());
                    assert(left@ =~= l.union(r));
                    assert(left@.to_iset() =~= l.to_iset().union(r.to_iset()));
                    assert(guard_after_binary(kind, Some(l.to_iset()), Some(r.to_iset())) == Some(left@.to_iset()));
                    return left;
                };
                left.insert(*k);
                proof { guard_iterator_step(before, keys.remaining(), *k); }
            }
        },
        GuardBinary::Either => {
            let mut s = BTreeSet::new();
            let mut keys = right.iter();
            loop
                invariant
                    original_left@ == l,
                    keys.decrease() is Some,
                    kind == GuardBinary::Either,
                    s@.union(l.intersect(keys.remaining().unref().to_set())) =~= l.intersect(r),
                decreases keys.decrease().unwrap(),
            {
                let ghost before = keys.remaining();
                let Some(k) = keys.next() else {
                    assert(before.len() == 0);
                    assert(before.unref() =~= Seq::<usize>::empty());
                    assert(s@ =~= l.intersect(r));
                    assert(s@.to_iset() =~= l.to_iset().intersect(r.to_iset()));
                    assert(guard_after_binary(kind, Some(l.to_iset()), Some(r.to_iset())) == Some(s@.to_iset()));
                    return s;
                };
                if original_left.contains(k) { s.insert(*k); }
                proof { guard_iterator_step(before, keys.remaining(), *k); }
            }
        },
    }
}

fn guard_shift_set(source: BTreeSet<usize>) -> (s: BTreeSet<usize>)
    ensures Some(s@.to_iset()) == guard_after_unary(GuardUnary::OuterBinder, Some(source@.to_iset())),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::seq_lib::group_seq_properties;
    let mut s = BTreeSet::new();
    let mut keys = source.iter();
    loop
        invariant
            keys.decrease() is Some,
            forall|v: usize| (#[trigger] s@.contains(v) || (v < usize::MAX && keys.remaining().unref().to_set().contains((v + 1) as usize)))
                <==> (v < usize::MAX && source@.contains((v + 1) as usize)),
        decreases keys.decrease().unwrap(),
    {
        let ghost before = keys.remaining();
        let Some(k) = keys.next() else {
            proof {
                assert(before.len() == 0);
                assert(before.unref() =~= Seq::<usize>::empty());
                let expected = guard_after_unary(GuardUnary::OuterBinder, Some(source@.to_iset())).unwrap();
                assert forall|v: usize| #[trigger] expected.contains(v) == s@.to_iset().contains(v) by {
                    assert(s@.contains(v) == (v < usize::MAX && source@.contains((v + 1) as usize)));
                }
                assert(s@.to_iset() =~= expected);
            }
            return s;
        };
        let ghost prior = s@;
        if *k > 0 { s.insert(*k - 1); }
        proof {
            guard_iterator_step(before, keys.remaining(), *k);
            assert forall|v: usize| (#[trigger] s@.contains(v)
                || (v < usize::MAX && keys.remaining().unref().to_set().contains((v + 1) as usize)))
                <==> (v < usize::MAX && source@.contains((v + 1) as usize)) by {
                assert(s@.contains(v) == (prior.contains(v) || (*k > 0 && *k == v + 1)));
                if v < usize::MAX {
                    let x = (v + 1) as usize;
                    assert(before.unref().to_set().contains(x)
                        == (x == *k || keys.remaining().unref().to_set().contains(x)));
                }
            }
        }
    }
}

pub(crate) fn lra_source_guarded(formula: &CoreFormula) -> (ok: bool)
    ensures
        ok == core_formula_guarded_adom_spec(*formula),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut frames = Vec::new();
    let mut next = Some(formula);
    let mut vars = BTreeSet::new();
    loop
        invariant
            guard_finish(frames@, match next {
                Some(f) => guard_summary(*f),
                None => Some(vars@.to_iset()),
            }) == guard_summary(*formula),
        decreases guard_work(frames@) + match next {
            Some(f) => 3 * source_nodes(*f),
            None => 0,
        },
    {
        if let Some(f) = next {
            let ghost prior_target = guard_summary(*f);
            next = None;
            match f {
                CoreFormula::Atom(_) | CoreFormula::Tp(_) => {
                    vars = BTreeSet::new();
                    assert(vars@.to_iset() =~= source_bound(*f));
                    assert(prior_target == Some(vars@.to_iset()));
                },
                CoreFormula::Rel { args, .. } => {
                    vars = guard_insert_args(args);
                    proof {
                        let ghost ints = Seq::new(args@.len(), |k: int| args@[k] as int);
                        assert forall|v: usize| #[trigger] vars@.contains(v) == ints.contains(v as int) by {
                            if args@.contains(v) {
                                let k = choose|k: int| 0 <= k < args@.len() && args@[k] == v;
                                assert(ints[k] == v as int);
                            }
                            if ints.contains(v as int) {
                                let k = choose|k: int| 0 <= k < ints.len() && ints[k] == v as int;
                                assert(args@[k] == v);
                            }
                        }
                        assert(vars@.to_iset() =~= source_bound(*f));
                        assert(prior_target == Some(vars@.to_iset()));
                    }
                },
                CoreFormula::Prev(_, p) | CoreFormula::Next(_, p)
                | CoreFormula::Once(_, p) | CoreFormula::Eventually(_, p) => {
                    assert(source_bound(*f) =~= source_bound(**p));
                    next = Some(p);
                    assert(guard_finish(frames@, guard_summary(**p)) == guard_summary(*formula));
                },
                CoreFormula::Neg(p) | CoreFormula::ExR(p) | CoreFormula::ExAdom(p) => {
                    let k = match f {
                        CoreFormula::Neg(_) => GuardUnary::Negate,
                        CoreFormula::ExR(_) => GuardUnary::OuterBinder,
                        _ => GuardUnary::DomainBinder,
                    };
                    let frame = GuardFrame::Unary(k);
                    proof {
                        guard_unary_model(*f, **p, k);
                        guard_push(frames@, frame, guard_summary(**p));
                    }
                    frames.push(frame);
                    next = Some(p);
                    assert(guard_finish(frames@, guard_summary(**p)) == guard_summary(*formula));
                },
                CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
                | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) => {
                    let k = match f {
                        CoreFormula::Conj(_, _) => GuardBinary::Both,
                        CoreFormula::Disj(_, _) => GuardBinary::Either,
                        _ => GuardBinary::Temporal,
                    };
                    let frame = GuardFrame::Left(k, &**q);
                    proof {
                        guard_binary_model(*f, **p, **q, k);
                        guard_push(frames@, frame, guard_summary(**p));
                    }
                    frames.push(frame);
                    next = Some(p);
                    assert(guard_finish(frames@, guard_summary(**p)) == guard_summary(*formula));
                },
            }
        } else if frames.len() == 0 {
            return true;
        } else {
            let ghost prior = frames@;
            let ghost before_vars = vars@.to_iset();
            let frame = frames.pop().unwrap();
            assert(prior =~= frames@.push(frame));
            proof { guard_push(frames@, frame, Some(vars@.to_iset())); }
            match frame {
                GuardFrame::Unary(GuardUnary::Negate) => {
                    vars = BTreeSet::new();
                    assert(guard_after_unary(GuardUnary::Negate, Some(before_vars)) == Some(vars@.to_iset()));
                },
                GuardFrame::Unary(k) => {
                    if matches!(k, GuardUnary::DomainBinder) && !vars.contains(&0) {
                        proof { guard_failure(frames@); }
                        return false;
                    }
                    vars = guard_shift_set(vars);
                    assert(guard_after_unary(k, Some(before_vars)) == Some(vars@.to_iset()));
                },
                GuardFrame::Left(k, p) => {
                    let frame = GuardFrame::Right(k, vars);
                    proof { guard_push(frames@, frame, guard_summary(*p)); }
                    frames.push(frame);
                    vars = BTreeSet::new();
                    next = Some(p);
                    assert(guard_finish(frames@, guard_summary(*p)) == guard_summary(*formula));
                },
                GuardFrame::Right(k, left) => {
                    let ghost l = left@;
                    let ghost r = vars@;
                    vars = guard_binary_set(k, left, vars, Ghost(l), Ghost(r));
                    assert(guard_after_binary(k, Some(l.to_iset()), Some(before_vars)) == Some(vars@.to_iset()));
                },
            }
        }
    }
}

fn lra_plan_wf_check(plan: &CTRAPlan) -> (valid: bool)
    ensures valid == plan.wf(),
{
    let zero = ExactRat::zero();
    lra_query_is_wf(&plan.body)
        && exact_rat_is_wf(&plan.past)
        && exact_rat_is_wf(&plan.future)
        && !plan.past.lt_rat(&zero)
        && !plan.future.lt_rat(&zero)
}

fn lra_eval_env_wf(env: &[ExactRat]) -> (valid: bool)
    ensures valid == env_rat_wf(env@),
{
    let mut i = 0usize;
    while i < env.len()
        invariant
            i <= env@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] env@[k]).wf(),
        decreases env@.len() - i,
    {
        if !exact_rat_is_wf(&env[i]) { return false; }
        i += 1;
    }
    true
}

fn prepare_lra_plan_eval(
    plan: &CTRAPlan,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> (prepared: Result<(IndexedTrace, usize), NraEvalError>)
    ensures
        match prepared {
            Ok((window, local)) => {
                let lo = anchor as int - local as int;
                let hi = lo + window.ts_spec().len() as int;
                plan.wf()
                    && trace.wf_spec()
                    && anchor < trace.ts_spec().len()
                    && env_rat_wf(env@)
                    && env@.len() >= lra_query_min_env_spec(plan.body_spec())
                    && window.wf_spec()
                    && local < window.ts_spec().len()
                    && window_bounds(trace.ts_spec(), anchor as int, plan.past_spec(), plan.future_spec(), lo, hi)
                    && window.ts_spec() =~= trace.ts_spec().subrange(lo, hi)
                    && window.snapshots_spec() =~= trace.snapshots_spec().subrange(lo, hi)
                    && window.base_idx_spec() as int == trace.base_idx_spec() as int + lo
            },
            Err(NraEvalError::MalformedTrace) =>
                !trace.wf_spec() || anchor >= trace.ts_spec().len(),
            Err(NraEvalError::MalformedEnv) =>
                trace.wf_spec() && anchor < trace.ts_spec().len()
                    && (!env_rat_wf(env@)
                        || (plan.wf() && env@.len() < lra_query_min_env_spec(plan.body_spec()))),
            Err(NraEvalError::InvalidPlan) =>
                trace.wf_spec() && anchor < trace.ts_spec().len() && env_rat_wf(env@) && !plan.wf(),
            Err(NraEvalError::Compile(_)) => false,
        },
{
    if !trace.is_wf() || anchor >= trace.ts().len() {
        return Err(NraEvalError::MalformedTrace);
    }
    if !lra_eval_env_wf(env) {
        return Err(NraEvalError::MalformedEnv);
    }
    if !lra_plan_wf_check(plan) {
        return Err(NraEvalError::InvalidPlan);
    }
    if !crate::lra_rqc_philly::lra_arity_fits(&plan.body, env.len()) {
        return Err(NraEvalError::MalformedEnv);
    }
    Ok(trace.slice_trace(anchor, &plan.past, &plan.future))
}

spec fn equivalent_trees(x: LraEvalTree, y: LraEvalTree) -> bool {
    &&& (forall|t: IndexedTrace, i: int, e: Seq<real>, lo: int, hi: int|
        #[trigger] lra_eval_tree(x,t,i,e,lo,hi) == #[trigger] lra_eval_tree(y,t,i,e,lo,hi))
    &&& (forall|depth: nat, cap: nat| #[trigger] lra_eval_tree_need(x,depth,cap) ==
        #[trigger] lra_eval_tree_need(y,depth,cap))
}

spec fn lra_refines_query(f: CoreFormula, out: Option<ExecutableQuery>) -> bool {
    match out {
        None => true,
        Some(q) => equivalent_trees(lra_query_eval_tree(q),lra_formula_eval_tree(lra_formula_view(f))),
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unary_congruence(op: LraUnary, x: LraEvalTree, y: LraEvalTree)
    requires equivalent_trees(x,y),
    ensures equivalent_trees(LraEvalTree::Unary(op,Box::new(x)),LraEvalTree::Unary(op,Box::new(y))),
{
    let u = LraEvalTree::Unary(op,Box::new(x));
    let v = LraEvalTree::Unary(op,Box::new(y));
    assert forall|t: IndexedTrace, i: int, e: Seq<real>, lo: int, hi: int|
        #[trigger] lra_eval_tree(u,t,i,e,lo,hi) == #[trigger] lra_eval_tree(v,t,i,e,lo,hi) by {
        reveal_with_fuel(lra_eval_tree,2);
        assert forall|a: real| #![trigger Seq::<real>::empty().push(a)]
            lra_eval_tree(x,t,i,seq![a]+e,lo,hi) == lra_eval_tree(y,t,i,seq![a]+e,lo,hi) by {}
        assert forall|j: int| #![trigger t.ts_spec()[j]]
            lra_eval_tree(x,t,j,e,lo,hi) == lra_eval_tree(y,t,j,e,lo,hi) by {}
        assert(lra_eval_tree(x,t,i,e,lo,hi) == lra_eval_tree(y,t,i,e,lo,hi));
        assert(lra_eval_tree(x,t,i-1,e,lo,hi) == lra_eval_tree(y,t,i-1,e,lo,hi));
        assert(lra_eval_tree(x,t,i+1,e,lo,hi) == lra_eval_tree(y,t,i+1,e,lo,hi));
    }
    assert forall|d: nat, c: nat| #[trigger] lra_eval_tree_need(u,d,c) ==
        #[trigger] lra_eval_tree_need(v,d,c) by {
        assert(lra_eval_tree_need(x,d,c) == lra_eval_tree_need(y,d,c));
        assert(lra_eval_tree_need(x,d+1,c) == lra_eval_tree_need(y,d+1,c));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_binary_congruence(
    op: LraBinary, a: LraEvalTree, b: LraEvalTree, x: LraEvalTree, y: LraEvalTree,
)
    requires equivalent_trees(a,x), equivalent_trees(b,y),
    ensures equivalent_trees(LraEvalTree::Binary(op,Box::new(a),Box::new(b)),
        LraEvalTree::Binary(op,Box::new(x),Box::new(y))),
{
    let u = LraEvalTree::Binary(op,Box::new(a),Box::new(b));
    let v = LraEvalTree::Binary(op,Box::new(x),Box::new(y));
    assert forall|t: IndexedTrace, i: int, e: Seq<real>, lo: int, hi: int|
        #[trigger] lra_eval_tree(u,t,i,e,lo,hi) == #[trigger] lra_eval_tree(v,t,i,e,lo,hi) by {
        reveal_with_fuel(lra_eval_tree,2);
        assert forall|j: int| #![trigger t.ts_spec()[j]]
            lra_eval_tree(b,t,j,e,lo,hi) == lra_eval_tree(y,t,j,e,lo,hi) by {}
        assert forall|k: int| #![trigger lra_eval_in_range(k,lo,hi)]
            lra_eval_tree(a,t,k,e,lo,hi) == lra_eval_tree(x,t,k,e,lo,hi) by {}
        assert(lra_eval_tree(a,t,i,e,lo,hi) == lra_eval_tree(x,t,i,e,lo,hi));
        assert(lra_eval_tree(b,t,i,e,lo,hi) == lra_eval_tree(y,t,i,e,lo,hi));
    }
    assert forall|d: nat, c: nat| #[trigger] lra_eval_tree_need(u,d,c) ==
        #[trigger] lra_eval_tree_need(v,d,c) by {
        assert(lra_eval_tree_need(a,d,c) == lra_eval_tree_need(x,d,c));
        assert(lra_eval_tree_need(b,d,c) == lra_eval_tree_need(y,d,c));
    }
}

fn take_affine(q: &mut QueryPlan) -> (out: QueryPlan)
    ensures out == *old(q), *final(q) == QueryPlan::Tp(0),
{
    let mut next = QueryPlan::Tp(0);
    std::mem::swap(q,&mut next);
    next
}

spec fn lra_children_ready(
    f: CoreFormula, a: Option<ExecutableQuery>, b: Option<ExecutableQuery>,
) -> bool {
    match f {
        CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => true,
        CoreFormula::Neg(p) | CoreFormula::ExR(p) | CoreFormula::ExAdom(p)
        | CoreFormula::Prev(_, p) | CoreFormula::Next(_, p)
        | CoreFormula::Once(_, p) | CoreFormula::Eventually(_, p) =>
            lra_refines_query(*p, a),
        CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
        | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) =>
            lra_refines_query(*p, a) && lra_refines_query(*q, b),
    }
}

enum LraLowerFrame<'a> {
    Unary(&'a CoreFormula),
    Left(&'a CoreFormula, &'a CoreFormula),
    Right(&'a CoreFormula, Option<ExecutableQuery>),
}

spec fn lra_frame_parent(frame: LraLowerFrame) -> CoreFormula {
    match frame {
        LraLowerFrame::Unary(parent) | LraLowerFrame::Left(parent, _)
        | LraLowerFrame::Right(parent, _) => *parent,
    }
}

spec fn lra_frame_matches(frame: LraLowerFrame, focus: CoreFormula) -> bool {
    let parent = lra_frame_parent(frame);
    match frame {
        LraLowerFrame::Unary(_) => match parent {
            CoreFormula::Neg(p) | CoreFormula::ExR(p) | CoreFormula::ExAdom(p)
            | CoreFormula::Prev(_, p) | CoreFormula::Next(_, p)
            | CoreFormula::Once(_, p) | CoreFormula::Eventually(_, p) => focus == *p,
            _ => false,
        },
        LraLowerFrame::Left(_, next) => match parent {
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) =>
                focus == *p && *next == *q,
            _ => false,
        },
        LraLowerFrame::Right(_, compiled_left) => match parent {
            CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
            | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) =>
                focus == *q && lra_refines_query(*p, compiled_left),
            _ => false,
        },
    }
}

spec fn lra_lower_chain(stack: Seq<LraLowerFrame>, focus: CoreFormula, root: CoreFormula) -> bool
    decreases stack.len(),
{
    &&& core_formula_all_wf_spec(focus)
    &&& if stack.len() == 0 { focus == root }
        else {
            lra_frame_matches(stack.last(), focus)
                && lra_lower_chain(stack.drop_last(), lra_frame_parent(stack.last()), root)
        }
}

spec fn lra_lower_weight(stack: Seq<LraLowerFrame>) -> nat
    decreases stack.len(),
{
    if stack.len() == 0 { 0 }
    else { lra_lower_weight(stack.drop_last()) + match stack.last() {
        LraLowerFrame::Left(_, rhs) => 2 + 3 * source_nodes(*rhs),
        _ => 1,
    } }
}

proof fn lemma_lra_lower_push(
    stack: Seq<LraLowerFrame>, frame: LraLowerFrame, focus: CoreFormula, root: CoreFormula,
)
    ensures
        lra_lower_chain(stack.push(frame), focus, root) ==
            (core_formula_all_wf_spec(focus) && lra_frame_matches(frame, focus)
                && lra_lower_chain(stack, lra_frame_parent(frame), root)),
        lra_lower_weight(stack.push(frame)) == lra_lower_weight(stack) + match frame {
            LraLowerFrame::Left(_, rhs) => 2 + 3 * source_nodes(*rhs),
            _ => 1,
        },
{
    assert(stack.push(frame).drop_last() =~= stack);
    assert(stack.push(frame).last() == frame);
}

#[verifier::spinoff_prover]
fn lower_lra_program(f: &CoreFormula) -> (out: Option<ExecutableQuery>)
    requires core_formula_all_wf_spec(*f),
    ensures lra_refines_query(*f, out),
{
    let mut focus = f;
    let mut descending = true;
    let mut compiled = None;
    let mut stack = Vec::new();
    loop
        invariant
            lra_lower_chain(stack@, *focus, *f),
            !descending ==> lra_refines_query(*focus, compiled),
        decreases lra_lower_weight(stack@) + if descending { 3 * source_nodes(*focus) } else { 0nat },
    {
        if descending {
            match focus {
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {
                    compiled = compile_lra_node(focus, None, None);
                    descending = false;
                },
                CoreFormula::Neg(p) | CoreFormula::ExR(p) | CoreFormula::ExAdom(p)
                | CoreFormula::Prev(_, p) | CoreFormula::Next(_, p)
                | CoreFormula::Once(_, p) | CoreFormula::Eventually(_, p) => {
                    let frame = LraLowerFrame::Unary(focus);
                    proof { lemma_lra_lower_push(stack@, frame, **p, *f); }
                    stack.push(frame);
                    focus = p;
                },
                CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q)
                | CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) => {
                    let frame = LraLowerFrame::Left(focus, &**q);
                    proof { lemma_lra_lower_push(stack@, frame, **p, *f); }
                    stack.push(frame);
                    focus = p;
                },
            }
        } else if stack.len() == 0 {
            return compiled;
        } else {
            let ghost prior = stack@;
            let frame = stack.pop().unwrap();
            assert(prior =~= stack@.push(frame));
            proof { lemma_lra_lower_push(stack@, frame, *focus, *f); }
            match frame {
                LraLowerFrame::Unary(parent) => {
                    compiled = compile_lra_node(parent, compiled, None);
                    focus = parent;
                },
                LraLowerFrame::Left(parent, right) => {
                    let frame = LraLowerFrame::Right(parent, compiled);
                    proof { lemma_lra_lower_push(stack@, frame, *right, *f); }
                    stack.push(frame);
                    focus = right;
                    compiled = None;
                    descending = true;
                },
                LraLowerFrame::Right(parent, left) => {
                    compiled = compile_lra_node(parent, left, compiled);
                    focus = parent;
                },
            }
        }
    }
}


#[verifier::spinoff_prover]
fn compile_lra_node(node: &CoreFormula, a: Option<ExecutableQuery>, b: Option<ExecutableQuery>)
    -> (out: Option<ExecutableQuery>)
    requires core_formula_all_wf_spec(*node), lra_children_ready(*node,a,b),
    ensures lra_refines_query(*node,out),
{
    match node {
        CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {
            match crate::lra_rqc_philly::compile_lra_leaf(node) {
                Some(q) => Some(ExecutableQuery::Affine(q)),
                None => None,
            }
        },
        CoreFormula::ExR(p) => {
            if let Some(mut child) = a {
                let ghost old_child = child;
                if let ExecutableQuery::Affine(q) = &mut child {
                    let inner = take_affine(q);
                    proof {
                        lemma_unary_congruence(LraUnary::ExR,lra_query_eval_tree(old_child),
                            lra_formula_eval_tree(lra_formula_view(**p)));
                    }
                    return Some(ExecutableQuery::Affine(QueryPlan::Project(Box::new(inner))));
                }
            }
            match compile_parametric_checked(p) {
                Some(m) => Some(ExecutableQuery::Parametric(m)),
                None => None,
            }
        },
        CoreFormula::Neg(_p) => {
            let Some(mut x) = a else { return None; };
            proof {
                lemma_unary_congruence(LraUnary::Neg,lra_query_eval_tree(x),
                    lra_formula_eval_tree(lra_formula_view(**_p)));
            }
            if let ExecutableQuery::Affine(u) = &mut x {
                let inner = take_affine(u);
                Some(ExecutableQuery::Affine(QueryPlan::Neg(Box::new(inner))))
            } else {
                Some(ExecutableQuery::Neg(Box::new(x)))
            }
        },
        CoreFormula::ExAdom(_p) => {
            let Some(mut x) = a else { return None; };
            proof {
                lemma_unary_congruence(LraUnary::ExAdom,lra_query_eval_tree(x),
                    lra_formula_eval_tree(lra_formula_view(**_p)));
            }
            if let ExecutableQuery::Affine(u) = &mut x {
                let inner = take_affine(u);
                Some(ExecutableQuery::Affine(QueryPlan::Adom(Box::new(inner))))
            } else {
                Some(ExecutableQuery::Adom(Box::new(x)))
            }
        },
        CoreFormula::Prev(iv,_p) => {
            let Some(mut x) = a else { return None; };
            proof {
                lemma_unary_congruence(LraUnary::Prev(*iv),lra_query_eval_tree(x),
                    lra_formula_eval_tree(lra_formula_view(**_p)));
            }
            if let ExecutableQuery::Affine(u) = &mut x {
                let inner = take_affine(u);
                Some(ExecutableQuery::Affine(QueryPlan::Prev(iv.clone_interval(),Box::new(inner))))
            } else {
                Some(ExecutableQuery::Prev(iv.clone_interval(),Box::new(x)))
            }
        },
        CoreFormula::Once(iv,_p) => {
            let Some(mut x) = a else { return None; };
            proof {
                lemma_unary_congruence(LraUnary::Once(*iv),lra_query_eval_tree(x),
                    lra_formula_eval_tree(lra_formula_view(**_p)));
            }
            if let ExecutableQuery::Affine(u) = &mut x {
                let inner = take_affine(u);
                Some(ExecutableQuery::Affine(QueryPlan::Once(iv.clone_interval(),Box::new(inner))))
            } else {
                Some(ExecutableQuery::Once(iv.clone_interval(),Box::new(x)))
            }
        },
        CoreFormula::Next(iv,_p) => {
            let Some(mut x) = a else { return None; };
            proof {
                lemma_unary_congruence(LraUnary::Next(*iv),lra_query_eval_tree(x),
                    lra_formula_eval_tree(lra_formula_view(**_p)));
            }
            if let ExecutableQuery::Affine(u) = &mut x {
                let inner = take_affine(u);
                Some(ExecutableQuery::Affine(QueryPlan::Next(iv.clone_interval(),Box::new(inner))))
            } else {
                Some(ExecutableQuery::Next(iv.clone_interval(),Box::new(x)))
            }
        },
        CoreFormula::Eventually(iv,_p) => {
            let Some(mut x) = a else { return None; };
            proof {
                lemma_unary_congruence(LraUnary::Eventually(*iv),lra_query_eval_tree(x),
                    lra_formula_eval_tree(lra_formula_view(**_p)));
            }
            if let ExecutableQuery::Affine(u) = &mut x {
                let inner = take_affine(u);
                Some(ExecutableQuery::Affine(QueryPlan::Eventually(iv.clone_interval(),Box::new(inner))))
            } else {
                Some(ExecutableQuery::Eventually(iv.clone_interval(),Box::new(x)))
            }
        },
        CoreFormula::Conj(_p,_q) => {
            let (Some(mut x), Some(mut y)) = (a,b) else { return None; };
            proof {
                lemma_binary_congruence(LraBinary::Conj,lra_query_eval_tree(x),lra_query_eval_tree(y),
                    lra_formula_eval_tree(lra_formula_view(**_p)),lra_formula_eval_tree(lra_formula_view(**_q)));
            }
            if let (ExecutableQuery::Affine(u),ExecutableQuery::Affine(v)) = (&mut x,&mut y) {
                let l = take_affine(u);
                let r = take_affine(v);
                Some(ExecutableQuery::Affine(QueryPlan::Conj(Box::new(l),Box::new(r))))
            } else {
                Some(ExecutableQuery::Conj(Box::new(x),Box::new(y)))
            }
        },
        CoreFormula::Disj(_p,_q) => {
            let (Some(mut x), Some(mut y)) = (a,b) else { return None; };
            proof {
                lemma_binary_congruence(LraBinary::Disj,lra_query_eval_tree(x),lra_query_eval_tree(y),
                    lra_formula_eval_tree(lra_formula_view(**_p)),lra_formula_eval_tree(lra_formula_view(**_q)));
            }
            if let (ExecutableQuery::Affine(u),ExecutableQuery::Affine(v)) = (&mut x,&mut y) {
                let l = take_affine(u);
                let r = take_affine(v);
                Some(ExecutableQuery::Affine(QueryPlan::Disj(Box::new(l),Box::new(r))))
            } else {
                Some(ExecutableQuery::Disj(Box::new(x),Box::new(y)))
            }
        },
        CoreFormula::Since(iv,_p,_q) => {
            let (Some(mut x), Some(mut y)) = (a,b) else { return None; };
            proof {
                lemma_binary_congruence(LraBinary::Since(*iv),lra_query_eval_tree(x),lra_query_eval_tree(y),
                    lra_formula_eval_tree(lra_formula_view(**_p)),lra_formula_eval_tree(lra_formula_view(**_q)));
            }
            if let (ExecutableQuery::Affine(u),ExecutableQuery::Affine(v)) = (&mut x,&mut y) {
                let l = take_affine(u);
                let r = take_affine(v);
                Some(ExecutableQuery::Affine(QueryPlan::Since(iv.clone_interval(),Box::new(l),Box::new(r))))
            } else {
                Some(ExecutableQuery::Since(iv.clone_interval(),Box::new(x),Box::new(y)))
            }
        },
        CoreFormula::Until(iv,_p,_q) => {
            let (Some(mut x), Some(mut y)) = (a,b) else { return None; };
            proof {
                lemma_binary_congruence(LraBinary::Until(*iv),lra_query_eval_tree(x),lra_query_eval_tree(y),
                    lra_formula_eval_tree(lra_formula_view(**_p)),lra_formula_eval_tree(lra_formula_view(**_q)));
            }
            if let (ExecutableQuery::Affine(u),ExecutableQuery::Affine(v)) = (&mut x,&mut y) {
                let l = take_affine(u);
                let r = take_affine(v);
                Some(ExecutableQuery::Affine(QueryPlan::Until(iv.clone_interval(),Box::new(l),Box::new(r))))
            } else {
                Some(ExecutableQuery::Until(iv.clone_interval(),Box::new(x),Box::new(y)))
            }
        },
    }
}

/// Trace-independent CTRA compilation (`CRV.compileLRA`, `CRV.compileLRA_sound`).
#[verifier::spinoff_prover]
pub fn compile_lra(f: &CoreFormula) -> (res: Result<CTRAPlan, CompileError>)
    ensures
        match res {
            Ok(plan) => plan.wf()
                && lra_query_min_env_spec(plan.body_spec()) == core_formula_min_env_spec(*f)
                && (forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|
                    t.wf_spec()
                        && i < t.ts_spec().len()
                        && env_rat_wf(env)
                        && (env.len() as nat) >= core_formula_min_env_spec(*f)
                    ==> #[trigger] eval_plan_spec(plan, t, i, env) == eval_lra_spec(*f, t, i, env)),
            Err(_) => true,
        },
{
    if !lra_source_is_wf(f) {
        return Err(CompileError::MalformedInterval);
    }
    if !lra_source_guarded(f) {
        return Err(CompileError::UnguardedAdom);
    }
    let h = f.horizon_wf();
    let (Some(dm), Some(dp)) = (h.past, h.future) else {
        return Err(CompileError::UnboundedHorizon);
    };
    let Some(body) = lower_lra_program(f) else {
        return Err(CompileError::NonAffineProduct);
    };
    if !lra_query_is_wf(&body) {
        return Err(CompileError::MalformedInterval);
    }
    let plan = build_lra_ctra(body,dm,dp);
    proof {
        crate::locality::lemma_core_horizon(*f,dm,dp);
        let x = lra_query_eval_tree(body);
        let y = lra_formula_eval_tree(lra_formula_view(*f));
        assert(equivalent_trees(x,y));
        assert(lra_eval_tree_need(x,0,usize::MAX as nat) == lra_eval_tree_need(y,0,usize::MAX as nat));
        assert forall|t: IndexedTrace, i: usize, env: Seq<ExactRat>|
            t.wf_spec() && i < t.ts_spec().len() && env_rat_wf(env)
            && (env.len() as nat) >= core_formula_min_env_spec(*f)
            implies #[trigger] eval_plan_spec(plan,t,i,env) == eval_lra_spec(*f,t,i,env) by {
            let ts = t.ts_spec();
            let a = i as int;
            let e = core_lra_real_env(env);
            crate::locality::lemma_window_exists(ts,a,dm,dp);
            assert forall|lo: int, hi: int| #[trigger] window_bounds(ts,a,dm,dp,lo,hi)
                implies lra_eval_tree(x,t,a,e,lo,hi) == eval_lra_spec(*f,t,i,env) by {
                crate::locality::lemma_core_formula_window_local(*f,t,i,env,dm,dp,lo,hi);
                assert(lra_eval_tree(x,t,a,e,lo,hi) == lra_eval_tree(y,t,a,e,lo,hi));
            }
            let (lo,hi) = choose|lo: int, hi: int| #[trigger] window_bounds(ts,a,dm,dp,lo,hi);
            assert(lra_eval_tree(x,t,a,e,lo,hi) == eval_lra_spec(*f,t,i,env));
        }
    }
    Ok(plan)
}

/// Evaluate a certified CTRA plan on the horizon-local slice `[t_i - past, t_i + future]`
/// (`CRV.evalPlan`, `CRV.compileLRA_sound`, `CRV.horizon_locality`).
pub fn eval_plan(plan: &CTRAPlan, trace: &IndexedTrace, anchor: usize, env: &[ExactRat]) -> (ans: bool)
    requires
        plan.wf(),
        trace.wf_spec(),
        anchor < trace.ts_spec().len(),
        trace.base_idx_spec() + trace.ts_spec().len() <= usize::MAX,
        env_rat_wf(env@),
        (env@.len() as nat) >= lra_query_min_env_spec(plan.body_spec()),
    ensures
        ans == eval_plan_spec(*plan, *trace, anchor, env@),
{
    try_eval_plan(plan, trace, anchor, env)
        .expect("eval_plan precondition violated: trace, env, and plan must be well-formed with anchor < ts.len()")
}

/// Fallible checked entry point for evaluating a [`CTRAPlan`] without panicking on malformed
/// traces, non-well-formed `env` rationals (`den <= 0`), short environments, or tampered plans.
pub fn try_eval_plan(
    plan: &CTRAPlan,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> (res: Result<bool, NraEvalError>)
    ensures
        (plan.wf()
            && trace.wf_spec()
            && anchor < trace.ts_spec().len()
            && trace.base_idx_spec() + trace.ts_spec().len() <= usize::MAX
            && env_rat_wf(env@)
            && (env@.len() as nat) >= lra_query_min_env_spec(plan.body_spec()))
            ==> res == Ok(eval_plan_spec(*plan, *trace, anchor, env@)),
        (plan.wf()
            && trace.wf_spec()
            && anchor < trace.ts_spec().len()
            && trace.base_idx_spec() + trace.ts_spec().len() <= usize::MAX
            && env_rat_wf(env@)
            && (env@.len() as nat) < lra_query_min_env_spec(plan.body_spec()))
            ==> res == Err(NraEvalError::MalformedEnv),
{
    proof { lemma_lra_project_callable(); }
    try_eval_plan_checked(plan, trace, anchor, env, &proj_eliminate)
}

} // verus!

impl fmt::Display for NraEvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NraEvalError::MalformedTrace => write!(f, "malformed trace or out-of-bounds anchor"),
            NraEvalError::MalformedEnv => {
                write!(f, "environment contains non-well-formed rational (den <= 0)")
            }
            NraEvalError::InvalidPlan => write!(f, "plan failed well-formedness checks"),
            NraEvalError::Compile(err) => write!(f, "compilation error: {err:?}"),
        }
    }
}

impl std::error::Error for NraEvalError {}

impl CTRAPlan {
    pub fn is_wf(&self) -> bool {
        lra_plan_wf_check(self)
    }
}

verus! {
spec fn mixed_truth(p:ExecutableQuery,t:IndexedTrace,i:int,e:Seq<real>) -> bool {
    lra_eval_tree(lra_query_eval_tree(p),t,i,e,0,t.ts_spec().len() as int)
}

// The cursor moves away from the anchor. Once a guard fails, no later
// witness can satisfy Since or Until. Unary windows have no guard.
#[derive(Clone,Copy)]
struct MixedScan<'a> {
    guard: Option<&'a ExecutableQuery>,
    witness: &'a ExecutableQuery,
    past: bool,
    lo: usize,
    hi: usize,
    cursor: usize,
}

spec fn mixed_scan_wf(s:MixedScan,t:IndexedTrace) -> bool {
    &&& s.lo<=s.hi<=t.ts_spec().len()
    &&& s.cursor<t.ts_spec().len()
    &&& lra_query_wf_spec(*s.witness)
    &&& s.guard.is_some() ==> lra_query_wf_spec(*s.guard.unwrap())
}

spec fn mixed_eligible(s:MixedScan,j:int) -> bool {
    s.lo<=j<s.hi && (if s.past {j<=s.cursor} else {s.cursor<=j})
}

spec fn mixed_guard(s:MixedScan,t:IndexedTrace,k:int,e:Seq<real>) -> bool {
    match s.guard {Some(p)=>mixed_truth(*p,t,k,e),None=>true}
}

spec fn mixed_between(s:MixedScan,j:int,k:int) -> bool {
    if s.past {j<k<=s.cursor} else {s.cursor<=k<j}
}

spec fn mixed_path(s:MixedScan,t:IndexedTrace,j:int,e:Seq<real>) -> bool {
    mixed_eligible(s,j) && mixed_truth(*s.witness,t,j,e)
        && forall|k:int| #[trigger] lra_eval_in_range(k,0,t.ts_spec().len() as int)
            && mixed_between(s,j,k) ==> mixed_guard(s,t,k,e)
}

spec fn mixed_scan(s:MixedScan,t:IndexedTrace,e:Seq<real>) -> bool {
    exists|j:int| #[trigger] mixed_path(s,t,j,e)
}

spec fn mixed_shift(s:MixedScan) -> MixedScan {
    MixedScan{cursor:if s.past {(s.cursor-1) as usize} else {(s.cursor+1) as usize},..s}
}

spec fn mixed_more(s:MixedScan) -> bool {
    if s.past {s.lo<s.cursor} else {s.cursor+1<s.hi}
}

spec fn mixed_tail(s:MixedScan,t:IndexedTrace,e:Seq<real>) -> bool {
    mixed_more(s) && mixed_guard(s,t,s.cursor as int,e) && mixed_scan(mixed_shift(s),t,e)
}

proof fn lemma_mixed_step(s:MixedScan,t:IndexedTrace,e:Seq<real>)
    requires mixed_scan_wf(s,t),
    ensures mixed_scan(s,t,e)==
        ((s.lo<=s.cursor<s.hi && mixed_truth(*s.witness,t,s.cursor as int,e)) || mixed_tail(s,t,e)),
{
    let i=s.cursor as int;
    let n=mixed_shift(s);
    let hi=t.ts_spec().len() as int;
    if mixed_scan(s,t,e) {
        let j=choose|j:int| #[trigger] mixed_path(s,t,j,e);
        if i!=j {
            assert(mixed_more(s));
            assert(lra_eval_in_range(i,0,hi));
            assert(mixed_guard(s,t,i,e));
            assert forall|k:int| #[trigger] lra_eval_in_range(k,0,hi) && mixed_between(n,j,k)
                implies mixed_guard(n,t,k,e) by {
                assert(mixed_between(s,j,k));
            }
            assert(mixed_path(n,t,j,e));
        }
    }
    if s.lo<=i<s.hi && mixed_truth(*s.witness,t,i,e) { assert(mixed_path(s,t,i,e)); }
    if mixed_tail(s,t,e) {
        let j=choose|j:int| #[trigger] mixed_path(n,t,j,e);
        assert forall|k:int| #[trigger] lra_eval_in_range(k,0,hi) && mixed_between(s,j,k)
            implies mixed_guard(s,t,k,e) by {
            if k!=i { assert(mixed_between(n,j,k)); }
        }
        assert(mixed_path(s,t,j,e));
    }
}

spec fn mixed_window_source(f:ExecutableQuery,s:MixedScan,iv:Interval) -> bool {
    match f {
        ExecutableQuery::Since(w,p,q) => s.past && w==iv && s.guard==Some(&*p) && *s.witness==*q,
        ExecutableQuery::Until(w,p,q) => !s.past && w==iv && s.guard==Some(&*p) && *s.witness==*q,
        ExecutableQuery::Once(w,q) => s.past && w==iv && s.guard.is_none() && *s.witness==*q,
        ExecutableQuery::Eventually(w,q) => !s.past && w==iv && s.guard.is_none() && *s.witness==*q,
        _=>false,
    }
}

spec fn mixed_exact_window(s:MixedScan,t:IndexedTrace,iv:Interval) -> bool {
    forall|j:int| 0<=j<t.ts_spec().len() ==> (s.lo<=j<s.hi)==
        #[trigger] crate::ast_macros::time_window_member(t.ts_spec(),iv,s.cursor as int,j,s.past)
}

#[verifier::spinoff_prover]
proof fn lemma_mixed_window(f:ExecutableQuery,s:MixedScan,t:IndexedTrace,iv:Interval,e:Seq<real>)
    requires mixed_scan_wf(s,t),mixed_window_source(f,s,iv),mixed_exact_window(s,t,iv),
    ensures mixed_truth(f,t,s.cursor as int,e)==mixed_scan(s,t,e),
{
    let i=s.cursor as int;
    let ts=t.ts_spec();
    let h=ts.len() as int;
    let p=lra_query_eval_tree(*s.witness);
    let guard=|k:int| mixed_guard(s,t,k,e);
    let valid=|j:int| crate::ast_macros::time_window_member(ts,iv,i,j,s.past);
    if mixed_truth(f,t,i,e) {
        assert(exists|j:int| #![trigger ts[j]] 0<=j<h && valid(j) && lra_eval_tree(p,t,j,e,0,h)
            && (forall|k:int| #[trigger] lra_eval_in_range(k,0,h) && mixed_between(s,j,k) ==> guard(k))) by {
            match f {
                ExecutableQuery::Since(_,_,_)|ExecutableQuery::Until(_,_,_)=>{},
                ExecutableQuery::Once(_,_)|ExecutableQuery::Eventually(_,_)=>{},
                _=>assert(false),
            }
        }
        let j=choose|j:int| #![trigger ts[j]] 0<=j<h && valid(j) && lra_eval_tree(p,t,j,e,0,h)
            && (forall|k:int| #[trigger] lra_eval_in_range(k,0,h) && mixed_between(s,j,k) ==> guard(k));
        assert(mixed_path(s,t,j,e));
    }
    if mixed_scan(s,t,e) {
        let j=choose|j:int| #[trigger] mixed_path(s,t,j,e);
        assert(valid(j));
        assert(0<=j<h);
        assert(ts[j]==t.ts_spec()[j]);
        match f {
            ExecutableQuery::Since(_,_,_)|ExecutableQuery::Until(_,_,_)=>{},
            ExecutableQuery::Once(_,_)|ExecutableQuery::Eventually(_,_)=>{},
            _=>assert(false),
        }
    }
}

spec fn mixed_adom(p:ExecutableQuery,t:IndexedTrace,i:int,e:Seq<real>,values:Seq<ExactRat>,k:int) -> bool {
    exists|j:int| k<=j<values.len() && mixed_truth(p,t,i,
        seq![lra_rat_value((#[trigger] values[j]).view_rat())]+e)
}

spec fn mixed_domain(t:IndexedTrace,values:Seq<ExactRat>) -> bool {
    &&& env_rat_wf(values)
    &&& forall|a:real| #[trigger] lra_eval_active_domain(t,a,0,t.ts_spec().len() as int)==
        (exists|k:int| 0<=k<values.len() && lra_rat_value((#[trigger] values[k]).view_rat())==a)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn mixed_values(t:&IndexedTrace) -> (values:Vec<ExactRat>)
    requires t.wf_spec(),
    ensures mixed_domain(*t,values@),
{
    let values=t.active_domain_values();
    proof {
        let n=t.ts_spec().len() as int;
        let s=t.snapshots_spec();
        assert forall|a:real| #[trigger] lra_eval_active_domain(*t,a,0,n)==
            (exists|k:int| 0<=k<values@.len() && lra_rat_value((#[trigger] values@[k]).view_rat())==a) by {
            if lra_eval_active_domain(*t,a,0,n) {
                let j=choose|j:int| 0<=j<n && #[trigger] snapshot_contains_real(s[j],a);
                let r=choose|r:(int,int)| #[trigger] crate::trace::snapshot_contains_rat(s[j],r) &&
                    lra_rat_value(r)==a;
                assert(crate::trace::trace_active_domain_contains(*t,r));
                let k=choose|k:int| 0<=k<values@.len() && crate::num::rat_eq((#[trigger] values@[k]).view_rat(),r);
                crate::locality::lemma_real_fraction_order(values@[k].view_rat(),r);
            }
            if exists|k:int| 0<=k<values@.len() && lra_rat_value((#[trigger] values@[k]).view_rat())==a {
                let k=choose|k:int| 0<=k<values@.len() && lra_rat_value((#[trigger] values@[k]).view_rat())==a;
                let r=values@[k].view_rat();
                assert(crate::trace::trace_active_domain_contains(*t,r));
                let j=choose|j:int| 0<=j<s.len() && #[trigger] crate::trace::snapshot_contains_rat(s[j],r);
                assert(snapshot_contains_real(s[j],a));
            }
        }
    }
    values
}

proof fn lemma_mixed_adom(p:ExecutableQuery,t:IndexedTrace,i:int,e:Seq<real>,v:Seq<ExactRat>)
    requires mixed_domain(t,v),
    ensures mixed_adom(p,t,i,e,v,0)==mixed_truth(ExecutableQuery::Adom(Box::new(p)),t,i,e),
{
    let n=t.ts_spec().len() as int;
    if mixed_adom(p,t,i,e,v,0) {
        let k=choose|k:int| 0<=k<v.len() && mixed_truth(p,t,i,seq![lra_rat_value((#[trigger] v[k]).view_rat())]+e);
        let x=lra_rat_value(v[k].view_rat());
        assert(lra_eval_active_domain(t,x,0,n));
        assert(mixed_truth(p,t,i,seq![x]+e));
    }
    if mixed_truth(ExecutableQuery::Adom(Box::new(p)),t,i,e) {
        let x=choose|x:real| #![trigger Seq::<real>::empty().push(x)]
            lra_eval_active_domain(t,x,0,n) && mixed_truth(p,t,i,seq![x]+e);
        let k=choose|k:int| 0<=k<v.len() && lra_rat_value((#[trigger] v[k]).view_rat())==x;
        assert(mixed_truth(p,t,i,seq![lra_rat_value(v[k].view_rat())]+e));
    }
}

proof fn lemma_mixed_adom_step(p:ExecutableQuery,t:IndexedTrace,i:int,e:Seq<real>,v:Seq<ExactRat>,k:int)
    requires 0<=k<v.len(),
    ensures mixed_adom(p,t,i,e,v,k)==(mixed_truth(p,t,i,seq![lra_rat_value(v[k].view_rat())]+e)
        || mixed_adom(p,t,i,e,v,k+1)),
{
    if mixed_adom(p,t,i,e,v,k) {
        let j=choose|j:int| k<=j<v.len() && mixed_truth(p,t,i,seq![lra_rat_value((#[trigger] v[j]).view_rat())]+e);
    }
    if mixed_adom(p,t,i,e,v,k+1) {
        let j=choose|j:int| k+1<=j<v.len() && mixed_truth(p,t,i,seq![lra_rat_value((#[trigger] v[j]).view_rat())]+e);
    }
}

enum MixedGoal<'a> {
    At(&'a ExecutableQuery,usize),
    Domain(&'a ExecutableQuery,usize,Vec<ExactRat>,usize),
    Scan(MixedScan<'a>),
    Tail(MixedScan<'a>),
}

enum MixedFrame<'a> {
    Not,
    Then(bool,MixedGoal<'a>),
    Leave(MixedGoal<'a>),
}

enum MixedStep<'a> {
    Answer(bool),
    Next(MixedGoal<'a>),
    Push(MixedGoal<'a>,MixedFrame<'a>),
    Bind(MixedGoal<'a>,ExactRat,MixedGoal<'a>),
}

spec fn mixed_wf(g:MixedGoal,t:IndexedTrace) -> bool {
    match g {
        MixedGoal::At(p,i)=>i<t.ts_spec().len() && lra_query_wf_spec(*p),
        MixedGoal::Domain(p,i,v,k)=>i<t.ts_spec().len() && lra_query_wf_spec(*p)
            && env_rat_wf(v@) && k<=v.len(),
        MixedGoal::Scan(s)|MixedGoal::Tail(s)=>mixed_scan_wf(s,t),
    }
}

spec fn mixed_eval(g:MixedGoal,t:IndexedTrace,e:Seq<real>) -> bool {
    match g {
        MixedGoal::At(p,i)=>mixed_truth(*p,t,i as int,e),
        MixedGoal::Domain(p,i,v,k)=>mixed_adom(*p,t,i as int,e,v@,k as int),
        MixedGoal::Scan(s)=>mixed_scan(s,t,e),
        MixedGoal::Tail(s)=>mixed_tail(s,t,e),
    }
}

// This is a termination measure, not a running-time estimate. Each
// child can be visited at most once per index or active-domain value.
spec fn mixed_mass(p:ExecutableQuery) -> nat
    decreases p,
{
    match p {
        ExecutableQuery::Neg(q)|ExecutableQuery::Prev(_,q)|ExecutableQuery::Next(_,q)=>mixed_mass(*q)+3,
        ExecutableQuery::Conj(q,r)|ExecutableQuery::Disj(q,r)=>mixed_mass(*q)+mixed_mass(*r)+4,
        ExecutableQuery::Adom(q)|ExecutableQuery::Once(_,q)|ExecutableQuery::Eventually(_,q)=>
            18446744073709551618nat*(mixed_mass(*q)+10),
        ExecutableQuery::Since(_,q,r)|ExecutableQuery::Until(_,q,r)=>
            18446744073709551618nat*(mixed_mass(*q)+mixed_mass(*r)+10),
        _=>1,
    }
}

spec fn mixed_remaining(s:MixedScan) -> nat {
    if !mixed_more(s) {0} else if s.past {(s.cursor-s.lo) as nat} else {(s.hi-s.cursor-1) as nat}
}

spec fn mixed_guard_mass(s:MixedScan) -> nat {
    match s.guard {Some(p)=>mixed_mass(*p),None=>0}
}

spec fn mixed_scan_unit(s:MixedScan) -> nat {
    mixed_guard_mass(s)+mixed_mass(*s.witness)+10
}

spec fn mixed_rank(g:MixedGoal) -> nat {
    match g {
        MixedGoal::At(p,_)=>mixed_mass(*p),
        MixedGoal::Domain(p,_,v,k)=>(v.len()-k) as nat*(mixed_mass(*p)+4)+1,
        MixedGoal::Scan(s)=>mixed_remaining(s)*mixed_scan_unit(s)+mixed_scan_unit(s),
        MixedGoal::Tail(s)=>mixed_remaining(s)*mixed_scan_unit(s)+mixed_guard_mass(s)+3,
    }
}

spec fn mixed_frame_rank(f:MixedFrame) -> nat {
    match f {MixedFrame::Not=>1,MixedFrame::Then(_,g)|MixedFrame::Leave(g)=>mixed_rank(g)+1}
}

spec fn mixed_frame_wf(f:MixedFrame,t:IndexedTrace) -> bool {
    match f {MixedFrame::Not=>true,MixedFrame::Then(_,g)|MixedFrame::Leave(g)=>mixed_wf(g,t)}
}

spec fn mixed_apply(f:MixedFrame,b:bool,t:IndexedTrace,e:Seq<real>) -> bool {
    match f {
        MixedFrame::Not=>!b,
        MixedFrame::Then(and,q)=>linear_combine(and,b,mixed_eval(q,t,e)),
        MixedFrame::Leave(q)=>b || mixed_eval(q,t,e.skip(1)),
    }
}

spec fn mixed_step_ok(old:MixedGoal,step:MixedStep,t:IndexedTrace,e:Seq<real>) -> bool {
    let b=mixed_eval(old,t,e);
    let r=mixed_rank(old);
    match step {
        MixedStep::Answer(v)=>v==b && r>0,
        MixedStep::Next(q)=>mixed_wf(q,t) && mixed_eval(q,t,e)==b && mixed_rank(q)<r,
        MixedStep::Push(q,f)=>mixed_wf(q,t) && mixed_frame_wf(f,t) && !(f is Leave)
            && mixed_apply(f,mixed_eval(q,t,e),t,e)==b && mixed_rank(q)+mixed_frame_rank(f)<r,
        MixedStep::Bind(q,x,rest)=>mixed_wf(q,t) && x.wf() && mixed_wf(rest,t)
            && (mixed_eval(q,t,seq![lra_rat_value(x.view_rat())]+e) || mixed_eval(rest,t,e))==b
            && mixed_rank(q)+mixed_rank(rest)+1<r,
    }
}

fn mixed_scan_step(s:MixedScan,Ghost(t):Ghost<IndexedTrace>,Ghost(e):Ghost<Seq<real>>) -> (out:MixedStep)
    requires mixed_scan_wf(s,t),
    ensures mixed_step_ok(MixedGoal::Scan(s),out,t,e),
{
    proof { lemma_mixed_step(s,t,e); }
    let rest=MixedGoal::Tail(s);
    if s.lo<=s.cursor && s.cursor<s.hi {
        MixedStep::Push(MixedGoal::At(s.witness,s.cursor),MixedFrame::Then(false,rest))
    } else {
        MixedStep::Next(rest)
    }
}

fn mixed_tail_step(s:MixedScan,Ghost(t):Ghost<IndexedTrace>,Ghost(e):Ghost<Seq<real>>) -> (out:MixedStep)
    requires mixed_scan_wf(s,t),t.wf_spec(),
    ensures mixed_step_ok(MixedGoal::Tail(s),out,t,e),
{
    let next=if s.past {
        if s.cursor<=s.lo {return MixedStep::Answer(false);}
        s.cursor-1
    } else {
        if s.cursor+1>=s.hi {return MixedStep::Answer(false);}
        s.cursor+1
    };
    let n=MixedScan{cursor:next,..s};
    proof {
        assert(n==mixed_shift(s));
        let m=mixed_remaining(n);
        let u=mixed_scan_unit(n);
        assert(mixed_remaining(s)==m+1 && mixed_scan_unit(s)==u);
        assert((m+1)*u==m*u+u) by (nonlinear_arith);
    }
    let rest=MixedGoal::Scan(n);
    match s.guard {
        Some(p)=>MixedStep::Push(MixedGoal::At(p,s.cursor),MixedFrame::Then(true,rest)),
        None=>MixedStep::Next(rest),
    }
}

fn mixed_domain_step(p:&ExecutableQuery,i:usize,v:Vec<ExactRat>,k:usize,Ghost(t):Ghost<IndexedTrace>,Ghost(e):Ghost<Seq<real>>)
    -> (out:MixedStep<'_>)
    requires mixed_wf(MixedGoal::Domain(p,i,v,k),t),
    ensures mixed_step_ok(MixedGoal::Domain(p,i,v,k),out,t,e),
{
    if k==v.len() {return MixedStep::Answer(false);}
    proof {
        lemma_mixed_adom_step(*p,t,i as int,e,v@,k as int);
        let m=mixed_mass(*p);
        let n=(v.len()-k-1) as nat;
        assert((n+1)*(m+4)==n*(m+4)+m+4) by (nonlinear_arith);
    }
    let x=v[k].clone_rat();
    MixedStep::Bind(MixedGoal::At(p,i),x,MixedGoal::Domain(p,i,v,k+1))
}

proof fn lemma_mixed_bound(n:nat,m:nat)
    requires n<=usize::MAX as nat, m>=1,
    ensures n*m+m < 18446744073709551618nat*m,
{
    assert(n<=18446744073709551615nat);
    assert(n*m+m < 18446744073709551618nat*m) by (nonlinear_arith)
        requires n<=18446744073709551615nat, m>=1;
}

#[verifier::spinoff_prover]
fn mixed_open_window<'a>(node:&'a ExecutableQuery,t:&IndexedTrace,i:usize,Ghost(e):Ghost<Seq<real>>)
    -> (out:MixedStep<'a>)
    requires mixed_wf(MixedGoal::At(node,i),*t),t.wf_spec(),
        node is Since || node is Until || node is Once || node is Eventually,
    ensures mixed_step_ok(MixedGoal::At(node,i),out,*t,e),
{
    let (past,iv,guard,witness)=match node {
        ExecutableQuery::Since(w,p,q)=>(true,w,Some(&**p),&**q),
        ExecutableQuery::Until(w,p,q)=>(false,w,Some(&**p),&**q),
        ExecutableQuery::Once(w,q)=>(true,w,None,&**q),
        ExecutableQuery::Eventually(w,q)=>(false,w,None,&**q),
        _=>unreachable!(),
    };
    let r=if past {crate::ast_macros::verified_past_window_range(t.ts(),iv,i)}
        else {crate::ast_macros::verified_future_window_range(t.ts(),iv,i)};
    let s=MixedScan{past,lo:r.start,hi:r.end,cursor:i,guard,witness};
    proof {
        assert(mixed_window_source(*node,s,*iv));
        assert(mixed_scan_wf(s,*t));
        assert(mixed_exact_window(s,*t,*iv));
        lemma_mixed_window(*node,s,*t,*iv,e);
        lemma_mixed_bound(mixed_remaining(s),mixed_scan_unit(s));
    }
    MixedStep::Next(MixedGoal::Scan(s))
}

fn mixed_neighbor<'a>(node:&'a ExecutableQuery,t:&IndexedTrace,i:usize,Ghost(e):Ghost<Seq<real>>)
    -> (out:MixedStep<'a>)
    requires mixed_wf(MixedGoal::At(node,i),*t),t.wf_spec(),node is Prev || node is Next,
    ensures mixed_step_ok(MixedGoal::At(node,i),out,*t,e),
{
    let ts=t.ts();
    let (iv,p,j,past)=match node {
        ExecutableQuery::Prev(iv,p)=>{
            if i==0 {return MixedStep::Answer(false);}
            (iv,p,i-1,true)
        },
        ExecutableQuery::Next(iv,p)=>{
            if i+1>=ts.len() {return MixedStep::Answer(false);}
            (iv,p,i+1,false)
        },
        _=>unreachable!(),
    };
    let dt=if past {ts[i].sub(&ts[j])} else {ts[j].sub(&ts[i])};
    proof {
        let x=if past {ts@[i as int].view_rat()} else {ts@[j as int].view_rat()};
        let y=if past {ts@[j as int].view_rat()} else {ts@[i as int].view_rat()};
        crate::locality::lemma_time_shift(x,y);
        crate::locality::lemma_real_fraction_order(dt.view_rat(),crate::num::rat_sub(x,y));
        crate::locality::lemma_real_fraction_order(iv.left.view_rat(),dt.view_rat());
        if let RightBound::Finite(q)=&iv.right {
            crate::locality::lemma_real_fraction_order(dt.view_rat(),q.view_rat());
        }
        assert(iv.contains_rat_spec(dt.view_rat())==crate::ast_macros::time_window_member(ts@,*iv,i as int,j as int,past));
    }
    if iv.contains(&dt) {MixedStep::Next(MixedGoal::At(&**p,j))}
    else {MixedStep::Answer(false)}
}

spec fn mixed_callback<'a,F:Fn(&'a QueryPlan,usize)->QFLinearFormula>(instantiate:F,t:IndexedTrace) -> bool {
    &&& forall|p:&'a QueryPlan,i:usize| i<t.ts_spec().len() && lra_eval_tree_wf(lra_affine_eval_tree(*p))
        ==> #[trigger] call_requires(instantiate,(p,i))
    &&& forall|p:&'a QueryPlan,i:usize,f:QFLinearFormula| i<t.ts_spec().len()
        && lra_eval_tree_wf(lra_affine_eval_tree(*p)) && #[trigger] call_ensures(instantiate,(p,i),f)
        ==> lra_instantiated(*p,f,t,i as int)
}

#[verifier::spinoff_prover]
fn mixed_affine<'a,F:Fn(&'a QueryPlan,usize)->QFLinearFormula>(p:&'a QueryPlan,_t:&IndexedTrace,i:usize,
    env:&[ExactRat],instantiate:&F)
    -> (out:bool)
    requires i<_t.ts_spec().len(),lra_eval_tree_wf(lra_affine_eval_tree(*p)),
        env_rat_wf(env@),mixed_callback(*instantiate,*_t),
    ensures out==lra_instantiate_eval(*p,*_t,i as int,core_lra_real_env(env@)),
{
    if let QueryPlan::Project(body)=p {
        let q=instantiate(&**body,i);
        let b=linear_matrix_decide(LinearInput::Projected(&q),env);
        proof {
            let e=core_lra_real_env(env@);
            assert(lra_instantiated(**body,q,*_t,i as int));
            assert forall|z:real| #![trigger Seq::<real>::empty().push(z)]
                linear_eval(LinearInput::Projected(&q),e,z)==lra_instantiate_eval(**body,*_t,i as int,seq![z]+e) by {
                assert(lra_qf_eval(q,seq![z]+e)==lra_instantiate_eval(**body,*_t,i as int,seq![z]+e));
            }
            if lra_instantiate_eval(*p,*_t,i as int,e) {
                let z=choose|z:real| #![trigger Seq::<real>::empty().push(z)] lra_instantiate_eval(**body,*_t,i as int,seq![z]+e);
                assert(linear_eval(LinearInput::Projected(&q),e,z));
            }
            if b {
                let z=choose|z:real| linear_eval(LinearInput::Projected(&q),e,z);
                assert(lra_instantiate_eval(**body,*_t,i as int,seq![z]+e));
            }
        }
        b
    } else {
        let q=instantiate(p,i);
        assert(lra_instantiated(*p,q,*_t,i as int));
        dual_closed_eval(&q,env)
    }
}

#[verifier::spinoff_prover]
fn mixed_visit<'a,F:Fn(&'a QueryPlan,usize)->QFLinearFormula>(node:&'a ExecutableQuery,t:&IndexedTrace,
    i:usize,env:&[ExactRat],instantiate:&F) -> (out:MixedStep<'a>)
    requires mixed_wf(MixedGoal::At(node,i),*t),t.wf_spec(),env_rat_wf(env@),mixed_callback(*instantiate,*t),
    ensures mixed_step_ok(MixedGoal::At(node,i),out,*t,core_lra_real_env(env@)),
{
    let ghost e=core_lra_real_env(env@);
    let step=match node {
        ExecutableQuery::Affine(p)=>MixedStep::Answer(mixed_affine(p,t,i,env,instantiate)),
        ExecutableQuery::Parametric(m)=>{
            let v=linear_matrix_decide(LinearInput::Matrix(m),env);
            proof {
                if v {
                    let z=choose|z:real| linear_eval(LinearInput::Matrix(m),e,z);
                    assert(lra_real_matrix(*m,e,z));
                }
                if exists|z:real| lra_real_matrix(*m,e,z) {
                    let z=choose|z:real| lra_real_matrix(*m,e,z);
                    assert(linear_eval(LinearInput::Matrix(m),e,z));
                }
            }
            MixedStep::Answer(v)
        },
        ExecutableQuery::Neg(p)=>MixedStep::Push(MixedGoal::At(&**p,i),MixedFrame::Not),
        ExecutableQuery::Conj(p,q)|ExecutableQuery::Disj(p,q)=>{
            let and=matches!(node,ExecutableQuery::Conj(_,_));
            MixedStep::Push(MixedGoal::At(&**p,i),MixedFrame::Then(and,MixedGoal::At(&**q,i)))
        },
        ExecutableQuery::Adom(p)=>{
            let v=mixed_values(t);
            proof {
                lemma_mixed_adom(**p,*t,i as int,e,v@);
                lemma_mixed_bound(v.len() as nat,mixed_mass(**p)+10);
                assert(v.len()*(mixed_mass(**p)+4)+1<18446744073709551618nat*(mixed_mass(**p)+10))
                    by (nonlinear_arith) requires v.len()<=18446744073709551615nat;
            }
            MixedStep::Next(MixedGoal::Domain(&**p,i,v,0))
        },
        ExecutableQuery::Prev(_,_)|ExecutableQuery::Next(_,_)=>mixed_neighbor(node,t,i,Ghost(e)),
        _=>mixed_open_window(node,t,i,Ghost(e)),
    };
    step
}

spec fn mixed_unbind(f:MixedFrame,e:Seq<real>) -> Seq<real> {
    if f is Leave {e.skip(1)} else {e}
}

spec fn mixed_stack_wf(s:Seq<MixedFrame>,t:IndexedTrace,e:Seq<real>) -> bool
    decreases s.len(),
{
    s.len()==0 || (mixed_frame_wf(s.last(),t)
        && (s.last() is Leave ==> e.len()>0)
        && mixed_stack_wf(s.drop_last(),t,mixed_unbind(s.last(),e)))
}

spec fn mixed_stack_mass(s:Seq<MixedFrame>) -> nat
    decreases s.len(),
{
    if s.len()==0 {0} else {mixed_stack_mass(s.drop_last())+mixed_frame_rank(s.last())}
}

spec fn mixed_cont(s:Seq<MixedFrame>,t:IndexedTrace,e:Seq<real>,b:bool) -> bool
    decreases s.len(),
{
    if s.len()==0 {b} else {
        mixed_cont(s.drop_last(),t,mixed_unbind(s.last(),e),mixed_apply(s.last(),b,t,e))
    }
}

proof fn lemma_mixed_push(s:Seq<MixedFrame>,f:MixedFrame,t:IndexedTrace,e:Seq<real>)
    ensures
        mixed_stack_mass(s.push(f))==mixed_stack_mass(s)+mixed_frame_rank(f),
        mixed_stack_wf(s.push(f),t,e)==(mixed_frame_wf(f,t) && (f is Leave ==> e.len()>0)
            && mixed_stack_wf(s,t,mixed_unbind(f,e))),
        forall|v:bool| #[trigger] mixed_cont(s.push(f),t,e,v)==
            mixed_cont(s,t,mixed_unbind(f,e),mixed_apply(f,v,t,e)),
{
    assert(s.push(f).last()==f);
    assert(s.push(f).drop_last() =~= s);
}

fn mixed_enter(env:&mut Vec<ExactRat>,x:ExactRat)
    requires env_rat_wf(old(env)@),x.wf(),
    ensures
        env_rat_wf(final(env)@),final(env).len()>0,
        core_lra_real_env(final(env)@) =~= seq![lra_rat_value(x.view_rat())]+core_lra_real_env(old(env)@),
        core_lra_real_env(final(env)@).skip(1) =~= core_lra_real_env(old(env)@),
{
    let ghost prior=env@;
    env.insert(0,x);
    assert(env@[0]==x);
    assert forall|k:int| 0<=k<env@.len() implies (#[trigger] env@[k]).wf() by {
        if k>0 {assert(env@[k]==prior[k-1]);}
    }
    assert(core_lra_real_env(env@) =~= seq![lra_rat_value(x.view_rat())]+core_lra_real_env(prior)) by {
        assert forall|k:int| 0<k<env@.len() implies #[trigger] env@[k]==prior[k-1] by {}
    }
}

fn mixed_leave(env:&mut Vec<ExactRat>)
    requires env_rat_wf(old(env)@),old(env)@.len()>0,
    ensures env_rat_wf(final(env)@),core_lra_real_env(final(env)@) =~= core_lra_real_env(old(env)@).skip(1),
{
    let ghost prior=env@;
    env.remove(0);
    assert forall|k:int| 0<=k<env@.len() implies (#[trigger] env@[k]).wf() by {
        assert(env@[k]==prior[k+1]);
    }
    assert forall|k:int| 0<=k<env@.len() implies #[trigger] env@[k]==prior[k+1] by {}
}

spec fn mixed_current(next:Option<MixedGoal>,t:IndexedTrace,e:Seq<real>,value:bool) -> bool {
    match next {Some(g)=>mixed_eval(g,t,e),None=>value}
}

#[verifier::spinoff_prover]
fn mixed_dispatch<'a,F:Fn(&'a QueryPlan,usize)->QFLinearFormula>(goal:MixedGoal<'a>,t:&IndexedTrace,
    env:&[ExactRat],instantiate:&F) -> (out:MixedStep<'a>)
    requires t.wf_spec(),mixed_wf(goal,*t),env_rat_wf(env@),mixed_callback(*instantiate,*t),
    ensures mixed_step_ok(goal,out,*t,core_lra_real_env(env@)),
{
    let ghost e=core_lra_real_env(env@);
    match goal {
        MixedGoal::At(node,i)=>mixed_visit(node,t,i,env,instantiate),
        MixedGoal::Scan(s)=>mixed_scan_step(s,Ghost(*t),Ghost(e)),
        MixedGoal::Tail(s)=>mixed_tail_step(s,Ghost(*t),Ghost(e)),
        MixedGoal::Domain(p,i,v,k)=>mixed_domain_step(p,i,v,k,Ghost(*t),Ghost(e)),
    }
}

// One heap stack for the mixed Boolean and temporal language. The only
// backend-specific operation is instantiation of an affine subquery.
#[verifier::spinoff_prover]
fn mixed_execute<'a,F:Fn(&'a QueryPlan,usize)->QFLinearFormula>(root:&'a ExecutableQuery,t:&IndexedTrace,
    i:usize,mut env:Vec<ExactRat>,instantiate:F,Ghost(initial):Ghost<Seq<real>>) -> (out:bool)
    requires t.wf_spec(),i<t.ts_spec().len(),lra_query_wf_spec(*root),
        env_rat_wf(env@),initial==core_lra_real_env(env@),mixed_callback(instantiate,*t),
    ensures out==mixed_truth(*root,*t,i as int,initial),
{
    let mut stack:Vec<MixedFrame> = Vec::new();
    let mut next=Some(MixedGoal::At(root,i));
    let mut value=false;
    let ghost expected=mixed_truth(*root,*t,i as int,initial);
    loop
        invariant
            t.wf_spec(),env_rat_wf(env@),mixed_callback(instantiate,*t),
            expected==mixed_truth(*root,*t,i as int,initial),
            mixed_stack_wf(stack@,*t,core_lra_real_env(env@)),
            next.is_some() ==> mixed_wf(next.unwrap(),*t),
            mixed_cont(stack@,*t,core_lra_real_env(env@),
                mixed_current(next,*t,core_lra_real_env(env@),value))==expected,
        decreases mixed_stack_mass(stack@)+match next {Some(g)=>mixed_rank(g),None=>0nat},
    {
        let ghost prior=stack@;
        let ghost e=core_lra_real_env(env@);
        if let Some(goal)=next {
            let step=mixed_dispatch(goal,t,env.as_slice(),&instantiate);
            proof {assert(mixed_step_ok(goal,step,*t,e));}
            match step {
                MixedStep::Answer(v)=>{next=None;value=v;},
                MixedStep::Next(q)=>next=Some(q),
                MixedStep::Push(q,f)=>{
                    proof {lemma_mixed_push(prior,f,*t,e);}
                    stack.push(f);
                    next=Some(q);
                },
                MixedStep::Bind(q,x,rest)=>{
                    mixed_enter(&mut env,x);
                    let f=MixedFrame::Leave(rest);
                    proof {lemma_mixed_push(prior,f,*t,core_lra_real_env(env@));}
                    stack.push(f);
                    next=Some(q);
                },
            }
        } else {
            if stack.len()==0 {return value;}
            let f=stack.pop().unwrap();
            proof {assert(prior =~= stack@.push(f)); lemma_mixed_push(stack@,f,*t,e);}
            match f {
                MixedFrame::Not=>value=!value,
                MixedFrame::Then(and,q)=>if value==and {next=Some(q);},
                MixedFrame::Leave(rest)=>{
                    mixed_leave(&mut env);
                    if !value {next=Some(rest);}
                },
            }
        }
    }
}

fn mixed_program<'a,F:Fn(&'a QueryPlan,usize)->QFLinearFormula>(root:&'a ExecutableQuery,t:&IndexedTrace,
    i:usize,env:&[ExactRat],instantiate:F) -> (out:bool)
    requires t.wf_spec(),i<t.ts_spec().len(),lra_query_wf_spec(*root),env_rat_wf(env@),mixed_callback(instantiate,*t),
    ensures out==mixed_truth(*root,*t,i as int,core_lra_real_env(env@)),
{
    let mut values=Vec::with_capacity(env.len());
    let mut k=0;
    while k<env.len()
        invariant k<=env.len(),values@ =~= env@.take(k as int),
        decreases env.len()-k,
    {
        values.push(env[k].clone_rat());
        k+=1;
        assert(values@ =~= env@.take(k as int));
    }
    assert(values@ =~= env@);
    mixed_execute(root,t,i,values,instantiate,Ghost(core_lra_real_env(env@)))
}

proof fn lemma_lra_window_unique(
    ts:Seq<ExactRat>,i:int,past:ExactRat,future:ExactRat,lo:int,hi:int,other_lo:int,other_hi:int,
)
    requires
        window_bounds(ts,i,past,future,lo,hi),
        window_bounds(ts,i,past,future,other_lo,other_hi),
    ensures lo==other_lo,hi==other_hi,
{
    use crate::num::{rat_add,rat_le,rat_lt,rat_sub};
    if lo<other_lo {
        let bound=rat_sub(ts[i].view_rat(),past.view_rat());
        assert(rat_le(bound,ts[lo].view_rat()));
        assert(rat_lt(ts[lo].view_rat(),bound));
    }
    if other_lo<lo {
        let bound=rat_sub(ts[i].view_rat(),past.view_rat());
        assert(rat_le(bound,ts[other_lo].view_rat()));
        assert(rat_lt(ts[other_lo].view_rat(),bound));
    }
    if hi<other_hi {
        let bound=rat_add(ts[i].view_rat(),future.view_rat());
        assert(rat_le(ts[hi].view_rat(),bound));
        assert(rat_lt(bound,ts[hi].view_rat()));
    }
    if other_hi<hi {
        let bound=rat_add(ts[i].view_rat(),future.view_rat());
        assert(rat_le(ts[other_hi].view_rat(),bound));
        assert(rat_lt(bound,ts[other_hi].view_rat()));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_lra_eval_plan_window(
    plan:CTRAPlan,trace:IndexedTrace,window:IndexedTrace,anchor:usize,local:usize,env:Seq<ExactRat>,
)
    requires
        trace.wf_spec(), window.wf_spec(), local<window.ts_spec().len(),
        window_bounds(trace.ts_spec(),anchor as int,plan.past_spec(),plan.future_spec(),
            anchor as int-local as int, anchor as int-local as int+window.ts_spec().len() as int),
        window.ts_spec()==trace.ts_spec().subrange(anchor as int-local as int,anchor as int-local as int+window.ts_spec().len() as int),
        window.snapshots_spec()==trace.snapshots_spec().subrange(anchor as int-local as int,anchor as int-local as int+window.ts_spec().len() as int),
        window.base_idx_spec() as int == trace.base_idx_spec() as int+anchor as int-local as int,
    ensures
        eval_plan_spec(plan,trace,anchor,env)
            ==mixed_truth(plan.body_spec(),window,local as int,core_lra_real_env(env)),
{
    let lo=anchor as int-local as int;
    let hi=lo+window.ts_spec().len() as int;
    let f=lra_query_eval_tree(plan.body_spec());
    let e=core_lra_real_env(env);
    lemma_lra_tree_rebase(f,trace,window,anchor as int,lo,hi,e);
    if mixed_truth(plan.body_spec(),window,local as int,e) {
        assert(lra_eval_tree(f,trace,anchor as int,e,lo,hi));
        assert(eval_plan_spec(plan,trace,anchor,env));
    }
    if eval_plan_spec(plan,trace,anchor,env) {
        let (lo2,hi2)=choose|a:int,b:int|
            #[trigger] window_bounds(trace.ts_spec(),anchor as int,plan.past_spec(),plan.future_spec(),a,b)
            && b<=trace.snapshots_spec().len() && lra_eval_tree(f,trace,anchor as int,e,a,b);
        lemma_lra_window_unique(trace.ts_spec(),anchor as int,plan.past_spec(),plan.future_spec(),lo,hi,lo2,hi2);
        assert(lra_eval_tree(f,trace,anchor as int,e,lo,hi));
    }
}

spec fn lra_verified_project_ref<E:Fn(QFLinearFormula)->QFLinearFormula>(eliminate:&E) -> bool {
    lra_verified_project(*eliminate)
}

#[verifier::spinoff_prover]
fn eval_lra_program_checked<E:Fn(QFLinearFormula)->QFLinearFormula>(
    body:&ExecutableQuery,t:&IndexedTrace,i:usize,env:&[ExactRat],eliminate:&E,
) -> (out:bool)
    requires
        t.wf_spec(),i<t.ts_spec().len(),lra_query_wf_spec(*body),env_rat_wf(env@),lra_verified_project(*eliminate),
    ensures out==mixed_truth(*body,*t,i as int,core_lra_real_env(env@)),
{
    let instantiate=|p:&QueryPlan,j:usize| -> (f:QFLinearFormula)
        requires j<t.ts_spec().len(),lra_eval_tree_wf(lra_affine_eval_tree(*p)),t.wf_spec(),lra_verified_project_ref(eliminate),
        ensures lra_instantiated(*p,f,*t,j as int),
    {
        instantiate_lra_checked(p,t,j,eliminate)
    };
    proof {
        assert forall|p:&QueryPlan,j:usize| j<t.ts_spec().len() && lra_eval_tree_wf(lra_affine_eval_tree(*p))
            implies #[trigger] call_requires(instantiate,(p,j)) by {}
        assert forall|p:&QueryPlan,j:usize,f:QFLinearFormula| j<t.ts_spec().len()
            && lra_eval_tree_wf(lra_affine_eval_tree(*p)) && #[trigger] call_ensures(instantiate,(p,j),f)
            implies lra_instantiated(*p,f,*t,j as int) by {}
    }
    mixed_program(body,t,i,env,instantiate)
}

#[verifier::spinoff_prover]
fn try_eval_plan_checked<E:Fn(QFLinearFormula)->QFLinearFormula>(
    plan:&CTRAPlan,trace:&IndexedTrace,anchor:usize,env:&[ExactRat],eliminate:&E,
) -> (res:Result<bool,NraEvalError>)
    requires lra_verified_project(*eliminate),
    ensures
        (plan.wf()
            && trace.wf_spec()
            && anchor < trace.ts_spec().len()
            && trace.base_idx_spec() + trace.ts_spec().len() <= usize::MAX
            && env_rat_wf(env@)
            && (env@.len() as nat) >= lra_query_min_env_spec(plan.body_spec()))
            ==> res == Ok(eval_plan_spec(*plan, *trace, anchor, env@)),
        (plan.wf()
            && trace.wf_spec()
            && anchor < trace.ts_spec().len()
            && trace.base_idx_spec() + trace.ts_spec().len() <= usize::MAX
            && env_rat_wf(env@)
            && (env@.len() as nat) < lra_query_min_env_spec(plan.body_spec()))
            ==> res == Err(NraEvalError::MalformedEnv),
{
    let (window,local)=prepare_lra_plan_eval(plan,trace,anchor,env)?;
    let out=eval_lra_program_checked(&plan.body,&window,local,env,eliminate);
    proof { lemma_lra_eval_plan_window(*plan,*trace,window,anchor,local,env@); }
    Ok(out)
}

proof fn lemma_lra_project_callable()
    ensures lra_verified_project(proj_eliminate),
{
    assert forall|f:QFLinearFormula| lra_qf_wf(f) implies #[trigger] call_requires(proj_eliminate,(f,)) by {}
    assert forall|f:QFLinearFormula,out:QFLinearFormula|
        lra_qf_wf(f) && #[trigger] call_ensures(proj_eliminate,(f,),out) implies lra_projection_refines(f,out) by {}
}

fn eval_program(
    body:&ExecutableQuery,t:&IndexedTrace,i:usize,env:&[ExactRat],
) -> (out:bool)
    requires t.wf_spec(),i<t.ts_spec().len(),lra_query_wf_spec(*body),env_rat_wf(env@),
    ensures out==mixed_truth(*body,*t,i as int,core_lra_real_env(env@)),
{
    proof { lemma_lra_project_callable(); }
    eval_lra_program_checked(body,t,i,env,&proj_eliminate)
}

} // verus!

/// Evaluate a certified [`CTRAPlan`] at every anchor `0..trace.ts().len()` in one pass,
/// validating `trace.is_wf()`, `env` well-formedness, `plan.is_wf()`, and `env.len()` once at entry
/// and matching per-anchor [`try_eval_plan`] without repeating $O(n)$ full-trace validation per step.
pub fn try_eval_plan_trace(
    plan: &CTRAPlan,
    trace: &IndexedTrace,
    env: &[ExactRat],
) -> Result<Vec<bool>, NraEvalError> {
    if !trace.is_wf() {
        return Err(NraEvalError::MalformedTrace);
    }
    if !lra_eval_env_wf(env) {
        return Err(NraEvalError::MalformedEnv);
    }
    if !plan.is_wf() {
        return Err(NraEvalError::InvalidPlan);
    }
    if !crate::lra_rqc_philly::lra_arity_fits(&plan.body, env.len()) {
        return Err(NraEvalError::MalformedEnv);
    }
    let mut out = Vec::with_capacity(trace.ts().len());
    for anchor in 0..trace.ts().len() {
        let (window, local_idx) = trace.slice_trace(anchor, &plan.past, &plan.future);
        out.push(eval_program(&plan.body, &window, local_idx, env));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trace::Snapshot;

    #[test]
    fn internal_try_eval_plan_trace_rejects_malformed_trace_env_and_plan() {
        let valid_tr =
            IndexedTrace::try_new(vec![ExactRat::zero()], vec![Snapshot::new()], 0).unwrap();
        let malformed_tr = IndexedTrace {
            range: None,
            ts: vec![ExactRat::Small { num: 1, den: 0 }],
            snapshots: vec![Snapshot::new()],
            base_idx: 0,
        };
        let valid_plan = compile_lra(&CoreFormula::Tp(0)).unwrap();
        assert_eq!(
            try_eval_plan_trace(&valid_plan, &malformed_tr, &[ExactRat::zero()]),
            Err(NraEvalError::MalformedTrace)
        );
        assert_eq!(
            try_eval_plan_trace(&valid_plan, &valid_tr, &[ExactRat::Small { num: 1, den: 0 }]),
            Err(NraEvalError::MalformedEnv)
        );
        assert_eq!(
            try_eval_plan_trace(&valid_plan, &valid_tr, &[]),
            Err(NraEvalError::MalformedEnv)
        );
        let tampered = CTRAPlan {
            body: ExecutableQuery::Affine(QueryPlan::Atom(ConstAffineAtom {
                op: CmpOp::Eq,
                lhs: ConstAffineExpr::Const(ExactRat::Small { num: 1, den: 0 }),
                rhs: ConstAffineExpr::Const(ExactRat::zero()),
            })),
            past: ExactRat::zero(),
            future: ExactRat::zero(),
        };
        assert_eq!(
            try_eval_plan_trace(&tampered, &valid_tr, &[]),
            Err(NraEvalError::InvalidPlan)
        );
    }
}
