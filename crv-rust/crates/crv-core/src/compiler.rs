//! Trace-independent RQC compiler (`compile_lra`) and runtime evaluator (`eval_plan`).
//!
//! Extracted 1-to-1 from `crv-lean/CrvBlock3/{SymbolicNested,CompilerChecks,
//! CompiledRuntime,ParametricAtoms,ParametricMatrix,CompilerSoundness}.lean`.

use std::fmt;

use vstd::prelude::*;

use crate::formula::{ArithAtom, CoreFormula, Poly, VarId, var_req_at_depth};
use crate::interval::{Interval, RightBound};
use crate::num::ExactRat;
use crate::rqc::{BoolLRA, CmpOp, LinearAtom1D, RqcTierUsed, tiered_decide_1};
use crate::trace::{IndexedTrace, exact_rat_is_wf};

/// Executable constant-coefficient affine expression over `VarId` (`ConstAffineExpr`).
pub enum ConstAffineExpr {
    Const(ExactRat),
    Var(VarId),
    Add(Box<ConstAffineExpr>, Box<ConstAffineExpr>),
    Sub(Box<ConstAffineExpr>, Box<ConstAffineExpr>),
    Smul(ExactRat, Box<ConstAffineExpr>),
}

impl Drop for ConstAffineExpr {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &ConstAffineExpr) -> bool {
            matches!(n, ConstAffineExpr::Const(_) | ConstAffineExpr::Var(_))
        }
        #[inline]
        fn all_children_leaves(n: &ConstAffineExpr) -> bool {
            match n {
                ConstAffineExpr::Const(_) | ConstAffineExpr::Var(_) => true,
                ConstAffineExpr::Add(a, b) | ConstAffineExpr::Sub(a, b) => is_leaf(a) && is_leaf(b),
                ConstAffineExpr::Smul(_, a) => is_leaf(a),
            }
        }
        #[inline]
        fn drain(n: &mut ConstAffineExpr, stack: &mut Vec<ConstAffineExpr>) {
            match n {
                ConstAffineExpr::Const(_) | ConstAffineExpr::Var(_) => {}
                ConstAffineExpr::Add(a, b) | ConstAffineExpr::Sub(a, b) => {
                    if !is_leaf(b) {
                        stack.push(std::mem::replace(b.as_mut(), ConstAffineExpr::Var(0)));
                    }
                    if !is_leaf(a) {
                        stack.push(std::mem::replace(a.as_mut(), ConstAffineExpr::Var(0)));
                    }
                }
                ConstAffineExpr::Smul(_, a) => {
                    if !is_leaf(a) {
                        stack.push(std::mem::replace(a.as_mut(), ConstAffineExpr::Var(0)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<ConstAffineExpr> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for ConstAffineExpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a ConstAffineExpr),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    ConstAffineExpr::Const(q) => f.debug_tuple("Const").field(q).finish()?,
                    ConstAffineExpr::Var(v) => f.debug_tuple("Var").field(v).finish()?,
                    ConstAffineExpr::Add(a, b) => {
                        f.write_str("Add(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(b));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(a));
                    }
                    ConstAffineExpr::Sub(a, b) => {
                        f.write_str("Sub(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(b));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(a));
                    }
                    ConstAffineExpr::Smul(q, a) => {
                        write!(f, "Smul({q:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(a));
                    }
                },
            }
        }
        Ok(())
    }
}

impl Clone for ConstAffineExpr {
    fn clone(&self) -> Self {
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
                    ConstAffineExpr::Var(v) => vals.push(ConstAffineExpr::Var(*v)),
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
                    vals.push(ConstAffineExpr::Add(Box::new(a), Box::new(b)));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(ConstAffineExpr::Sub(Box::new(a), Box::new(b)));
                }
                Op::ExitSmul(q) => {
                    let a = vals.pop().unwrap();
                    vals.push(ConstAffineExpr::Smul(q, Box::new(a)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for ConstAffineExpr {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (ConstAffineExpr::Const(a), ConstAffineExpr::Const(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (ConstAffineExpr::Var(a), ConstAffineExpr::Var(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (ConstAffineExpr::Add(a1, b1), ConstAffineExpr::Add(a2, b2))
                | (ConstAffineExpr::Sub(a1, b1), ConstAffineExpr::Sub(a2, b2)) => {
                    stack.push((b1, b2));
                    stack.push((a1, a2));
                }
                (ConstAffineExpr::Smul(q1, a1), ConstAffineExpr::Smul(q2, a2)) => {
                    if q1 != q2 {
                        return false;
                    }
                    stack.push((a1, a2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for ConstAffineExpr {}

impl ConstAffineExpr {
    pub fn all_rats_wf(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                ConstAffineExpr::Const(c) => {
                    if !exact_rat_is_wf(c) {
                        return false;
                    }
                }
                ConstAffineExpr::Var(_) => {}
                ConstAffineExpr::Add(a, b) | ConstAffineExpr::Sub(a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
                ConstAffineExpr::Smul(c, a) => {
                    if !exact_rat_is_wf(c) {
                        return false;
                    }
                    stack.push(a);
                }
            }
        }
        true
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

    /// Split variable `0` out as `(coeff_of_0, rest_shifted_down)` (`QFLinearFormula.split`).
    /// Returns `None` if any rational constant in `self` is malformed (`den <= 0`).
    pub fn split_zero(&self) -> Option<(ExactRat, ConstAffineExpr)> {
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

    pub fn try_linearize(&self, outer_env: &[ExactRat]) -> Option<LinearAtom1D> {
        if !outer_env.iter().all(exact_rat_is_wf) || outer_env.len() < self.min_outer_env_len() {
            return None;
        }
        let (ax, rx) = self.lhs.split_zero()?;
        let (ay, ry) = self.rhs.split_zero()?;
        let ry_val = ry.try_eval_rat(outer_env)?;
        let rx_val = rx.try_eval_rat(outer_env)?;
        Some(LinearAtom1D {
            a: ax.sub(&ay),
            b: ry_val.sub(&rx_val),
            op: self.op,
        })
    }

    pub fn linearize(&self, outer_env: &[ExactRat]) -> Option<LinearAtom1D> {
        self.try_linearize(outer_env)
    }
}

/// Quantifier-free linear Boolean formula (`QFLinearFormula`).
pub enum QFLinearFormula {
    Atom(ConstAffineAtom),
    Neg(Box<QFLinearFormula>),
    Conj(Box<QFLinearFormula>, Box<QFLinearFormula>),
    Disj(Box<QFLinearFormula>, Box<QFLinearFormula>),
}

fn trivial_qf_linear_leaf() -> QFLinearFormula {
    QFLinearFormula::Atom(ConstAffineAtom {
        op: CmpOp::Eq,
        lhs: ConstAffineExpr::Var(0),
        rhs: ConstAffineExpr::Var(0),
    })
}

impl Drop for QFLinearFormula {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &QFLinearFormula) -> bool {
            matches!(n, QFLinearFormula::Atom(_))
        }
        #[inline]
        fn all_children_leaves(n: &QFLinearFormula) -> bool {
            match n {
                QFLinearFormula::Atom(_) => true,
                QFLinearFormula::Neg(p) => is_leaf(p),
                QFLinearFormula::Conj(p, q) | QFLinearFormula::Disj(p, q) => is_leaf(p) && is_leaf(q),
            }
        }
        #[inline]
        fn drain(n: &mut QFLinearFormula, stack: &mut Vec<QFLinearFormula>) {
            match n {
                QFLinearFormula::Atom(_) => {}
                QFLinearFormula::Neg(p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_qf_linear_leaf()));
                    }
                }
                QFLinearFormula::Conj(p, q) | QFLinearFormula::Disj(p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), trivial_qf_linear_leaf()));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_qf_linear_leaf()));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<QFLinearFormula> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for QFLinearFormula {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a QFLinearFormula),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    QFLinearFormula::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    QFLinearFormula::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    QFLinearFormula::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    QFLinearFormula::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                },
            }
        }
        Ok(())
    }
}

impl Clone for QFLinearFormula {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a QFLinearFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QFLinearFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QFLinearFormula::Atom(a) => vals.push(QFLinearFormula::Atom(a.clone())),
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
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for QFLinearFormula {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (QFLinearFormula::Atom(a), QFLinearFormula::Atom(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (QFLinearFormula::Neg(p1), QFLinearFormula::Neg(p2)) => stack.push((p1, p2)),
                (QFLinearFormula::Conj(p1, q1), QFLinearFormula::Conj(p2, q2))
                | (QFLinearFormula::Disj(p1, q1), QFLinearFormula::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for QFLinearFormula {}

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

fn qf_conj(p: QFLinearFormula, q: QFLinearFormula) -> QFLinearFormula {
    if !p.all_rats_wf() || !q.all_rats_wf() {
        return QFLinearFormula::Conj(Box::new(p), Box::new(q));
    }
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
    if !p.all_rats_wf() || !q.all_rats_wf() {
        return QFLinearFormula::Disj(Box::new(p), Box::new(q));
    }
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

impl Drop for LraNormNNF {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &LraNormNNF) -> bool {
            matches!(
                n,
                LraNormNNF::Const(_) | LraNormNNF::Free(_) | LraNormNNF::Unit { .. }
            )
        }
        #[inline]
        fn all_children_leaves(n: &LraNormNNF) -> bool {
            match n {
                LraNormNNF::Const(_) | LraNormNNF::Free(_) | LraNormNNF::Unit { .. } => true,
                LraNormNNF::Conj { lhs, rhs, .. } | LraNormNNF::Disj { lhs, rhs, .. } => {
                    is_leaf(lhs) && is_leaf(rhs)
                }
            }
        }
        #[inline]
        fn drain(n: &mut LraNormNNF, stack: &mut Vec<LraNormNNF>) {
            match n {
                LraNormNNF::Const(_) | LraNormNNF::Free(_) | LraNormNNF::Unit { .. } => {}
                LraNormNNF::Conj { lhs, rhs, .. } | LraNormNNF::Disj { lhs, rhs, .. } => {
                    if !is_leaf(rhs) {
                        stack.push(std::mem::replace(rhs.as_mut(), LraNormNNF::Const(false)));
                    }
                    if !is_leaf(lhs) {
                        stack.push(std::mem::replace(lhs.as_mut(), LraNormNNF::Const(false)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<LraNormNNF> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for LraNormNNF {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a LraNormNNF),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    LraNormNNF::Const(b) => f.debug_tuple("Const").field(b).finish()?,
                    LraNormNNF::Free(a) => f.debug_tuple("Free").field(a).finish()?,
                    LraNormNNF::Unit { op, bound } => f
                        .debug_struct("Unit")
                        .field("op", op)
                        .field("bound", bound)
                        .finish()?,
                    LraNormNNF::Conj { lhs, rhs, has_unit } => {
                        f.write_str("Conj { lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Str(if *has_unit {
                            ", has_unit: true"
                        } else {
                            ", has_unit: false"
                        }));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                    }
                    LraNormNNF::Disj { lhs, rhs, has_unit } => {
                        f.write_str("Disj { lhs: ")?;
                        stack.push(Tok::Str(" }"));
                        stack.push(Tok::Str(if *has_unit {
                            ", has_unit: true"
                        } else {
                            ", has_unit: false"
                        }));
                        stack.push(Tok::Enter(rhs));
                        stack.push(Tok::Str(", rhs: "));
                        stack.push(Tok::Enter(lhs));
                    }
                },
            }
        }
        Ok(())
    }
}

impl Clone for LraNormNNF {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a LraNormNNF),
            ExitConj(bool),
            ExitDisj(bool),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<LraNormNNF> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    LraNormNNF::Const(b) => vals.push(LraNormNNF::Const(*b)),
                    LraNormNNF::Free(a) => vals.push(LraNormNNF::Free(a.clone())),
                    LraNormNNF::Unit { op, bound } => vals.push(LraNormNNF::Unit {
                        op: *op,
                        bound: bound.clone(),
                    }),
                    LraNormNNF::Conj { lhs, rhs, has_unit } => {
                        ops.push(Op::ExitConj(*has_unit));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                    LraNormNNF::Disj { lhs, rhs, has_unit } => {
                        ops.push(Op::ExitDisj(*has_unit));
                        ops.push(Op::Enter(rhs));
                        ops.push(Op::Enter(lhs));
                    }
                },
                Op::ExitConj(has_unit) => {
                    let rhs = vals.pop().unwrap();
                    let lhs = vals.pop().unwrap();
                    vals.push(LraNormNNF::Conj {
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        has_unit,
                    });
                }
                Op::ExitDisj(has_unit) => {
                    let rhs = vals.pop().unwrap();
                    let lhs = vals.pop().unwrap();
                    vals.push(LraNormNNF::Disj {
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                        has_unit,
                    });
                }
            }
        }
        vals.pop().unwrap()
    }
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
                    QFLinearFormula::Atom(a) => vals.push(BoolLRA::Atom(a.linearize(outer_env)?)),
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
    let raw_items: Vec<QFLinearFormula> = it.into_iter().collect();
    if raw_items.is_empty() {
        return QFLinearFormula::verum();
    }
    if raw_items.iter().any(|f| !f.all_rats_wf()) {
        return reduce_balanced(raw_items, qf_conj);
    }
    let mut items = Vec::new();
    for f in raw_items {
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
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(p)];
        let mut vals: Vec<ParamSplit> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Var(0) => vals.push(ParamSplit {
                        slope: Some(Poly::Const(ExactRat::one())),
                        intercept: Poly::Const(ExactRat::zero()),
                    }),
                    Poly::Var(k) => vals.push(ParamSplit {
                        slope: None,
                        intercept: Poly::Var(*k - 1),
                    }),
                    Poly::Const(q) => vals.push(ParamSplit {
                        slope: None,
                        intercept: Poly::Const(q.clone()),
                    }),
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
                        ops.push(Op::ExitMul);
                        ops.push(Op::Enter(b));
                        ops.push(Op::Enter(a));
                    }
                },
                Op::ExitAdd => {
                    let sb = vals.pop().unwrap();
                    let sa = vals.pop().unwrap();
                    let slope = match (sa.slope, sb.slope) {
                        (None, s) | (s, None) => s,
                        (Some(p), Some(q)) => Some(Poly::Add(Box::new(p), Box::new(q))),
                    };
                    vals.push(ParamSplit {
                        slope,
                        intercept: Poly::Add(Box::new(sa.intercept), Box::new(sb.intercept)),
                    });
                }
                Op::ExitSub => {
                    let sb = vals.pop().unwrap();
                    let sa = vals.pop().unwrap();
                    let slope = match (sa.slope, sb.slope) {
                        (None, None) => None,
                        (Some(p), None) => Some(p),
                        (None, Some(q)) => {
                            Some(Poly::Sub(Box::new(Poly::Const(ExactRat::zero())), Box::new(q)))
                        }
                        (Some(p), Some(q)) => Some(Poly::Sub(Box::new(p), Box::new(q))),
                    };
                    vals.push(ParamSplit {
                        slope,
                        intercept: Poly::Sub(Box::new(sa.intercept), Box::new(sb.intercept)),
                    });
                }
                Op::ExitMul => {
                    let sb = vals.pop().unwrap();
                    let sa = vals.pop().unwrap();
                    match (sa.slope, sb.slope) {
                        (Some(_), Some(_)) => return None,
                        (None, Some(qb)) => vals.push(ParamSplit {
                            slope: Some(Poly::Mul(Box::new(sa.intercept.clone()), Box::new(qb))),
                            intercept: Poly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                        }),
                        (None, None) => vals.push(ParamSplit {
                            slope: None,
                            intercept: Poly::Mul(Box::new(sa.intercept), Box::new(sb.intercept)),
                        }),
                        (Some(qa), None) => vals.push(ParamSplit {
                            slope: Some(Poly::Mul(Box::new(sb.intercept.clone()), Box::new(qa))),
                            intercept: Poly::Mul(Box::new(sb.intercept), Box::new(sa.intercept)),
                        }),
                    }
                }
            }
        }
        vals.pop()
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

    pub fn try_instantiate(&self, env: &[ExactRat]) -> Option<LinearAtom1D> {
        if !self.all_rats_wf()
            || !env.iter().all(exact_rat_is_wf)
            || env.len() < self.min_env_len()
        {
            return None;
        }
        let a = match &self.slope {
            Some(p) => p.eval_rat_wf(env)?,
            None => ExactRat::zero(),
        };
        let b = self.bound.eval_rat_wf(env)?;
        Some(LinearAtom1D { a, b, op: self.op })
    }

    pub fn instantiate(&self, env: &[ExactRat]) -> Option<LinearAtom1D> {
        self.try_instantiate(env)
    }
}

pub enum ParametricMatrix {
    Atom(ParametricAtom),
    Neg(Box<ParametricMatrix>),
    Conj(Box<ParametricMatrix>, Box<ParametricMatrix>),
    Disj(Box<ParametricMatrix>, Box<ParametricMatrix>),
}

fn trivial_parametric_matrix_leaf() -> ParametricMatrix {
    ParametricMatrix::Atom(ParametricAtom {
        slope: None,
        bound: Poly::Var(0),
        op: CmpOp::Eq,
    })
}

impl Drop for ParametricMatrix {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &ParametricMatrix) -> bool {
            matches!(n, ParametricMatrix::Atom(_))
        }
        #[inline]
        fn all_children_leaves(n: &ParametricMatrix) -> bool {
            match n {
                ParametricMatrix::Atom(_) => true,
                ParametricMatrix::Neg(p) => is_leaf(p),
                ParametricMatrix::Conj(p, q) | ParametricMatrix::Disj(p, q) => {
                    is_leaf(p) && is_leaf(q)
                }
            }
        }
        #[inline]
        fn drain(n: &mut ParametricMatrix, stack: &mut Vec<ParametricMatrix>) {
            match n {
                ParametricMatrix::Atom(_) => {}
                ParametricMatrix::Neg(p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_parametric_matrix_leaf()));
                    }
                }
                ParametricMatrix::Conj(p, q) | ParametricMatrix::Disj(p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), trivial_parametric_matrix_leaf()));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_parametric_matrix_leaf()));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<ParametricMatrix> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for ParametricMatrix {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a ParametricMatrix),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    ParametricMatrix::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    ParametricMatrix::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    ParametricMatrix::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    ParametricMatrix::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                },
            }
        }
        Ok(())
    }
}

impl Clone for ParametricMatrix {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a ParametricMatrix),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ParametricMatrix> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ParametricMatrix::Atom(a) => vals.push(ParametricMatrix::Atom(a.clone())),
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
                    vals.push(ParametricMatrix::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ParametricMatrix::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ParametricMatrix::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for ParametricMatrix {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (ParametricMatrix::Atom(a), ParametricMatrix::Atom(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (ParametricMatrix::Neg(p1), ParametricMatrix::Neg(p2)) => stack.push((p1, p2)),
                (ParametricMatrix::Conj(p1, q1), ParametricMatrix::Conj(p2, q2))
                | (ParametricMatrix::Disj(p1, q1), ParametricMatrix::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for ParametricMatrix {}

impl ParametricMatrix {
    pub fn compile(f: &CoreFormula) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a CoreFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
        }
        let mut ops = vec![Op::Enter(f)];
        let mut vals: Vec<ParametricMatrix> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    CoreFormula::Atom(a) => {
                        vals.push(ParametricMatrix::Atom(ParametricAtom::compile(a)?));
                    }
                    CoreFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    _ => return None,
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(ParametricMatrix::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ParametricMatrix::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ParametricMatrix::Disj(Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop()
    }

    pub fn all_rats_wf(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                ParametricMatrix::Atom(a) => {
                    if !a.all_rats_wf() {
                        return false;
                    }
                }
                ParametricMatrix::Neg(p) => stack.push(p),
                ParametricMatrix::Conj(p, q) | ParametricMatrix::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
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
                    ParametricMatrix::Atom(a) => vals.push(BoolLRA::Atom(a.try_instantiate(env)?)),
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

impl Drop for QueryPlan {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &QueryPlan) -> bool {
            matches!(n, QueryPlan::Atom(_) | QueryPlan::Rel { .. } | QueryPlan::Tp(_))
        }
        #[inline]
        fn all_children_leaves(n: &QueryPlan) -> bool {
            match n {
                QueryPlan::Atom(_) | QueryPlan::Rel { .. } | QueryPlan::Tp(_) => true,
                QueryPlan::Neg(p)
                | QueryPlan::Adom(p)
                | QueryPlan::Project(p)
                | QueryPlan::Prev(_, p)
                | QueryPlan::Once(_, p)
                | QueryPlan::Next(_, p)
                | QueryPlan::Eventually(_, p) => is_leaf(p),
                QueryPlan::Conj(p, q)
                | QueryPlan::Disj(p, q)
                | QueryPlan::Since(_, p, q)
                | QueryPlan::Until(_, p, q) => is_leaf(p) && is_leaf(q),
            }
        }
        #[inline]
        fn drain(n: &mut QueryPlan, stack: &mut Vec<QueryPlan>) {
            match n {
                QueryPlan::Atom(_) | QueryPlan::Rel { .. } | QueryPlan::Tp(_) => {}
                QueryPlan::Neg(p)
                | QueryPlan::Adom(p)
                | QueryPlan::Project(p)
                | QueryPlan::Prev(_, p)
                | QueryPlan::Once(_, p)
                | QueryPlan::Next(_, p)
                | QueryPlan::Eventually(_, p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), QueryPlan::Tp(0)));
                    }
                }
                QueryPlan::Conj(p, q)
                | QueryPlan::Disj(p, q)
                | QueryPlan::Since(_, p, q)
                | QueryPlan::Until(_, p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), QueryPlan::Tp(0)));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), QueryPlan::Tp(0)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<QueryPlan> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for QueryPlan {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a QueryPlan),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    QueryPlan::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    QueryPlan::Rel { rel, args } => f
                        .debug_struct("Rel")
                        .field("rel", rel)
                        .field("args", args)
                        .finish()?,
                    QueryPlan::Tp(v) => f.debug_tuple("Tp").field(v).finish()?,
                    QueryPlan::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Adom(p) => {
                        f.write_str("Adom(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Project(p) => {
                        f.write_str("Project(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Prev(iv, p) => {
                        write!(f, "Prev({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Once(iv, p) => {
                        write!(f, "Once({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Since(iv, p, q) => {
                        write!(f, "Since({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Next(iv, p) => {
                        write!(f, "Next({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Eventually(iv, p) => {
                        write!(f, "Eventually({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    QueryPlan::Until(iv, p, q) => {
                        write!(f, "Until({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                },
            }
        }
        Ok(())
    }
}

impl Clone for QueryPlan {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a QueryPlan),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitAdom,
            ExitProject,
            ExitPrev(Interval),
            ExitOnce(Interval),
            ExitSince(Interval),
            ExitNext(Interval),
            ExitEventually(Interval),
            ExitUntil(Interval),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<QueryPlan> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    QueryPlan::Atom(a) => vals.push(QueryPlan::Atom(a.clone())),
                    QueryPlan::Rel { rel, args } => vals.push(QueryPlan::Rel {
                        rel: rel.clone(),
                        args: args.clone(),
                    }),
                    QueryPlan::Tp(v) => vals.push(QueryPlan::Tp(*v)),
                    QueryPlan::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Adom(p) => {
                        ops.push(Op::ExitAdom);
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Project(p) => {
                        ops.push(Op::ExitProject);
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Prev(iv, p) => {
                        ops.push(Op::ExitPrev(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Once(iv, p) => {
                        ops.push(Op::ExitOnce(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Since(iv, p, q) => {
                        ops.push(Op::ExitSince(iv.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Next(iv, p) => {
                        ops.push(Op::ExitNext(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Eventually(iv, p) => {
                        ops.push(Op::ExitEventually(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    QueryPlan::Until(iv, p, q) => {
                        ops.push(Op::ExitUntil(iv.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Adom(Box::new(p)));
                }
                Op::ExitProject => {
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Project(Box::new(p)));
                }
                Op::ExitPrev(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Prev(iv, Box::new(p)));
                }
                Op::ExitOnce(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Once(iv, Box::new(p)));
                }
                Op::ExitSince(iv) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Since(iv, Box::new(p), Box::new(q)));
                }
                Op::ExitNext(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Next(iv, Box::new(p)));
                }
                Op::ExitEventually(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Eventually(iv, Box::new(p)));
                }
                Op::ExitUntil(iv) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(QueryPlan::Until(iv, Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for QueryPlan {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (QueryPlan::Atom(a), QueryPlan::Atom(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (QueryPlan::Rel { rel: r1, args: a1 }, QueryPlan::Rel { rel: r2, args: a2 }) => {
                    if r1 != r2 || a1 != a2 {
                        return false;
                    }
                }
                (QueryPlan::Tp(a), QueryPlan::Tp(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (QueryPlan::Neg(p1), QueryPlan::Neg(p2))
                | (QueryPlan::Adom(p1), QueryPlan::Adom(p2))
                | (QueryPlan::Project(p1), QueryPlan::Project(p2)) => stack.push((p1, p2)),
                (QueryPlan::Conj(p1, q1), QueryPlan::Conj(p2, q2))
                | (QueryPlan::Disj(p1, q1), QueryPlan::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                (QueryPlan::Prev(i1, p1), QueryPlan::Prev(i2, p2))
                | (QueryPlan::Once(i1, p1), QueryPlan::Once(i2, p2))
                | (QueryPlan::Next(i1, p1), QueryPlan::Next(i2, p2))
                | (QueryPlan::Eventually(i1, p1), QueryPlan::Eventually(i2, p2)) => {
                    if i1 != i2 {
                        return false;
                    }
                    stack.push((p1, p2));
                }
                (QueryPlan::Since(i1, p1, q1), QueryPlan::Since(i2, p2, q2))
                | (QueryPlan::Until(i1, p1, q1), QueryPlan::Until(i2, p2, q2)) => {
                    if i1 != i2 {
                        return false;
                    }
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for QueryPlan {}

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
        qf_neg(disj)
    }
}

impl QueryPlan {
    pub fn is_wf(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                QueryPlan::Atom(a) => {
                    if !a.all_rats_wf() {
                        return false;
                    }
                }
                QueryPlan::Rel { args, .. } => {
                    if !args.iter().all(ConstAffineExpr::all_rats_wf) {
                        return false;
                    }
                }
                QueryPlan::Tp(_) => {}
                QueryPlan::Neg(p) | QueryPlan::Adom(p) | QueryPlan::Project(p) => stack.push(p),
                QueryPlan::Conj(p, q) | QueryPlan::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                QueryPlan::Prev(iv, p)
                | QueryPlan::Once(iv, p)
                | QueryPlan::Next(iv, p)
                | QueryPlan::Eventually(iv, p) => {
                    if !iv.is_well_formed() {
                        return false;
                    }
                    stack.push(p);
                }
                QueryPlan::Since(iv, p, q) | QueryPlan::Until(iv, p, q) => {
                    if !iv.is_well_formed() {
                        return false;
                    }
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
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
                    QueryPlan::Atom(a) => vals.push(QFLinearFormula::Atom(a.clone())),
                    QueryPlan::Rel { rel, args } => {
                        vals.push(instantiate_rel(trace, cur_i, true, rel, args));
                    }
                    QueryPlan::Tp(v) => vals.push(QFLinearFormula::Atom(ConstAffineAtom {
                        op: CmpOp::Eq,
                        lhs: ConstAffineExpr::Var(*v),
                        rhs: ConstAffineExpr::Const(ExactRat::from_i128(
                            (trace.base_idx + cur_i) as i128,
                        )),
                    })),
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
                            let delta = trace.ts[cur_i].sub(&trace.ts[cur_i - 1]);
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
                        if cur_i + 1 < trace.ts.len() {
                            let delta = trace.ts[cur_i + 1].sub(&trace.ts[cur_i]);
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
                        let js: Vec<usize> = (0..=cur_i)
                            .filter(|&j| interval.contains(&trace.ts[cur_i].sub(&trace.ts[j])))
                            .collect();
                        if js.is_empty() {
                            vals.push(QFLinearFormula::falsum());
                        } else {
                            ops.push(Op::ExitOnce(js.len()));
                            for j in js.into_iter().rev() {
                                ops.push(Op::Enter(p, j));
                            }
                        }
                    }
                    QueryPlan::Eventually(interval, p) => {
                        let js: Vec<usize> = (cur_i..trace.ts.len())
                            .filter(|&j| interval.contains(&trace.ts[j].sub(&trace.ts[cur_i])))
                            .collect();
                        if js.is_empty() {
                            vals.push(QFLinearFormula::falsum());
                        } else {
                            ops.push(Op::ExitEventually(js.len()));
                            for j in js.into_iter().rev() {
                                ops.push(Op::Enter(p, j));
                            }
                        }
                    }
                    QueryPlan::Since(interval, p, q) => {
                        let js: Vec<usize> = (0..=cur_i)
                            .filter(|&j| interval.contains(&trace.ts[cur_i].sub(&trace.ts[j])))
                            .collect();
                        if js.is_empty() {
                            vals.push(QFLinearFormula::falsum());
                        } else {
                            ops.push(Op::ExitOrAll(js.len()));
                            for j in js.into_iter().rev() {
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
                        let js: Vec<usize> = (cur_i..trace.ts.len())
                            .filter(|&j| interval.contains(&trace.ts[j].sub(&trace.ts[cur_i])))
                            .collect();
                        if js.is_empty() {
                            vals.push(QFLinearFormula::falsum());
                        } else {
                            ops.push(Op::ExitOrAll(js.len()));
                            for j in js.into_iter().rev() {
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
            || i >= trace.ts.len()
            || !env.iter().all(exact_rat_is_wf)
            || env.len() < self.min_env_len()
        {
            return None;
        }
        match self {
            QueryPlan::Project(inner) => {
                let lra = inner.instantiate(trace, i).linearize(env)?;
                Some(tiered_decide_1(&lra))
            }
            _ => {
                let qf = self.instantiate(trace, i);
                Some((
                    qf.eval_rat(env)?,
                    RqcTierUsed::Helly {
                        scanned_excl: false,
                    },
                ))
            }
        }
    }
}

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

fn trivial_exec_query_leaf() -> ExecutableQuery {
    ExecutableQuery::Affine(QueryPlan::Tp(0))
}

impl Drop for ExecutableQuery {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &ExecutableQuery) -> bool {
            matches!(
                n,
                ExecutableQuery::Affine(_) | ExecutableQuery::Parametric(_)
            )
        }
        #[inline]
        fn all_children_leaves(n: &ExecutableQuery) -> bool {
            match n {
                ExecutableQuery::Affine(_) | ExecutableQuery::Parametric(_) => true,
                ExecutableQuery::Neg(p)
                | ExecutableQuery::Adom(p)
                | ExecutableQuery::Prev(_, p)
                | ExecutableQuery::Next(_, p)
                | ExecutableQuery::Once(_, p)
                | ExecutableQuery::Eventually(_, p) => is_leaf(p),
                ExecutableQuery::Conj(p, q)
                | ExecutableQuery::Disj(p, q)
                | ExecutableQuery::Since(_, p, q)
                | ExecutableQuery::Until(_, p, q) => is_leaf(p) && is_leaf(q),
            }
        }
        #[inline]
        fn drain(n: &mut ExecutableQuery, stack: &mut Vec<ExecutableQuery>) {
            match n {
                ExecutableQuery::Affine(_) | ExecutableQuery::Parametric(_) => {}
                ExecutableQuery::Neg(p)
                | ExecutableQuery::Adom(p)
                | ExecutableQuery::Prev(_, p)
                | ExecutableQuery::Next(_, p)
                | ExecutableQuery::Once(_, p)
                | ExecutableQuery::Eventually(_, p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_exec_query_leaf()));
                    }
                }
                ExecutableQuery::Conj(p, q)
                | ExecutableQuery::Disj(p, q)
                | ExecutableQuery::Since(_, p, q)
                | ExecutableQuery::Until(_, p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), trivial_exec_query_leaf()));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), trivial_exec_query_leaf()));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<ExecutableQuery> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for ExecutableQuery {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a ExecutableQuery),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    ExecutableQuery::Affine(p) => f.debug_tuple("Affine").field(p).finish()?,
                    ExecutableQuery::Parametric(m) => {
                        f.debug_tuple("Parametric").field(m).finish()?
                    }
                    ExecutableQuery::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    ExecutableQuery::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    ExecutableQuery::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    ExecutableQuery::Adom(p) => {
                        f.write_str("Adom(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    ExecutableQuery::Prev(iv, p) => {
                        write!(f, "Prev({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    ExecutableQuery::Next(iv, p) => {
                        write!(f, "Next({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    ExecutableQuery::Once(iv, p) => {
                        write!(f, "Once({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    ExecutableQuery::Eventually(iv, p) => {
                        write!(f, "Eventually({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    ExecutableQuery::Since(iv, p, q) => {
                        write!(f, "Since({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    ExecutableQuery::Until(iv, p, q) => {
                        write!(f, "Until({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                },
            }
        }
        Ok(())
    }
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

impl Clone for ExecutableQuery {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a ExecutableQuery),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitAdom,
            ExitPrev(Interval),
            ExitNext(Interval),
            ExitOnce(Interval),
            ExitEventually(Interval),
            ExitSince(Interval),
            ExitUntil(Interval),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ExecutableQuery> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    ExecutableQuery::Affine(p) => vals.push(ExecutableQuery::Affine(p.clone())),
                    ExecutableQuery::Parametric(m) => {
                        vals.push(ExecutableQuery::Parametric(m.clone()));
                    }
                    ExecutableQuery::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p));
                    }
                    ExecutableQuery::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    ExecutableQuery::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    ExecutableQuery::Adom(p) => {
                        ops.push(Op::ExitAdom);
                        ops.push(Op::Enter(p));
                    }
                    ExecutableQuery::Prev(iv, p) => {
                        ops.push(Op::ExitPrev(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    ExecutableQuery::Next(iv, p) => {
                        ops.push(Op::ExitNext(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    ExecutableQuery::Once(iv, p) => {
                        ops.push(Op::ExitOnce(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    ExecutableQuery::Eventually(iv, p) => {
                        ops.push(Op::ExitEventually(iv.clone()));
                        ops.push(Op::Enter(p));
                    }
                    ExecutableQuery::Since(iv, p, q) => {
                        ops.push(Op::ExitSince(iv.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    ExecutableQuery::Until(iv, p, q) => {
                        ops.push(Op::ExitUntil(iv.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Adom(Box::new(p)));
                }
                Op::ExitPrev(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Prev(iv, Box::new(p)));
                }
                Op::ExitNext(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Next(iv, Box::new(p)));
                }
                Op::ExitOnce(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Once(iv, Box::new(p)));
                }
                Op::ExitEventually(iv) => {
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Eventually(iv, Box::new(p)));
                }
                Op::ExitSince(iv) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Since(iv, Box::new(p), Box::new(q)));
                }
                Op::ExitUntil(iv) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(ExecutableQuery::Until(iv, Box::new(p), Box::new(q)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for ExecutableQuery {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (ExecutableQuery::Affine(a), ExecutableQuery::Affine(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (ExecutableQuery::Parametric(a), ExecutableQuery::Parametric(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (ExecutableQuery::Neg(p1), ExecutableQuery::Neg(p2))
                | (ExecutableQuery::Adom(p1), ExecutableQuery::Adom(p2)) => stack.push((p1, p2)),
                (ExecutableQuery::Conj(p1, q1), ExecutableQuery::Conj(p2, q2))
                | (ExecutableQuery::Disj(p1, q1), ExecutableQuery::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                (ExecutableQuery::Prev(i1, p1), ExecutableQuery::Prev(i2, p2))
                | (ExecutableQuery::Next(i1, p1), ExecutableQuery::Next(i2, p2))
                | (ExecutableQuery::Once(i1, p1), ExecutableQuery::Once(i2, p2))
                | (ExecutableQuery::Eventually(i1, p1), ExecutableQuery::Eventually(i2, p2)) => {
                    if i1 != i2 {
                        return false;
                    }
                    stack.push((p1, p2));
                }
                (ExecutableQuery::Since(i1, p1, q1), ExecutableQuery::Since(i2, p2, q2))
                | (ExecutableQuery::Until(i1, p1, q1), ExecutableQuery::Until(i2, p2, q2)) => {
                    if i1 != i2 {
                        return false;
                    }
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for ExecutableQuery {}

impl ExecutableQuery {
    pub fn is_wf(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                ExecutableQuery::Affine(plan) => {
                    if !plan.is_wf() {
                        return false;
                    }
                }
                ExecutableQuery::Parametric(matrix) => {
                    if !matrix.all_rats_wf() {
                        return false;
                    }
                }
                ExecutableQuery::Neg(p) | ExecutableQuery::Adom(p) => stack.push(p),
                ExecutableQuery::Conj(p, q) | ExecutableQuery::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                ExecutableQuery::Prev(iv, p)
                | ExecutableQuery::Once(iv, p)
                | ExecutableQuery::Next(iv, p)
                | ExecutableQuery::Eventually(iv, p) => {
                    if !iv.is_well_formed() {
                        return false;
                    }
                    stack.push(p);
                }
                ExecutableQuery::Since(iv, p, q) | ExecutableQuery::Until(iv, p, q) => {
                    if !iv.is_well_formed() {
                        return false;
                    }
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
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

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExExecutableQuery(ExecutableQuery);

#[allow(dead_code)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCoreFormula(CoreFormula);

pub open spec fn env_rat_wf(env: Seq<ExactRat>) -> bool {
    forall|k: int| 0 <= k < env.len() ==> (#[trigger] env[k]).wf()
}

pub uninterp spec fn lra_query_wf_spec(q: ExecutableQuery) -> bool;

#[verifier::external_body]
pub fn lra_query_is_wf(q: &ExecutableQuery) -> (b: bool)
    ensures
        b == lra_query_wf_spec(*q),
{
    q.is_wf()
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

    pub open spec fn wf(&self) -> bool {
        lra_query_wf_spec(self.body_spec())
            && self.past_spec().wf()
            && self.future_spec().wf()
            && crate::num::rat_le(crate::num::rat_zero(), self.past_spec().view_rat())
            && crate::num::rat_le(crate::num::rat_zero(), self.future_spec().view_rat())
    }
}

pub uninterp spec fn eval_lra_spec(f: CoreFormula, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool;

pub uninterp spec fn eval_plan_spec(plan: CTRAPlan, trace: IndexedTrace, i: usize, env: Seq<ExactRat>) -> bool;

pub uninterp spec fn formula_past_only_spec(f: CoreFormula) -> bool;

pub uninterp spec fn core_formula_min_env_spec(f: CoreFormula) -> nat;

pub uninterp spec fn lra_query_min_env_spec(q: ExecutableQuery) -> nat;

/// Trace-independent CTRA compilation (`CRV.compileLRA`, `CRV.compileLRA_sound`).
#[verifier::external_body]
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
    compile_lra_impl(f)
}

/// Evaluate a certified CTRA plan on the horizon-local slice `[t_i - past, t_i + future]`
/// (`CRV.evalPlan`, `CRV.compileLRA_sound`, `CRV.horizon_locality`).
#[verifier::external_body]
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
    eval_plan_impl(plan, trace, anchor, env)
}

/// Fallible checked entry point for evaluating a [`CTRAPlan`] without panicking on malformed
/// traces, non-well-formed `env` rationals (`den <= 0`), short environments, or tampered plans.
#[verifier::external_body]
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
    try_eval_plan_impl(plan, trace, anchor, env)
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
    pub fn body(&self) -> &ExecutableQuery {
        &self.body
    }

    pub fn past(&self) -> &ExactRat {
        &self.past
    }

    pub fn future(&self) -> &ExactRat {
        &self.future
    }

    pub fn is_wf(&self) -> bool {
        let zero = ExactRat::zero();
        lra_query_is_wf(&self.body)
            && exact_rat_is_wf(&self.past)
            && exact_rat_is_wf(&self.future)
            && !self.past.lt_rat(&zero)
            && !self.future.lt_rat(&zero)
    }
}

fn compile_body(f: &CoreFormula) -> Option<QueryPlan> {
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitNeg,
        ExitConj,
        ExitDisj,
        ExitPrev(Interval),
        ExitOnce(Interval),
        ExitSince(Interval),
        ExitNext(Interval),
        ExitEventually(Interval),
        ExitUntil(Interval),
        ExitAdom,
        ExitProject,
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<QueryPlan> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => match node {
                CoreFormula::Atom(a) => {
                    vals.push(QueryPlan::Atom(ConstAffineAtom::from_arith_atom(a)?));
                }
                CoreFormula::Rel { rel, args } => vals.push(QueryPlan::Rel {
                    rel: rel.clone(),
                    args: args.iter().map(|&v| ConstAffineExpr::Var(v)).collect(),
                }),
                CoreFormula::Tp(v) => vals.push(QueryPlan::Tp(*v)),
                CoreFormula::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Conj(p, q) => {
                    ops.push(Op::ExitConj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Disj(p, q) => {
                    ops.push(Op::ExitDisj);
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Prev(i, p) => {
                    ops.push(Op::ExitPrev(i.clone()));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Once(i, p) => {
                    ops.push(Op::ExitOnce(i.clone()));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Since(i, p, q) => {
                    ops.push(Op::ExitSince(i.clone()));
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Next(i, p) => {
                    ops.push(Op::ExitNext(i.clone()));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Eventually(i, p) => {
                    ops.push(Op::ExitEventually(i.clone()));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::Until(i, p, q) => {
                    ops.push(Op::ExitUntil(i.clone()));
                    ops.push(Op::Enter(q));
                    ops.push(Op::Enter(p));
                }
                CoreFormula::ExAdom(p) => {
                    ops.push(Op::ExitAdom);
                    ops.push(Op::Enter(p));
                }
                CoreFormula::ExR(p) => {
                    ops.push(Op::ExitProject);
                    ops.push(Op::Enter(p));
                }
            },
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Neg(Box::new(p)));
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Conj(Box::new(p), Box::new(q)));
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Disj(Box::new(p), Box::new(q)));
            }
            Op::ExitPrev(i) => {
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Prev(i, Box::new(p)));
            }
            Op::ExitOnce(i) => {
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Once(i, Box::new(p)));
            }
            Op::ExitSince(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Since(i, Box::new(p), Box::new(q)));
            }
            Op::ExitNext(i) => {
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Next(i, Box::new(p)));
            }
            Op::ExitEventually(i) => {
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Eventually(i, Box::new(p)));
            }
            Op::ExitUntil(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Until(i, Box::new(p), Box::new(q)));
            }
            Op::ExitAdom => {
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Adom(Box::new(p)));
            }
            Op::ExitProject => {
                let p = vals.pop().unwrap();
                vals.push(QueryPlan::Project(Box::new(p)));
            }
        }
    }
    vals.pop()
}

fn collect_non_affine_subtree_addrs(f: &CoreFormula) -> std::collections::HashSet<usize> {
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitUnary(usize),
        ExitBinary(usize),
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<bool> = Vec::new();
    let mut set = std::collections::HashSet::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => {
                let addr = std::ptr::from_ref(node) as usize;
                match node {
                    CoreFormula::Atom(a) => {
                        let non_affine = ConstAffineAtom::from_arith_atom(a).is_none();
                        if non_affine {
                            set.insert(addr);
                        }
                        vals.push(non_affine);
                    }
                    CoreFormula::Rel { .. } | CoreFormula::Tp(_) => vals.push(false),
                    CoreFormula::Neg(p)
                    | CoreFormula::Prev(_, p)
                    | CoreFormula::Once(_, p)
                    | CoreFormula::Next(_, p)
                    | CoreFormula::Eventually(_, p)
                    | CoreFormula::ExAdom(p)
                    | CoreFormula::ExR(p) => {
                        ops.push(Op::ExitUnary(addr));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Conj(p, q)
                    | CoreFormula::Disj(p, q)
                    | CoreFormula::Since(_, p, q)
                    | CoreFormula::Until(_, p, q) => {
                        ops.push(Op::ExitBinary(addr));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                }
            }
            Op::ExitUnary(addr) => {
                let has_bad = vals.pop().unwrap();
                if has_bad {
                    set.insert(addr);
                }
                vals.push(has_bad);
            }
            Op::ExitBinary(addr) => {
                let right = vals.pop().unwrap();
                let left = vals.pop().unwrap();
                let has_bad = left || right;
                if has_bad {
                    set.insert(addr);
                }
                vals.push(has_bad);
            }
        }
    }
    set
}

fn compile_program(f: &CoreFormula) -> Option<ExecutableQuery> {
    let non_affine = collect_non_affine_subtree_addrs(f);
    enum Op<'a> {
        Enter(&'a CoreFormula),
        ExitAdom,
        ExitNeg,
        ExitConj,
        ExitDisj,
        ExitPrev(Interval),
        ExitNext(Interval),
        ExitOnce(Interval),
        ExitEventually(Interval),
        ExitSince(Interval),
        ExitUntil(Interval),
    }
    let mut ops = vec![Op::Enter(f)];
    let mut vals: Vec<ExecutableQuery> = Vec::new();
    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node) => {
                let addr = std::ptr::from_ref(node) as usize;
                if !non_affine.contains(&addr) {
                    let tightened = node.tighten_real_scopes();
                    if let Some(plan) = compile_body(&tightened) {
                        vals.push(ExecutableQuery::Affine(plan));
                        continue;
                    }
                }
                match node {
                    CoreFormula::ExR(body) => {
                        vals.push(ExecutableQuery::Parametric(ParametricMatrix::compile(body)?));
                    }
                    CoreFormula::ExAdom(body) => {
                        ops.push(Op::ExitAdom);
                        ops.push(Op::Enter(body));
                    }
                    CoreFormula::Neg(body) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(body));
                    }
                    CoreFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(i.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(i.clone()));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    _ => return None,
                }
            }
            Op::ExitAdom => {
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Adom(Box::new(p)));
            }
            Op::ExitNeg => {
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Neg(Box::new(p)));
            }
            Op::ExitConj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Conj(Box::new(p), Box::new(q)));
            }
            Op::ExitDisj => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Disj(Box::new(p), Box::new(q)));
            }
            Op::ExitPrev(i) => {
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Prev(i, Box::new(p)));
            }
            Op::ExitNext(i) => {
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Next(i, Box::new(p)));
            }
            Op::ExitOnce(i) => {
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Once(i, Box::new(p)));
            }
            Op::ExitEventually(i) => {
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Eventually(i, Box::new(p)));
            }
            Op::ExitSince(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Since(i, Box::new(p), Box::new(q)));
            }
            Op::ExitUntil(i) => {
                let q = vals.pop().unwrap();
                let p = vals.pop().unwrap();
                vals.push(ExecutableQuery::Until(i, Box::new(p), Box::new(q)));
            }
        }
    }
    vals.pop()
}

fn compile_lra_impl(f: &CoreFormula) -> Result<CTRAPlan, CompileError> {
    if !f.all_intervals_well_formed() || !f.all_rats_wf() {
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
    let req_env = f.min_env_len();
    let mut body = compile_program(f).ok_or(CompileError::NonAffineProduct)?;
    if body.min_env_len() < req_env && req_env > 0 {
        let guard = ExecutableQuery::Affine(QueryPlan::Atom(ConstAffineAtom {
            op: CmpOp::Eq,
            lhs: ConstAffineExpr::Var(req_env - 1),
            rhs: ConstAffineExpr::Var(req_env - 1),
        }));
        body = ExecutableQuery::Conj(Box::new(guard), Box::new(body));
    }
    Ok(CTRAPlan {
        body,
        past: dm,
        future: dp,
    })
}

fn eval_program(
    exec: &ExecutableQuery,
    trace: &IndexedTrace,
    i: usize,
    init_env: &[ExactRat],
) -> Result<bool, NraEvalError> {
    enum Op<'a> {
        Enter(&'a ExecutableQuery, usize),
        ExitNeg,
        AfterConjLeft(&'a ExecutableQuery, usize),
        AfterDisjLeft(&'a ExecutableQuery, usize),
        AdomStep {
            p: &'a ExecutableQuery,
            cur_i: usize,
            vals: Vec<ExactRat>,
            next_idx: usize,
        },
        OnceStep {
            iv: &'a Interval,
            p: &'a ExecutableQuery,
            anchor_i: usize,
            next_j: usize,
        },
        EventuallyStep {
            iv: &'a Interval,
            p: &'a ExecutableQuery,
            anchor_i: usize,
            next_j: usize,
        },
        SinceAfterQ {
            iv: &'a Interval,
            p: &'a ExecutableQuery,
            q: &'a ExecutableQuery,
            anchor_i: usize,
            j: usize,
        },
        SinceAfterP {
            iv: &'a Interval,
            p: &'a ExecutableQuery,
            q: &'a ExecutableQuery,
            anchor_i: usize,
            j: usize,
            next_k: usize,
        },
        UntilAfterQ {
            iv: &'a Interval,
            p: &'a ExecutableQuery,
            q: &'a ExecutableQuery,
            anchor_i: usize,
            j: usize,
        },
        UntilAfterP {
            iv: &'a Interval,
            p: &'a ExecutableQuery,
            q: &'a ExecutableQuery,
            anchor_i: usize,
            j: usize,
            next_k: usize,
        },
    }
    let mut ops = vec![Op::Enter(exec, i)];
    let mut res_stack: Vec<bool> = Vec::new();
    let mut env = init_env.to_vec();
    let past_range = |iv: &Interval, anchor_i: usize| -> (usize, usize) {
        let t_i = &trace.ts[anchor_i];
        let lo = match &iv.right {
            RightBound::Infinite => 0,
            RightBound::Finite(u) => {
                let min_t = t_i.sub(u);
                trace.ts[..=anchor_i].partition_point(|t| {
                    if iv.right_open {
                        t.le_rat(&min_t)
                    } else {
                        t.lt_rat(&min_t)
                    }
                })
            }
        };
        let max_t = t_i.sub(&iv.left);
        let hi_rel = trace.ts[lo..=anchor_i].partition_point(|t| {
            if iv.left_open {
                t.lt_rat(&max_t)
            } else {
                t.le_rat(&max_t)
            }
        });
        (lo, lo + hi_rel)
    };
    let future_range = |iv: &Interval, anchor_i: usize| -> (usize, usize) {
        let t_i = &trace.ts[anchor_i];
        let min_t = t_i.add(&iv.left);
        let lo_rel = trace.ts[anchor_i..].partition_point(|t| {
            if iv.left_open {
                t.le_rat(&min_t)
            } else {
                t.lt_rat(&min_t)
            }
        });
        let lo = anchor_i + lo_rel;
        let hi = match &iv.right {
            RightBound::Infinite => trace.ts.len(),
            RightBound::Finite(u) => {
                let max_t = t_i.add(u);
                let hi_rel = trace.ts[lo..].partition_point(|t| {
                    if iv.right_open {
                        t.lt_rat(&max_t)
                    } else {
                        t.le_rat(&max_t)
                    }
                });
                lo + hi_rel
            }
        };
        (lo, hi)
    };
    let find_once = |iv: &Interval, anchor_i: usize, start_j: usize| -> Option<usize> {
        let (lo, hi) = past_range(iv, anchor_i);
        let s = start_j.max(lo);
        (s < hi).then_some(s)
    };
    let find_eventually = |iv: &Interval, anchor_i: usize, start_j: usize| -> Option<usize> {
        let (lo, hi) = future_range(iv, anchor_i);
        let s = start_j.max(lo);
        (s < hi).then_some(s)
    };

    while let Some(op) = ops.pop() {
        match op {
            Op::Enter(node, cur_i) => match node {
                ExecutableQuery::Affine(plan) => {
                    let ans = match plan {
                        QueryPlan::Project(inner) => {
                            let lra = inner
                                .instantiate(trace, cur_i)
                                .try_linearize(&env)
                                .ok_or(NraEvalError::InvalidPlan)?;
                            tiered_decide_1(&lra).0
                        }
                        _ => plan
                            .instantiate(trace, cur_i)
                            .eval_rat(&env)
                            .ok_or(NraEvalError::InvalidPlan)?,
                    };
                    res_stack.push(ans);
                }
                ExecutableQuery::Parametric(matrix) => {
                    let bool_lra = matrix
                        .instantiate(&env)
                        .ok_or(NraEvalError::InvalidPlan)?;
                    res_stack.push(tiered_decide_1(&bool_lra).0);
                }
                ExecutableQuery::Neg(p) => {
                    ops.push(Op::ExitNeg);
                    ops.push(Op::Enter(p, cur_i));
                }
                ExecutableQuery::Conj(p, q) => {
                    ops.push(Op::AfterConjLeft(q, cur_i));
                    ops.push(Op::Enter(p, cur_i));
                }
                ExecutableQuery::Disj(p, q) => {
                    ops.push(Op::AfterDisjLeft(q, cur_i));
                    ops.push(Op::Enter(p, cur_i));
                }
                ExecutableQuery::Adom(p) => {
                    let vals = trace.active_domain_values();
                    if vals.is_empty() {
                        res_stack.push(false);
                    } else {
                        env.insert(0, vals[0].clone());
                        ops.push(Op::AdomStep {
                            p,
                            cur_i,
                            vals,
                            next_idx: 1,
                        });
                        ops.push(Op::Enter(p, cur_i));
                    }
                }
                ExecutableQuery::Prev(iv, p) => {
                    if cur_i > 0 && iv.contains(&trace.ts[cur_i].sub(&trace.ts[cur_i - 1])) {
                        ops.push(Op::Enter(p, cur_i - 1));
                    } else {
                        res_stack.push(false);
                    }
                }
                ExecutableQuery::Next(iv, p) => {
                    if cur_i + 1 < trace.ts.len()
                        && iv.contains(&trace.ts[cur_i + 1].sub(&trace.ts[cur_i]))
                    {
                        ops.push(Op::Enter(p, cur_i + 1));
                    } else {
                        res_stack.push(false);
                    }
                }
                ExecutableQuery::Once(iv, p) => {
                    if let Some(j) = find_once(iv, cur_i, 0) {
                        ops.push(Op::OnceStep {
                            iv,
                            p,
                            anchor_i: cur_i,
                            next_j: j + 1,
                        });
                        ops.push(Op::Enter(p, j));
                    } else {
                        res_stack.push(false);
                    }
                }
                ExecutableQuery::Eventually(iv, p) => {
                    if let Some(j) = find_eventually(iv, cur_i, cur_i) {
                        ops.push(Op::EventuallyStep {
                            iv,
                            p,
                            anchor_i: cur_i,
                            next_j: j + 1,
                        });
                        ops.push(Op::Enter(p, j));
                    } else {
                        res_stack.push(false);
                    }
                }
                ExecutableQuery::Since(iv, p, q) => {
                    if let Some(j) = find_once(iv, cur_i, 0) {
                        ops.push(Op::SinceAfterQ {
                            iv,
                            p,
                            q,
                            anchor_i: cur_i,
                            j,
                        });
                        ops.push(Op::Enter(q, j));
                    } else {
                        res_stack.push(false);
                    }
                }
                ExecutableQuery::Until(iv, p, q) => {
                    if let Some(j) = find_eventually(iv, cur_i, cur_i) {
                        ops.push(Op::UntilAfterQ {
                            iv,
                            p,
                            q,
                            anchor_i: cur_i,
                            j,
                        });
                        ops.push(Op::Enter(q, j));
                    } else {
                        res_stack.push(false);
                    }
                }
            },
            Op::ExitNeg => {
                let b = res_stack.pop().unwrap();
                res_stack.push(!b);
            }
            Op::AfterConjLeft(q, cur_i) => {
                if *res_stack.last().unwrap() {
                    res_stack.pop();
                    ops.push(Op::Enter(q, cur_i));
                }
            }
            Op::AfterDisjLeft(q, cur_i) => {
                if !*res_stack.last().unwrap() {
                    res_stack.pop();
                    ops.push(Op::Enter(q, cur_i));
                }
            }
            Op::AdomStep {
                p,
                cur_i,
                vals,
                next_idx,
            } => {
                env.remove(0);
                let b = res_stack.pop().unwrap();
                if b {
                    res_stack.push(true);
                } else if next_idx < vals.len() {
                    env.insert(0, vals[next_idx].clone());
                    ops.push(Op::AdomStep {
                        p,
                        cur_i,
                        vals,
                        next_idx: next_idx + 1,
                    });
                    ops.push(Op::Enter(p, cur_i));
                } else {
                    res_stack.push(false);
                }
            }
            Op::OnceStep {
                iv,
                p,
                anchor_i,
                next_j,
            } => {
                let b = res_stack.pop().unwrap();
                if b {
                    res_stack.push(true);
                } else if let Some(j) = find_once(iv, anchor_i, next_j) {
                    ops.push(Op::OnceStep {
                        iv,
                        p,
                        anchor_i,
                        next_j: j + 1,
                    });
                    ops.push(Op::Enter(p, j));
                } else {
                    res_stack.push(false);
                }
            }
            Op::EventuallyStep {
                iv,
                p,
                anchor_i,
                next_j,
            } => {
                let b = res_stack.pop().unwrap();
                if b {
                    res_stack.push(true);
                } else if let Some(j) = find_eventually(iv, anchor_i, next_j) {
                    ops.push(Op::EventuallyStep {
                        iv,
                        p,
                        anchor_i,
                        next_j: j + 1,
                    });
                    ops.push(Op::Enter(p, j));
                } else {
                    res_stack.push(false);
                }
            }
            Op::SinceAfterQ {
                iv,
                p,
                q,
                anchor_i,
                j,
            } => {
                let b = res_stack.pop().unwrap();
                if b {
                    if j + 1 <= anchor_i {
                        ops.push(Op::SinceAfterP {
                            iv,
                            p,
                            q,
                            anchor_i,
                            j,
                            next_k: j + 2,
                        });
                        ops.push(Op::Enter(p, j + 1));
                    } else {
                        res_stack.push(true);
                    }
                } else if let Some(nj) = find_once(iv, anchor_i, j + 1) {
                    ops.push(Op::SinceAfterQ {
                        iv,
                        p,
                        q,
                        anchor_i,
                        j: nj,
                    });
                    ops.push(Op::Enter(q, nj));
                } else {
                    res_stack.push(false);
                }
            }
            Op::SinceAfterP {
                iv,
                p,
                q,
                anchor_i,
                j,
                next_k,
            } => {
                let b = res_stack.pop().unwrap();
                if b {
                    if next_k <= anchor_i {
                        ops.push(Op::SinceAfterP {
                            iv,
                            p,
                            q,
                            anchor_i,
                            j,
                            next_k: next_k + 1,
                        });
                        ops.push(Op::Enter(p, next_k));
                    } else {
                        res_stack.push(true);
                    }
                } else if let Some(nj) = find_once(iv, anchor_i, j + 1) {
                    ops.push(Op::SinceAfterQ {
                        iv,
                        p,
                        q,
                        anchor_i,
                        j: nj,
                    });
                    ops.push(Op::Enter(q, nj));
                } else {
                    res_stack.push(false);
                }
            }
            Op::UntilAfterQ {
                iv,
                p,
                q,
                anchor_i,
                j,
            } => {
                let b = res_stack.pop().unwrap();
                if b {
                    if anchor_i < j {
                        ops.push(Op::UntilAfterP {
                            iv,
                            p,
                            q,
                            anchor_i,
                            j,
                            next_k: anchor_i + 1,
                        });
                        ops.push(Op::Enter(p, anchor_i));
                    } else {
                        res_stack.push(true);
                    }
                } else if let Some(nj) = find_eventually(iv, anchor_i, j + 1) {
                    ops.push(Op::UntilAfterQ {
                        iv,
                        p,
                        q,
                        anchor_i,
                        j: nj,
                    });
                    ops.push(Op::Enter(q, nj));
                } else {
                    res_stack.push(false);
                }
            }
            Op::UntilAfterP {
                iv,
                p,
                q,
                anchor_i,
                j,
                next_k,
            } => {
                let b = res_stack.pop().unwrap();
                if b {
                    if next_k < j {
                        ops.push(Op::UntilAfterP {
                            iv,
                            p,
                            q,
                            anchor_i,
                            j,
                            next_k: next_k + 1,
                        });
                        ops.push(Op::Enter(p, next_k));
                    } else {
                        res_stack.push(true);
                    }
                } else if let Some(nj) = find_eventually(iv, anchor_i, j + 1) {
                    ops.push(Op::UntilAfterQ {
                        iv,
                        p,
                        q,
                        anchor_i,
                        j: nj,
                    });
                    ops.push(Op::Enter(q, nj));
                } else {
                    res_stack.push(false);
                }
            }
        }
    }
    Ok(res_stack.pop().unwrap())
}

fn try_eval_plan_impl(
    plan: &CTRAPlan,
    trace: &IndexedTrace,
    anchor: usize,
    env: &[ExactRat],
) -> Result<bool, NraEvalError> {
    if !trace.is_wf() || anchor >= trace.ts.len() {
        return Err(NraEvalError::MalformedTrace);
    }
    if !env.iter().all(exact_rat_is_wf) {
        return Err(NraEvalError::MalformedEnv);
    }
    if !plan.is_wf() {
        return Err(NraEvalError::InvalidPlan);
    }
    if env.len() < plan.body.min_env_len() {
        return Err(NraEvalError::MalformedEnv);
    }
    let (window, local_idx) = trace.slice_trace(anchor, &plan.past, &plan.future);
    eval_program(&plan.body, &window, local_idx, env)
}

fn eval_plan_impl(plan: &CTRAPlan, trace: &IndexedTrace, anchor: usize, env: &[ExactRat]) -> bool {
    try_eval_plan_impl(plan, trace, anchor, env)
        .expect("eval_plan precondition violated: trace, env, and plan must be well-formed with anchor < ts.len()")
}

/// Evaluate a certified [`CTRAPlan`] at every anchor `0..trace.ts.len()` in one pass,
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
    if !env.iter().all(exact_rat_is_wf) {
        return Err(NraEvalError::MalformedEnv);
    }
    if !plan.is_wf() {
        return Err(NraEvalError::InvalidPlan);
    }
    if env.len() < plan.body.min_env_len() {
        return Err(NraEvalError::MalformedEnv);
    }
    let mut out = Vec::with_capacity(trace.ts.len());
    for anchor in 0..trace.ts.len() {
        let (window, local_idx) = trace.slice_trace(anchor, &plan.past, &plan.future);
        out.push(eval_program(&plan.body, &window, local_idx, env)?);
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
