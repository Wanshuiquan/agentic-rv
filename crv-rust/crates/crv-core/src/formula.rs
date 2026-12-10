//! Two-sided Extended MFOLTL formulas, `PastOnly`, `guaranteed_bound_vars`,
//! `EventGuardedAdom`, finite two-sided `horizon`, and `tighten_real_scopes`.
//!
//! Extracted from `crv-lean/CrvBase.lean`, `CrvBlock1/HorizonLocality.lean`, and
//! `CrvBlock3/ScopeTightening.lean`.

use std::collections::BTreeSet;
use std::fmt;
use vstd::prelude::*;

use crate::interval::{Interval, RightBound};
use crate::num::ExactRat;
#[cfg(verus_keep_ghost)]
use crate::num::{rat_add, rat_le, rat_zero};
use crate::rqc::CmpOp;
use crate::trace::exact_rat_is_wf;

/// Variable reference using de Bruijn indices (`0` is innermost bound variable).
pub type VarId = usize;

/// Error returned when renaming variables causes de Bruijn index arithmetic overflow.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarRenameError {
    VarIndexOverflow,
}

impl fmt::Display for VarRenameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VarRenameError::VarIndexOverflow => {
                write!(f, "de Bruijn variable index overflow during renaming")
            }
        }
    }
}

impl std::error::Error for VarRenameError {}

/// Arithmetic polynomial over real-valued variables.
pub enum Poly {
    Const(ExactRat),
    Var(VarId),
    Add(Box<Poly>, Box<Poly>),
    Sub(Box<Poly>, Box<Poly>),
    Mul(Box<Poly>, Box<Poly>),
}

impl Drop for Poly {
    fn drop(&mut self) {
        #[inline]
        fn all_children_leaves(n: &Poly) -> bool {
            match n {
                Poly::Const(_) | Poly::Var(_) => true,
                Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                    matches!(a.as_ref(), Poly::Const(_) | Poly::Var(_))
                        && matches!(b.as_ref(), Poly::Const(_) | Poly::Var(_))
                }
            }
        }
        #[inline]
        fn drain(n: &mut Poly, stack: &mut Vec<Poly>) {
            match n {
                Poly::Const(_) | Poly::Var(_) => {}
                Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                    if !matches!(b.as_ref(), Poly::Const(_) | Poly::Var(_)) {
                        stack.push(std::mem::replace(b.as_mut(), Poly::Var(0)));
                    }
                    if !matches!(a.as_ref(), Poly::Const(_) | Poly::Var(_)) {
                        stack.push(std::mem::replace(a.as_mut(), Poly::Var(0)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<Poly> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for Poly {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a Poly),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    Poly::Const(q) => f.debug_tuple("Const").field(q).finish()?,
                    Poly::Var(v) => f.debug_tuple("Var").field(v).finish()?,
                    Poly::Add(a, b) => {
                        f.write_str("Add(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(b));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(a));
                    }
                    Poly::Sub(a, b) => {
                        f.write_str("Sub(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(b));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(a));
                    }
                    Poly::Mul(a, b) => {
                        f.write_str("Mul(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(b));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(a));
                    }
                },
            }
        }
        Ok(())
    }
}

impl Clone for Poly {
    fn clone(&self) -> Self {
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<Poly> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Const(q) => vals.push(Poly::Const(q.clone())),
                    Poly::Var(v) => vals.push(Poly::Var(*v)),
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
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Poly::Add(Box::new(a), Box::new(b)));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Poly::Sub(Box::new(a), Box::new(b)));
                }
                Op::ExitMul => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Poly::Mul(Box::new(a), Box::new(b)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for Poly {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (Poly::Const(a), Poly::Const(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (Poly::Var(a), Poly::Var(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (Poly::Add(a1, b1), Poly::Add(a2, b2))
                | (Poly::Sub(a1, b1), Poly::Sub(a2, b2))
                | (Poly::Mul(a1, b1), Poly::Mul(a2, b2)) => {
                    stack.push((b1, b2));
                    stack.push((a1, a2));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for Poly {}

#[inline]
pub(crate) fn var_req_at_depth(v: VarId, depth: u128) -> usize {
    let vu = v as u128;
    if vu >= depth {
        ((vu - depth) + 1).min(usize::MAX as u128) as usize
    } else {
        0
    }
}

impl Poly {
    pub fn constant(v: ExactRat) -> Self {
        Poly::Const(v)
    }

    pub fn var(v: VarId) -> Self {
        Poly::Var(v)
    }

    pub fn add(self, rhs: Self) -> Self {
        Poly::Add(Box::new(self), Box::new(rhs))
    }

    pub fn sub(self, rhs: Self) -> Self {
        Poly::Sub(Box::new(self), Box::new(rhs))
    }

    pub fn mul(self, rhs: Self) -> Self {
        Poly::Mul(Box::new(self), Box::new(rhs))
    }

    pub(crate) fn min_env_raw_u128(&self) -> u128 {
        let mut req = 0u128;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                Poly::Const(_) => {}
                Poly::Var(v) => {
                    req = req.max((*v as u128).saturating_add(1));
                }
                Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
            }
        }
        req
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        let mut req = 0usize;
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                Poly::Const(_) => {}
                Poly::Var(v) => {
                    req = req.max(var_req_at_depth(*v, depth));
                }
                Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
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

    pub(crate) fn eval_rat_wf(&self, env: &[ExactRat]) -> Option<ExactRat> {
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ExactRat> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Const(q) => vals.push(q.clone()),
                    Poly::Var(v) => vals.push(env.get(*v)?.clone()),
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
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.add(&b));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.sub(&b));
                }
                Op::ExitMul => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.mul(&b));
                }
            }
        }
        vals.pop()
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> Option<ExactRat> {
        self.try_eval_rat(env)
    }

    pub fn all_rats_wf(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                Poly::Const(q) => {
                    if !exact_rat_is_wf(q) {
                        return false;
                    }
                }
                Poly::Var(_) => {}
                Poly::Add(a, b) | Poly::Sub(a, b) | Poly::Mul(a, b) => {
                    stack.push(b);
                    stack.push(a);
                }
            }
        }
        true
    }

    pub(crate) fn try_rename_with(
        &self,
        f: &dyn Fn(VarId) -> Result<VarId, VarRenameError>,
    ) -> Result<Self, VarRenameError> {
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<Poly> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Const(q) => vals.push(Poly::Const(q.clone())),
                    Poly::Var(v) => vals.push(Poly::Var(f(*v)?)),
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
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Poly::Add(Box::new(a), Box::new(b)));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Poly::Sub(Box::new(a), Box::new(b)));
                }
                Op::ExitMul => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Poly::Mul(Box::new(a), Box::new(b)));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    pub fn try_rename(&self, f: &dyn Fn(VarId) -> VarId) -> Result<Self, VarRenameError> {
        self.try_rename_with(&|v| Ok(f(v)))
    }

    /// Decrement variables > bound_idx if variable `bound_idx` does not appear (`lowerPoly`).
    pub fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<Poly> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Const(q) => vals.push(Poly::Const(q.clone())),
                    Poly::Var(v) => {
                        if *v == bound_idx {
                            return None;
                        } else if *v > bound_idx {
                            vals.push(Poly::Var(*v - 1));
                        } else {
                            vals.push(Poly::Var(*v));
                        }
                    }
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
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Poly::Add(Box::new(a), Box::new(b)));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Poly::Sub(Box::new(a), Box::new(b)));
                }
                Op::ExitMul => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(Poly::Mul(Box::new(a), Box::new(b)));
                }
            }
        }
        vals.pop()
    }

    pub fn lower_zero(&self) -> Option<Self> {
        self.lower_at(0)
    }

    pub fn poly_constant(&self) -> Option<ExactRat> {
        enum Op<'a> {
            Enter(&'a Poly),
            ExitAdd,
            ExitSub,
            ExitMul,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<ExactRat> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    Poly::Const(q) => {
                        if exact_rat_is_wf(q) {
                            vals.push(q.clone());
                        } else {
                            return None;
                        }
                    }
                    Poly::Var(_) => return None,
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
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.add(&b));
                }
                Op::ExitSub => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.sub(&b));
                }
                Op::ExitMul => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(a.mul(&b));
                }
            }
        }
        vals.pop()
    }
}

/// Arithmetic comparison atom over `Poly`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArithAtom {
    pub op: CmpOp,
    pub lhs: Poly,
    pub rhs: Poly,
}

impl ArithAtom {
    pub fn new(op: CmpOp, lhs: Poly, rhs: Poly) -> Self {
        Self { op, lhs, rhs }
    }

    pub(crate) fn min_env_raw_u128(&self) -> u128 {
        self.lhs.min_env_raw_u128().max(self.rhs.min_env_raw_u128())
    }

    pub(crate) fn min_env_len_at_u128(&self, depth: u128) -> usize {
        self.lhs
            .min_env_len_at_u128(depth)
            .max(self.rhs.min_env_len_at_u128(depth))
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at_u128(0)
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

    pub(crate) fn eval_rat_wf(&self, env: &[ExactRat]) -> Option<bool> {
        Some(
            self.op
                .eval_rat(&self.lhs.eval_rat_wf(env)?, &self.rhs.eval_rat_wf(env)?),
        )
    }

    pub fn eval_rat(&self, env: &[ExactRat]) -> Option<bool> {
        self.try_eval_rat(env)
    }

    pub fn all_rats_wf(&self) -> bool {
        self.lhs.all_rats_wf() && self.rhs.all_rats_wf()
    }

    pub(crate) fn try_rename_with(
        &self,
        f: &dyn Fn(VarId) -> Result<VarId, VarRenameError>,
    ) -> Result<Self, VarRenameError> {
        Ok(Self {
            op: self.op,
            lhs: self.lhs.try_rename_with(f)?,
            rhs: self.rhs.try_rename_with(f)?,
        })
    }

    pub fn try_rename(&self, f: &dyn Fn(VarId) -> VarId) -> Result<Self, VarRenameError> {
        self.try_rename_with(&|v| Ok(f(v)))
    }

    pub fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        Some(Self {
            op: self.op,
            lhs: self.lhs.lower_at(bound_idx)?,
            rhs: self.rhs.lower_at(bound_idx)?,
        })
    }

    pub fn lower_zero(&self) -> Option<Self> {
        self.lower_at(0)
    }
}

verus! {

/// Horizon component: `Some(d)` means finite bound `d`, `None` means unbounded.
#[derive(Debug, Clone, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub struct HorizonPair {
    pub past: Option<ExactRat>,
    pub future: Option<ExactRat>,
}

impl HorizonPair {
    pub open spec fn wf(&self) -> bool {
        (match self.past {
            Some(p) => p.wf(),
            None => true,
        }) && (match self.future {
            Some(f) => f.wf(),
            None => true,
        })
    }

    pub open spec fn is_finite_spec(&self) -> bool {
        self.past.is_some() && self.future.is_some()
    }
}

pub fn horizon_add(a: &Option<ExactRat>, b: &Option<ExactRat>) -> (res: Option<ExactRat>)
    requires
        match *a { Some(x) => x.wf(), None => true },
        match *b { Some(y) => y.wf(), None => true },
    ensures
        match res { Some(z) => z.wf(), None => true },
        res.is_some() <==> (a.is_some() && b.is_some()),
        match (*a, *b, res) {
            (Some(x), Some(y), Some(z)) => rat_le(x.view_rat(), z.view_rat()) || rat_le(z.view_rat(), rat_add(x.view_rat(), y.view_rat())),
            _ => true,
        },
{
    match (a, b) {
        (Some(x), Some(y)) => Some(x.add(y)),
        _ => None,
    }
}

pub fn horizon_max(a: &Option<ExactRat>, b: &Option<ExactRat>) -> (res: Option<ExactRat>)
    requires
        match *a { Some(x) => x.wf(), None => true },
        match *b { Some(y) => y.wf(), None => true },
    ensures
        match res { Some(z) => z.wf(), None => true },
        res.is_some() <==> (a.is_some() && b.is_some()),
{
    match (a, b) {
        (Some(x), Some(y)) => {
            if x.le_rat(y) {
                Some(y.clone_rat())
            } else {
                Some(x.clone_rat())
            }
        }
        _ => None,
    }
}

pub fn interval_upper_span(interval: &Interval) -> (res: Option<ExactRat>)
    requires
        interval.wf(),
    ensures
        match res { Some(r) => r.wf(), None => true },
        res.is_some() <==> matches!(interval.right, RightBound::Finite(_)),
{
    match &interval.right {
        RightBound::Infinite => None,
        RightBound::Finite(u) => Some(u.clone_rat()),
    }
}

} // verus!

/// Two-sided Extended MFOLTL formula matching `CRV.CoreFormula` in `crv-lean/CrvBase.lean`.
pub enum CoreFormula {
    Atom(ArithAtom),
    Rel { rel: String, args: Vec<VarId> },
    Tp(VarId),
    Neg(Box<CoreFormula>),
    Conj(Box<CoreFormula>, Box<CoreFormula>),
    Disj(Box<CoreFormula>, Box<CoreFormula>),
    Prev(Interval, Box<CoreFormula>),
    Once(Interval, Box<CoreFormula>),
    Since(Interval, Box<CoreFormula>, Box<CoreFormula>),
    Next(Interval, Box<CoreFormula>),
    Eventually(Interval, Box<CoreFormula>),
    Until(Interval, Box<CoreFormula>, Box<CoreFormula>),
    ExAdom(Box<CoreFormula>),
    ExR(Box<CoreFormula>),
}

impl Clone for CoreFormula {
    fn clone(&self) -> Self {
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
            ExitExAdom,
            ExitExR,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<CoreFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    CoreFormula::Atom(a) => vals.push(CoreFormula::Atom(a.clone())),
                    CoreFormula::Rel { rel, args } => vals.push(CoreFormula::Rel {
                        rel: rel.clone(),
                        args: args.clone(),
                    }),
                    CoreFormula::Tp(v) => vals.push(CoreFormula::Tp(*v)),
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
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::ExR(p) => {
                        ops.push(Op::ExitExR);
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Prev(i, Box::new(p)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Once(i, Box::new(p)));
                }
                Op::ExitSince(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Since(i, Box::new(p), Box::new(q)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Next(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Eventually(i, Box::new(p)));
                }
                Op::ExitUntil(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Until(i, Box::new(p), Box::new(q)));
                }
                Op::ExitExAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::ExAdom(Box::new(p)));
                }
                Op::ExitExR => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::ExR(Box::new(p)));
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl PartialEq for CoreFormula {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((lhs, rhs)) = stack.pop() {
            match (lhs, rhs) {
                (CoreFormula::Atom(a), CoreFormula::Atom(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (
                    CoreFormula::Rel { rel: r1, args: a1 },
                    CoreFormula::Rel { rel: r2, args: a2 },
                ) => {
                    if r1 != r2 || a1 != a2 {
                        return false;
                    }
                }
                (CoreFormula::Tp(a), CoreFormula::Tp(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (CoreFormula::Neg(p1), CoreFormula::Neg(p2))
                | (CoreFormula::ExAdom(p1), CoreFormula::ExAdom(p2))
                | (CoreFormula::ExR(p1), CoreFormula::ExR(p2)) => {
                    stack.push((p1, p2));
                }
                (CoreFormula::Conj(p1, q1), CoreFormula::Conj(p2, q2))
                | (CoreFormula::Disj(p1, q1), CoreFormula::Disj(p2, q2)) => {
                    stack.push((q1, q2));
                    stack.push((p1, p2));
                }
                (CoreFormula::Prev(i1, p1), CoreFormula::Prev(i2, p2))
                | (CoreFormula::Once(i1, p1), CoreFormula::Once(i2, p2))
                | (CoreFormula::Next(i1, p1), CoreFormula::Next(i2, p2))
                | (CoreFormula::Eventually(i1, p1), CoreFormula::Eventually(i2, p2)) => {
                    if i1 != i2 {
                        return false;
                    }
                    stack.push((p1, p2));
                }
                (CoreFormula::Since(i1, p1, q1), CoreFormula::Since(i2, p2, q2))
                | (CoreFormula::Until(i1, p1, q1), CoreFormula::Until(i2, p2, q2)) => {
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

impl Eq for CoreFormula {}

impl CoreFormula {
    /// Syntactic `PastOnly` predicate (`CRV.CoreFormula.PastOnly`).
    pub fn is_past_only(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
                CoreFormula::Neg(p)
                | CoreFormula::Prev(_, p)
                | CoreFormula::Once(_, p)
                | CoreFormula::ExAdom(p)
                | CoreFormula::ExR(p) => stack.push(p),
                CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) | CoreFormula::Since(_, p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                CoreFormula::Next(_, _)
                | CoreFormula::Eventually(_, _)
                | CoreFormula::Until(_, _, _) => return false,
            }
        }
        true
    }

    /// Every metric interval satisfies `Interval.WellFormed` (`CRV.wellFormedQ`).
    pub fn all_intervals_well_formed(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
                CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                    stack.push(p);
                }
                CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
                CoreFormula::Prev(i, p)
                | CoreFormula::Once(i, p)
                | CoreFormula::Next(i, p)
                | CoreFormula::Eventually(i, p) => {
                    if !i.is_well_formed() {
                        return false;
                    }
                    stack.push(p);
                }
                CoreFormula::Since(i, p, q) | CoreFormula::Until(i, p, q) => {
                    if !i.is_well_formed() {
                        return false;
                    }
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
    }

    /// Inductive set of variables strictly guaranteed to come from trace events (`CRV.guaranteedBoundVars`).
    pub fn guaranteed_bound_vars(&self) -> BTreeSet<VarId> {
        enum Op<'a> {
            Enter(&'a CoreFormula),
            ExitConj,
            ExitDisj,
            ExitBinder,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<BTreeSet<VarId>> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    CoreFormula::Atom(_) | CoreFormula::Tp(_) | CoreFormula::Neg(_) => {
                        vals.push(BTreeSet::new());
                    }
                    CoreFormula::Rel { args, .. } => {
                        vals.push(args.iter().copied().collect());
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
                    CoreFormula::Prev(_, p)
                    | CoreFormula::Once(_, p)
                    | CoreFormula::Next(_, p)
                    | CoreFormula::Eventually(_, p) => ops.push(Op::Enter(p)),
                    CoreFormula::Since(_, _, q) | CoreFormula::Until(_, _, q) => {
                        ops.push(Op::Enter(q));
                    }
                    CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                        ops.push(Op::ExitBinder);
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitConj => {
                    let right = vals.pop().unwrap();
                    let mut left = vals.pop().unwrap();
                    left.extend(right);
                    vals.push(left);
                }
                Op::ExitDisj => {
                    let right = vals.pop().unwrap();
                    let left = vals.pop().unwrap();
                    vals.push(left.intersection(&right).copied().collect());
                }
                Op::ExitBinder => {
                    let inner = vals.pop().unwrap();
                    vals.push(
                        inner
                            .into_iter()
                            .filter_map(|v| v.checked_sub(1))
                            .collect(),
                    );
                }
            }
        }
        vals.pop().unwrap()
    }

    /// Static check that every `ExAdom` binder appears in a guaranteed event relation position (`CRV.EventGuardedAdom`).
    pub fn event_guarded_adom(&self) -> bool {
        enum Op<'a> {
            Enter(&'a CoreFormula),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitSinceOrUntil,
            ExitExAdom,
            ExitExR,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<(bool, BTreeSet<VarId>)> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    CoreFormula::Atom(_) | CoreFormula::Tp(_) => {
                        vals.push((true, BTreeSet::new()));
                    }
                    CoreFormula::Rel { args, .. } => {
                        vals.push((true, args.iter().copied().collect()));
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
                    CoreFormula::Prev(_, p)
                    | CoreFormula::Once(_, p)
                    | CoreFormula::Next(_, p)
                    | CoreFormula::Eventually(_, p) => ops.push(Op::Enter(p)),
                    CoreFormula::Since(_, p, q) | CoreFormula::Until(_, p, q) => {
                        ops.push(Op::ExitSinceOrUntil);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::ExAdom(p) => {
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::ExR(p) => {
                        ops.push(Op::ExitExR);
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let (ok, _) = vals.pop().unwrap();
                    if !ok {
                        return false;
                    }
                    vals.push((true, BTreeSet::new()));
                }
                Op::ExitConj => {
                    let (ok_q, gbv_q) = vals.pop().unwrap();
                    let (ok_p, mut gbv_p) = vals.pop().unwrap();
                    if !ok_p || !ok_q {
                        return false;
                    }
                    gbv_p.extend(gbv_q);
                    vals.push((true, gbv_p));
                }
                Op::ExitDisj => {
                    let (ok_q, gbv_q) = vals.pop().unwrap();
                    let (ok_p, gbv_p) = vals.pop().unwrap();
                    if !ok_p || !ok_q {
                        return false;
                    }
                    vals.push((true, gbv_p.intersection(&gbv_q).copied().collect()));
                }
                Op::ExitSinceOrUntil => {
                    let (ok_q, gbv_q) = vals.pop().unwrap();
                    let (ok_p, _) = vals.pop().unwrap();
                    if !ok_p || !ok_q {
                        return false;
                    }
                    vals.push((true, gbv_q));
                }
                Op::ExitExAdom => {
                    let (ok, gbv) = vals.pop().unwrap();
                    if !ok || !gbv.contains(&0) {
                        return false;
                    }
                    vals.push((true, gbv.into_iter().filter_map(|v| v.checked_sub(1)).collect()));
                }
                Op::ExitExR => {
                    let (ok, gbv) = vals.pop().unwrap();
                    if !ok {
                        return false;
                    }
                    vals.push((true, gbv.into_iter().filter_map(|v| v.checked_sub(1)).collect()));
                }
            }
        }
        vals.pop().unwrap().0
    }

    /// Two-sided computable horizon `(Δ⁻, Δ⁺)` (`CRV.horizon`).
    pub fn horizon(&self) -> HorizonPair {
        if !self.all_intervals_well_formed() {
            return HorizonPair {
                past: None,
                future: None,
            };
        }
        self.horizon_wf()
    }

    fn horizon_wf(&self) -> HorizonPair {
        enum Op<'a> {
            Enter(&'a CoreFormula),
            ExitMax,
            ExitPastSpan(Option<ExactRat>),
            ExitSince(Option<ExactRat>),
            ExitFutureSpan(Option<ExactRat>),
            ExitUntil(Option<ExactRat>),
        }
        let zero = Some(ExactRat::zero());
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<HorizonPair> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {
                        vals.push(HorizonPair {
                            past: zero.clone(),
                            future: zero.clone(),
                        });
                    }
                    CoreFormula::Neg(p) | CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Conj(p, q) | CoreFormula::Disj(p, q) => {
                        ops.push(Op::ExitMax);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Prev(i, p) | CoreFormula::Once(i, p) => {
                        ops.push(Op::ExitPastSpan(interval_upper_span(i)));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(interval_upper_span(i)));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Next(i, p) | CoreFormula::Eventually(i, p) => {
                        ops.push(Op::ExitFutureSpan(interval_upper_span(i)));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(interval_upper_span(i)));
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitMax => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: horizon_max(&a.past, &b.past),
                        future: horizon_max(&a.future, &b.future),
                    });
                }
                Op::ExitPastSpan(u) => {
                    let h = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: horizon_add(&u, &h.past),
                        future: h.future,
                    });
                }
                Op::ExitSince(u) => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: horizon_add(&u, &horizon_max(&a.past, &b.past)),
                        future: horizon_max(&a.future, &b.future),
                    });
                }
                Op::ExitFutureSpan(u) => {
                    let h = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: h.past,
                        future: horizon_add(&u, &h.future),
                    });
                }
                Op::ExitUntil(u) => {
                    let b = vals.pop().unwrap();
                    let a = vals.pop().unwrap();
                    vals.push(HorizonPair {
                        past: horizon_max(&a.past, &b.past),
                        future: horizon_add(&u, &horizon_max(&a.future, &b.future)),
                    });
                }
            }
        }
        vals.pop().unwrap()
    }

    pub fn all_rats_wf(&self) -> bool {
        let mut stack = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                CoreFormula::Atom(a) => {
                    if !a.all_rats_wf() {
                        return false;
                    }
                }
                CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
                CoreFormula::Neg(p)
                | CoreFormula::Prev(_, p)
                | CoreFormula::Once(_, p)
                | CoreFormula::Next(_, p)
                | CoreFormula::Eventually(_, p)
                | CoreFormula::ExAdom(p)
                | CoreFormula::ExR(p) => stack.push(p),
                CoreFormula::Conj(p, q)
                | CoreFormula::Disj(p, q)
                | CoreFormula::Since(_, p, q)
                | CoreFormula::Until(_, p, q) => {
                    stack.push(q);
                    stack.push(p);
                }
            }
        }
        true
    }

    pub(crate) fn try_rename_with(
        &self,
        f: &dyn Fn(VarId) -> Result<VarId, VarRenameError>,
    ) -> Result<Self, VarRenameError> {
        enum Op<'a> {
            Enter(&'a CoreFormula, usize),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev(Interval),
            ExitOnce(Interval),
            ExitSince(Interval),
            ExitNext(Interval),
            ExitEventually(Interval),
            ExitUntil(Interval),
            ExitExAdom,
            ExitExR,
        }
        let map_at_depth = |v: VarId, depth: usize| -> Result<VarId, VarRenameError> {
            if v < depth {
                Ok(v)
            } else {
                f(v - depth)?
                    .checked_add(depth)
                    .ok_or(VarRenameError::VarIndexOverflow)
            }
        };
        let mut ops = vec![Op::Enter(self, 0)];
        let mut vals: Vec<CoreFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, depth) => match node {
                    CoreFormula::Atom(a) => {
                        vals.push(CoreFormula::Atom(a.try_rename_with(&|v| map_at_depth(v, depth))?));
                    }
                    CoreFormula::Rel { rel, args } => {
                        let mut renamed = Vec::with_capacity(args.len());
                        for &v in args {
                            renamed.push(map_at_depth(v, depth)?);
                        }
                        vals.push(CoreFormula::Rel {
                            rel: rel.clone(),
                            args: renamed,
                        });
                    }
                    CoreFormula::Tp(v) => vals.push(CoreFormula::Tp(map_at_depth(*v, depth)?)),
                    CoreFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(i.clone()));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(i.clone()));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(i.clone()));
                        ops.push(Op::Enter(q, depth));
                        ops.push(Op::Enter(p, depth));
                    }
                    CoreFormula::ExAdom(p) => {
                        let next_depth = depth.checked_add(1).ok_or(VarRenameError::VarIndexOverflow)?;
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p, next_depth));
                    }
                    CoreFormula::ExR(p) => {
                        let next_depth = depth.checked_add(1).ok_or(VarRenameError::VarIndexOverflow)?;
                        ops.push(Op::ExitExR);
                        ops.push(Op::Enter(p, next_depth));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Prev(i, Box::new(p)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Once(i, Box::new(p)));
                }
                Op::ExitSince(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Since(i, Box::new(p), Box::new(q)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Next(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Eventually(i, Box::new(p)));
                }
                Op::ExitUntil(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Until(i, Box::new(p), Box::new(q)));
                }
                Op::ExitExAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::ExAdom(Box::new(p)));
                }
                Op::ExitExR => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::ExR(Box::new(p)));
                }
            }
        }
        Ok(vals.pop().unwrap())
    }

    pub fn try_rename(&self, f: &dyn Fn(VarId) -> VarId) -> Result<Self, VarRenameError> {
        self.try_rename_with(&|v| Ok(f(v)))
    }

    fn lower_at(&self, bound_idx: VarId) -> Option<Self> {
        enum Op<'a> {
            Enter(&'a CoreFormula, VarId),
            ExitNeg,
            ExitConj,
            ExitDisj,
            ExitPrev(Interval),
            ExitOnce(Interval),
            ExitSince(Interval),
            ExitNext(Interval),
            ExitEventually(Interval),
            ExitUntil(Interval),
            ExitExAdom,
            ExitExR,
        }
        let mut ops = vec![Op::Enter(self, bound_idx)];
        let mut vals: Vec<CoreFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node, idx) => match node {
                    CoreFormula::Atom(a) => vals.push(CoreFormula::Atom(a.lower_at(idx)?)),
                    CoreFormula::Rel { rel, args } => {
                        let mut new_args = Vec::with_capacity(args.len());
                        for &v in args {
                            if v == idx {
                                return None;
                            } else if v > idx {
                                new_args.push(v - 1);
                            } else {
                                new_args.push(v);
                            }
                        }
                        vals.push(CoreFormula::Rel {
                            rel: rel.clone(),
                            args: new_args,
                        });
                    }
                    CoreFormula::Tp(v) => {
                        if *v == idx {
                            return None;
                        } else if *v > idx {
                            vals.push(CoreFormula::Tp(*v - 1));
                        } else {
                            vals.push(CoreFormula::Tp(*v));
                        }
                    }
                    CoreFormula::Neg(p) => {
                        ops.push(Op::ExitNeg);
                        ops.push(Op::Enter(p, idx));
                    }
                    CoreFormula::Conj(p, q) => {
                        ops.push(Op::ExitConj);
                        ops.push(Op::Enter(q, idx));
                        ops.push(Op::Enter(p, idx));
                    }
                    CoreFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q, idx));
                        ops.push(Op::Enter(p, idx));
                    }
                    CoreFormula::Prev(i, p) => {
                        ops.push(Op::ExitPrev(i.clone()));
                        ops.push(Op::Enter(p, idx));
                    }
                    CoreFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p, idx));
                    }
                    CoreFormula::Since(i, p, q) => {
                        ops.push(Op::ExitSince(i.clone()));
                        ops.push(Op::Enter(q, idx));
                        ops.push(Op::Enter(p, idx));
                    }
                    CoreFormula::Next(i, p) => {
                        ops.push(Op::ExitNext(i.clone()));
                        ops.push(Op::Enter(p, idx));
                    }
                    CoreFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
                        ops.push(Op::Enter(p, idx));
                    }
                    CoreFormula::Until(i, p, q) => {
                        ops.push(Op::ExitUntil(i.clone()));
                        ops.push(Op::Enter(q, idx));
                        ops.push(Op::Enter(p, idx));
                    }
                    CoreFormula::ExAdom(p) => {
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p, idx.checked_add(1)?));
                    }
                    CoreFormula::ExR(p) => {
                        ops.push(Op::ExitExR);
                        ops.push(Op::Enter(p, idx.checked_add(1)?));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Prev(i, Box::new(p)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Once(i, Box::new(p)));
                }
                Op::ExitSince(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Since(i, Box::new(p), Box::new(q)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Next(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Eventually(i, Box::new(p)));
                }
                Op::ExitUntil(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Until(i, Box::new(p), Box::new(q)));
                }
                Op::ExitExAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::ExAdom(Box::new(p)));
                }
                Op::ExitExR => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::ExR(Box::new(p)));
                }
            }
        }
        vals.pop()
    }

    fn push_real(&self) -> Self {
        enum Op<'a> {
            Enter(&'a CoreFormula),
            ExitDisj,
            ExitConjLeft(CoreFormula),
            ExitOnce(Interval),
            ExitEventually(Interval),
            ExitPrev(Interval),
            ExitNext(Interval),
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<CoreFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    CoreFormula::Disj(p, q) => {
                        ops.push(Op::ExitDisj);
                        ops.push(Op::Enter(q));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Conj(p, q) => {
                        if let Some(p_lower) = p.lower_at(0) {
                            ops.push(Op::ExitConjLeft(p_lower));
                            ops.push(Op::Enter(q));
                        } else {
                            vals.push(CoreFormula::ExR(Box::new(node.clone())));
                        }
                    }
                    CoreFormula::Once(i, p) => {
                        ops.push(Op::ExitOnce(i.clone()));
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::Eventually(i, p) => {
                        ops.push(Op::ExitEventually(i.clone()));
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
                    other => vals.push(CoreFormula::ExR(Box::new(other.clone()))),
                },
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitConjLeft(p_lower) => {
                    let q = vals.pop().unwrap();
                    vals.push(CoreFormula::Conj(Box::new(p_lower), Box::new(q)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Once(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Eventually(i, Box::new(p)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Prev(i, Box::new(p)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Next(i, Box::new(p)));
                }
            }
        }
        vals.pop().unwrap()
    }

    /// Sound real-quantifier scope tightening (`CRV.CoreFormula.tightenRealScopes`).
    pub fn tighten_real_scopes(&self) -> Self {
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
            ExitExAdom,
            ExitExR,
        }
        let mut ops = vec![Op::Enter(self)];
        let mut vals: Vec<CoreFormula> = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Enter(node) => match node {
                    CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {
                        vals.push(node.clone());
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
                        ops.push(Op::ExitExAdom);
                        ops.push(Op::Enter(p));
                    }
                    CoreFormula::ExR(p) => {
                        ops.push(Op::ExitExR);
                        ops.push(Op::Enter(p));
                    }
                },
                Op::ExitNeg => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Neg(Box::new(p)));
                }
                Op::ExitConj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Conj(Box::new(p), Box::new(q)));
                }
                Op::ExitDisj => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Disj(Box::new(p), Box::new(q)));
                }
                Op::ExitPrev(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Prev(i, Box::new(p)));
                }
                Op::ExitOnce(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Once(i, Box::new(p)));
                }
                Op::ExitSince(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Since(i, Box::new(p), Box::new(q)));
                }
                Op::ExitNext(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Next(i, Box::new(p)));
                }
                Op::ExitEventually(i) => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Eventually(i, Box::new(p)));
                }
                Op::ExitUntil(i) => {
                    let q = vals.pop().unwrap();
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::Until(i, Box::new(p), Box::new(q)));
                }
                Op::ExitExAdom => {
                    let p = vals.pop().unwrap();
                    vals.push(CoreFormula::ExAdom(Box::new(p)));
                }
                Op::ExitExR => {
                    let p = vals.pop().unwrap();
                    vals.push(p.push_real());
                }
            }
        }
        vals.pop().unwrap()
    }
}

impl Drop for CoreFormula {
    fn drop(&mut self) {
        #[inline]
        fn is_leaf(n: &CoreFormula) -> bool {
            matches!(
                n,
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_)
            )
        }
        #[inline]
        fn all_children_leaves(n: &CoreFormula) -> bool {
            match n {
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => true,
                CoreFormula::Neg(p)
                | CoreFormula::Prev(_, p)
                | CoreFormula::Once(_, p)
                | CoreFormula::Next(_, p)
                | CoreFormula::Eventually(_, p)
                | CoreFormula::ExAdom(p)
                | CoreFormula::ExR(p) => is_leaf(p),
                CoreFormula::Conj(p, q)
                | CoreFormula::Disj(p, q)
                | CoreFormula::Since(_, p, q)
                | CoreFormula::Until(_, p, q) => is_leaf(p) && is_leaf(q),
            }
        }
        #[inline]
        fn drain(n: &mut CoreFormula, stack: &mut Vec<CoreFormula>) {
            match n {
                CoreFormula::Atom(_) | CoreFormula::Rel { .. } | CoreFormula::Tp(_) => {}
                CoreFormula::Neg(p)
                | CoreFormula::Prev(_, p)
                | CoreFormula::Once(_, p)
                | CoreFormula::Next(_, p)
                | CoreFormula::Eventually(_, p)
                | CoreFormula::ExAdom(p)
                | CoreFormula::ExR(p) => {
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), CoreFormula::Tp(0)));
                    }
                }
                CoreFormula::Conj(p, q)
                | CoreFormula::Disj(p, q)
                | CoreFormula::Since(_, p, q)
                | CoreFormula::Until(_, p, q) => {
                    if !is_leaf(q) {
                        stack.push(std::mem::replace(q.as_mut(), CoreFormula::Tp(0)));
                    }
                    if !is_leaf(p) {
                        stack.push(std::mem::replace(p.as_mut(), CoreFormula::Tp(0)));
                    }
                }
            }
        }
        if all_children_leaves(self) {
            return;
        }
        let mut stack: Vec<CoreFormula> = Vec::new();
        drain(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain(&mut node, &mut stack);
        }
    }
}

impl core::fmt::Debug for CoreFormula {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        enum Tok<'a> {
            Enter(&'a CoreFormula),
            Str(&'static str),
        }
        let mut stack = vec![Tok::Enter(self)];
        while let Some(tok) = stack.pop() {
            match tok {
                Tok::Str(s) => f.write_str(s)?,
                Tok::Enter(node) => match node {
                    CoreFormula::Atom(a) => f.debug_tuple("Atom").field(a).finish()?,
                    CoreFormula::Rel { rel, args } => f
                        .debug_struct("Rel")
                        .field("rel", rel)
                        .field("args", args)
                        .finish()?,
                    CoreFormula::Tp(v) => f.debug_tuple("Tp").field(v).finish()?,
                    CoreFormula::Neg(p) => {
                        f.write_str("Neg(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::Conj(p, q) => {
                        f.write_str("Conj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::Disj(p, q) => {
                        f.write_str("Disj(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::Prev(iv, p) => {
                        write!(f, "Prev({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::Once(iv, p) => {
                        write!(f, "Once({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::Since(iv, p, q) => {
                        write!(f, "Since({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::Next(iv, p) => {
                        write!(f, "Next({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::Eventually(iv, p) => {
                        write!(f, "Eventually({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::Until(iv, p, q) => {
                        write!(f, "Until({iv:?}, ")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(q));
                        stack.push(Tok::Str(", "));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::ExAdom(p) => {
                        f.write_str("ExAdom(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                    CoreFormula::ExR(p) => {
                        f.write_str("ExR(")?;
                        stack.push(Tok::Str(")"));
                        stack.push(Tok::Enter(p));
                    }
                },
            }
        }
        Ok(())
    }
}

impl CoreFormula {
    pub fn min_env_len_at(&self, base_depth: usize) -> usize {
        let mut req = 0usize;
        let mut stack = vec![(self, base_depth as u128)];
        while let Some((node, depth)) = stack.pop() {
            match node {
                CoreFormula::Atom(a) => {
                    req = req.max(a.min_env_len_at_u128(depth));
                }
                CoreFormula::Rel { args, .. } => {
                    for &v in args {
                        req = req.max(var_req_at_depth(v, depth));
                    }
                }
                CoreFormula::Tp(v) => {
                    req = req.max(var_req_at_depth(*v, depth));
                }
                CoreFormula::Neg(p)
                | CoreFormula::Prev(_, p)
                | CoreFormula::Once(_, p)
                | CoreFormula::Next(_, p)
                | CoreFormula::Eventually(_, p) => stack.push((p, depth)),
                CoreFormula::Conj(p, q)
                | CoreFormula::Disj(p, q)
                | CoreFormula::Since(_, p, q)
                | CoreFormula::Until(_, p, q) => {
                    stack.push((q, depth));
                    stack.push((p, depth));
                }
                CoreFormula::ExAdom(p) | CoreFormula::ExR(p) => {
                    stack.push((p, depth.saturating_add(1)));
                }
            }
        }
        req
    }

    pub fn min_env_len(&self) -> usize {
        self.min_env_len_at(0)
    }
}
